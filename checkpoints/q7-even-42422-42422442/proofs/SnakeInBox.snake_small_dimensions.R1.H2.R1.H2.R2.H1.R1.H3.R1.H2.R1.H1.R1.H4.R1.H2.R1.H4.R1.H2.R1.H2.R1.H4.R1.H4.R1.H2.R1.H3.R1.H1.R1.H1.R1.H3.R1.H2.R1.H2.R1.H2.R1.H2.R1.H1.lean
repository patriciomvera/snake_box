import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s26616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085091) (lf 57349) (lf 57349)) (node (lf 1044928033423917192) (lf 9371954894725486215220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523139599) (lf 765699906978791436) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577896691) (lf 12752224318) (lf 16577896691) (lf 16577896691))) (node (node (lf 1384585) (lf 1144052852273938499) (lf 1384585) (lf 1384585)) (node (lf 7449600039) (lf 9298276022413756923988) (lf 7449600039) (lf 7449600039)) (node (lf 1108007568621060294) (lf 792714902036152340) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2072701)) (node (node (lf 936845489046913160) (lf 16643981340) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1414197356559417370) (lf 116008409301012) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1826975) (lf 1062977066146562152) (lf 1826975) (lf 1826975)) (lf 3473695)) (node (node (lf 15101075617) (lf 112161460944936) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172895966150788) (lf 1062972119552196658) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 8707655929791062081578) (lf 15503777959) (lf 15503777959)) (lf 3473761))) (node (node (node (lf 1335443) (lf 927848738507571264) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 8265069192104676802624) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 6567806579146423091212) (lf 53331750412365) (lf 53331750412365)) (lf 139104664576181)) (node (node (lf 7453250302387237781643) (lf 900812289282998300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 1004392885984198664) (lf 12148170899) (lf 12148170899)) (node (lf 2040025) (lf 107762072190996) (lf 2040025) (lf 2040025)) (lf 1139548160517701820)) (node (node (lf 14295408787) (lf 9371720695450234617886) (lf 14295408787) (lf 14295408787)) (node (lf 8523358271) (lf 950350791846445092) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 93469494558756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309875)) (node (node (lf 125905692598437) (lf 9372080988917983051816) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135164195684672269221896) (lf 1827004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117020816129425608) (lf 129753781469226) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3277173))) (node (node (node (lf 11074084997) (lf 1135019267223158860) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 9372062987713613070400) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 12617613324) (lf 1728659) (lf 1728659)) (lf 2023543)) (node (node (lf 1171471) (lf 1008905279020367900) (lf 1171471) (lf 1171471)) (node (lf 134702859460787) (lf 950349690724188172) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728715) (lf 11141382182) (lf 1728715) (lf 1728715)) (lf 1148553160883421374)) (node (node (lf 2080612379) (lf 109961766567966) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028272) (lf 14161313828) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1062939679261130788) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 31338833174565) (lf 123156845821996) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 1044957723055947856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 12617908272) (lf 16846250155) (lf 16846250155)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (node (lf 3288686631) (lf 123158993305676) (lf 3288686631) (lf 3288686631)) (node (lf 729111) (lf 12617629710) (lf 729111) (lf 729111)) (lf 136905708437736)) (node (node (lf 14026924169) (lf 1135017065582231580) (lf 14026924169) (lf 14026924169)) (node (lf 16577454247) (lf 950357387439915022) (lf 16577454247) (lf 16577454247)) (node (lf 6241755165) (lf 12617777208) (lf 6241755165) (lf 6241755165)) (lf 3244301)) (node (node (lf 105014166282395) (lf 9372062969021915398174) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663171) (lf 1071979318270083114) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 93469628776486) (lf 15906676933) (lf 15906676933)) (lf 3244369)) (node (node (lf 57728186064937) (lf 9371846808334429126708) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947140) (lf 720652915320127496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 127555295051826) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1597468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144008874291871788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 368683) (lf 9372062981116543303732) (lf 368683) (lf 368683)) (node (lf 100949364644900102929432590) (lf 1044923083876270092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 15570796648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1138699) (lf 810734797835190300) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 6510288969) (lf 801722101290909716) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347548)) (node (node (lf 3422740499) (lf 1144050653250650140) (lf 3422740499) (lf 3422740499)) (node (lf 139101174472877) (lf 1071972719723921428) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348688) (lf 16375873652) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195173)) (node (node (lf 1351843) (lf 8265096200508301541416) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 116011630624824) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004648) (lf 8707664936990316838954) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195235))) (node (node (node (lf 872488965) (lf 12886237248) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 116561118134336) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858317001) (lf 93467883945996) (lf 114912858317001) (lf 114912858317001)) (lf 136905641205973)) (node (node (lf 9887652997285959254020) (lf 1134999473395925020) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579237) (lf 116007603994632) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007691) (lf 765702107344224292) (lf 1007691) (lf 1007691)) (lf 14093884496544902529118)) (node (node (lf 954862087049461892) (lf 98966650126366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341855) (lf 1004399484933111844) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 7674638258362913259556) (lf 1876163) (lf 1876163)) (lf 3309881)) (node (node (lf 8412526040113757855906) (lf 9150395803058917769260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035271) (lf 1062972120357503038) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129196200) (lf 846774598292095024) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 1144026468625399884) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 113263120072776) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762089264516544363790356) (lf 846766899428884494) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130791)) (node (node (lf 10671480967) (lf 900825483422728220) (lf 10671480967) (lf 10671480967)) (node (lf 103915996881045) (lf 1004399483322499084) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 103365502828586) (lf 1663131) (lf 1663131)) (lf 3227907)) (node (node (lf 10671579275) (lf 9371864810638310735902) (lf 10671579275) (lf 10671579275)) (node (lf 106115691421857) (lf 116009617260582) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258149) (lf 936852087592583204) (lf 7047258149) (lf 7047258149)) (lf 3342661)) (node (node (lf 26940786663433) (lf 138550008840236) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 1062977069569114216) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 9003074054247129382960) (lf 68726792233005) (lf 68726792233005)) (lf 3408255))) (node (node (node (lf 1188972292462395396) (lf 1144037463741677664) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4228259879) (lf 138552156323916) (lf 4228259879) (lf 4228259879)) (node (lf 974919) (lf 103364831641620) (lf 974919) (lf 974919)) (lf 136905574121688)) (node (node (lf 10805682313) (lf 1135019264605519900) (lf 10805682313) (lf 10805682313)) (node (lf 16510337190) (lf 122608164126734) (lf 16510337190) (lf 16510337190)) (node (lf 16980386013) (lf 134151156957240) (lf 16980386013) (lf 16980386013)) (lf 3227925)) (node (node (lf 999903581619609754) (lf 8264952085320225423400) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 97926681115941660810297348) (lf 122607358115888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 8560081975002093977638) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 92919941079177) (lf 9298077846437966217268) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 91268592222216) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413527748780) (lf 127555966140472) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 139648916504604)))) (node (node (node (node (lf 1335429) (lf 927848737702264884) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 109964048269376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405532684431) (lf 6493992581253686394892) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528305913909) (lf 16376103028) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9597722763) (lf 954849988058529820) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381414440) (lf 138555109113976) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14564368585) (lf 97866467393556) (lf 14564368585) (lf 14564368585)) (lf 139105067180221)) (node (node (lf 945853788618653843) (lf 92369580261406) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 138551351550124) (lf 122606956314666) (lf 138551351550124) (lf 138551351550124)) (node (lf 1013431976714764448) (lf 8560036937906308562980) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162407)) (node (node (lf 1351717) (lf 9150593959243499175976) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 129756532932664) (lf 15503777927) (lf 15503777927)) (node (lf 13282196222757233557544) (lf 855787294702420010) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 1135014321366990912) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511147) (lf 123158187999296) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027432137) (lf 8707655913298387664908) (lf 14027432137) (lf 14027432137)) (lf 139104664461493)) (node (node (lf 81000834017453136196747268) (lf 918828887084204060) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412517) (lf 1044951121154342920) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 1062939682751217700) (lf 1827037) (lf 1827037)) (lf 115457101795695841518534718)) (node (node (lf 14563942549) (lf 7379562407478526738462) (lf 14563942549) (lf 14563942549)) (node (lf 140200686117023) (lf 1004407181514620964) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 96768029491236) (lf 1892547) (lf 1892547)) (lf 3522875)) (node (node (lf 1368103) (lf 109962706092076) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 1044951125180874820) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255283307) (lf 936845484885475376) (lf 8255283307) (lf 8255283307)) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 1135020366734786638) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 9298167929425630068808) (lf 130304812884133) (lf 130304812884133)) (node (lf 9003002018649834406084) (lf 846770197963816974) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089207)) (node (node (lf 113810124955783) (lf 1008911876090232860) (lf 113810124955783) (lf 113810124955783)) (node (lf 846776247694688404) (lf 14966423564) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321749) (lf 1044928582776586282) (lf 6510321749) (lf 6510321749)) (lf 3318163)) (node (node (lf 1279072873654468628) (lf 9298113863140357341214) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115624304816) (lf 1004407181648838694) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564549) (lf 12617809956) (lf 7852564549) (lf 7852564549)) (lf 3457353)) (node (node (lf 57727112241161) (lf 7822284277342989189172) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 1071986468652433516) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 1098976173398360114) (lf 139104127639757) (lf 139104127639757)) (lf 3539327))) (node (node (node (lf 1188989886728839172) (lf 16644595832) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 7449600049) (lf 116562057658446) (lf 7449600049) (lf 7449600049)) (node (lf 1827033) (lf 738671706507608084) (lf 1827033) (lf 1827033)) (lf 1040507)) (node (node (lf 14027071629) (lf 1135020364117164060) (lf 14027071629) (lf 14027071629)) (node (lf 66524279119913) (lf 1004417075643023374) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135030266232471756) (lf 129754989854828) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3375389)) (node (node (lf 12953329823) (lf 7379562412976084877352) (lf 12953329823) (lf 12953329823)) (node (lf 125908377215173) (lf 1004410480854859824) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 11140530214) (lf 7047274535) (lf 7047274535)) (lf 3359067)) (node (node (lf 128104447402121) (lf 8265096207105371308084) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 104462731952136) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452495) (lf 12751192120) (lf 140203773452495) (lf 140203773452495)) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 112163071557696) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125265038) (lf 8707601870102859120652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 112434676557187076642734132) (lf 134153572876356) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10403045515) (lf 1134993975837704220) (lf 10403045515) (lf 10403045515)) (node (lf 12953460905) (lf 1004379691844468744) (lf 12953460905) (lf 12953460905)) (node (lf 16711950553) (lf 855787293226024980) (lf 16711950553) (lf 16711950553)) (lf 139104127525053)) (node (node (lf 46732801187861) (lf 7822194193255813709854) (lf 46732801187861) (lf 46732801187861)) (node (lf 532543) (lf 130856850292846) (lf 532543) (lf 532543)) (node (lf 942181) (lf 765702100364902436) (lf 942181) (lf 942181)) (lf 3244337)) (node (node (lf 88255274378863047984037892) (lf 138549740404776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 116011228954686) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 104465013653546) (lf 136904835899593) (lf 136904835899593)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 1135017068199903304) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (node (lf 696403) (lf 1062926485121597452) (lf 696403) (lf 696403)) (lf 9298276040563618382004)) (node (node (lf 11610988677) (lf 11543085084) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864341) (lf 1071979315988381704) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 91270202982438) (lf 1810587) (lf 1810587)) (lf 140204310388927)) (node (node (lf 14496825492) (lf 105563719991326) (lf 14496825492) (lf 14496825492)) (node (lf 35738356228145) (lf 1062965521542905892) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925283) (lf 9002812838871671652388) (lf 1925283) (lf 1925283)) (lf 3440961)) (node (node (lf 15503515783) (lf 8265096202707324796972) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769540) (lf 1098994320709419076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 855787295105073200) (lf 15906726059) (lf 15906726059)) (lf 3391869))) (node (node (node (lf 9597689991) (lf 1008922871206674499) (lf 9597689991) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 9372062992111659581512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002017000365523092) (lf 846774596010393614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872496543863466164312)) (node (node (lf 11879440525) (lf 1144019866924613660) (lf 11879440525) (lf 11879440525)) (node (lf 1098981675319459988) (lf 1004392886386851854) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6241820749) (lf 1062946279820984368) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 10551960965571011592206) (lf 136350046027806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 14966636582) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 129753378816036) (lf 16443580645) (lf 16443580645)) (lf 3490125)) (node (node (lf 31338833158153) (lf 9298023803242437673012) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 1099009165123027054) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 1071960077353467954) (lf 139104127590573) (lf 139104127590573)) (lf 113262784528412))) (node (node (node (lf 1122437) (lf 1144050655733727352) (lf 1122437) (lf 1122437)) (node (lf 7449436199) (lf 9371954912317672259668) (lf 7449436199) (lf 7449436199)) (node (lf 2023635) (lf 6494019607249497178132) (lf 2023635) (lf 2023635)) (lf 16980599027)) (node (node (lf 14027202697) (lf 1135023662652096540) (lf 14027202697) (lf 14027202697)) (node (lf 1414164371210584090) (lf 1071979316391034894) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 778271) (lf 12751994942) (lf 778271) (lf 778271)) (lf 3490077)) (node (node (lf 123708011454623) (lf 9150449844055423057960) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167502018) (lf 1071979318672736304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 129753513033766) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 128104984289417) (lf 9371900851529957670964) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707800064226900869260) (lf 6493920523659648335884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017630414) (lf 15838576696) (lf 139654017630414) (lf 139654017630414)) (lf 11275624488))))) (node (node (node (node (node (lf 90117) (lf 11543273516) (lf 90117) (lf 90117)) (node (lf 1044931881915957384) (lf 136351522422836) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 61028331806735) (lf 792721504743063564) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846332147) (lf 936856487249707076) (lf 16846332147) (lf 16846332147))) (node (node (lf 1646729) (lf 1144052856904466556) (lf 1646729) (lf 1646729)) (node (lf 7449403407) (lf 9372081013107238862932) (lf 7449403407) (lf 7449403407)) (node (lf 6510288981) (lf 846773496901402644) (lf 6510288981) (lf 6510288981)) (lf 1711436586065756268)) (node (node (lf 936845490254889100) (lf 16912449564) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 11585104751532353863706) (lf 950367283447365652) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1843297) (lf 15570567272) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 303139) (lf 9371864816135868874792) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 14966734898) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 9002803834970951778346) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145))) (node (node (node (lf 1597587) (lf 954868685058244672) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 113262583201856) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 765688906225369100) (lf 53331750412361) (lf 53331750412361)) (lf 139104933028069)) (node (node (lf 1155085) (lf 1008898681950502940) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 1004393985495842824) (lf 16308936883) (lf 16308936883)) (node (lf 761931) (lf 129752305074196) (lf 761931) (lf 761931)) (lf 9335178535360133824700)) (node (node (lf 12147925125) (lf 7084360459103108497438) (lf 12147925125) (lf 12147925125)) (node (lf 69823350956063) (lf 1004393987374891044) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 6567833613938326896676) (lf 1892581) (lf 1892581)) (lf 3326259)) (node (node (lf 99517413499013) (lf 7822230229749414133804) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527523827993837576) (lf 1004410481794383934) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1117020816129425576) (lf 130853293113386) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309941))) (node (node (node (lf 13221568645) (lf 1144026463994478627) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 9372081002112122585152) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 129751768203276) (lf 1744981) (lf 1744981)) (lf 8523817079)) (node (node (lf 2080497675) (lf 12080021532) (lf 2080497675) (lf 2080497675)) (node (lf 99517816152213) (lf 1004392886252634124) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 792727003643379754) (lf 2056403) (lf 2056403)) (lf 9408965512754617893054)) (node (node (lf 237595) (lf 9150485867354883948574) (lf 237595) (lf 237595)) (node (lf 1441187619047669808) (lf 14966620196) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 1098968476816965668) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 22542605918217) (lf 9150593961442522431532) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1071979320820219984) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 104465416306736) (lf 15772246187) (lf 15772246187)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (node (lf 4228259883) (lf 9150593979034708475980) (lf 4228259883) (lf 4228259883)) (node (lf 680007) (lf 129751902421006) (lf 680007) (lf 680007)) (lf 136905708437720)) (node (node (lf 11879587983) (lf 1144024264971190300) (lf 11879587983) (lf 11879587983)) (node (lf 12752142502) (lf 116008006647822) (lf 12752142502) (lf 12752142502)) (node (lf 8389369885) (lf 104464342564920) (lf 8389369885) (lf 8389369885)) (lf 3293453)) (node (node (lf 105014166282383) (lf 9372080983420424912926) (lf 105014166282383) (lf 105014166282383)) (node (lf 1613893) (lf 14161362986) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 792724797640802342) (lf 15906676901) (lf 15906676901)) (lf 3293521)) (node (node (lf 57727649128457) (lf 8265060178308352278580) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344237589254090412032012) (lf 765699906710355976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 129754318340146) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 136350381572124)))) (node (node (node (node (lf 1106053) (lf 1144021519279570988) (lf 1106053) (lf 1106053)) (node (lf 876587) (lf 9372080995515052818484) (lf 876587) (lf 876587)) (node (lf 131405666967755) (lf 1062937482385784844) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 1099008064067895404) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 864777994168942620) (lf 1006739467) (lf 1006739467)) (node (lf 3288703017) (lf 9298276029010826690656) (lf 3288703017) (lf 3288703017)) (node (lf 8120967257) (lf 846774596413046804) (lf 8120967257) (lf 8120967257)) (lf 1711436585663037532)) (node (node (lf 10403094675) (lf 6641584558137745408030) (lf 10403094675) (lf 10403094675)) (node (lf 139100905971885) (lf 1098994317488193556) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457315920) (lf 6494001601647080685604) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227941)) (node (node (lf 1368227) (lf 116559507521576) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 116012436029496) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 97867943788586) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178857))) (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 9150539929242110165056) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448525) (lf 6567833600744187363340) (lf 14027448525) (lf 14027448525)) (lf 136905641205941)) (node (node (lf 9887797112474035109892) (lf 1144006672784883740) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638579221) (lf 122604673761288) (lf 31339638579221) (lf 31339638579221)) (node (lf 614427) (lf 90170691354660) (lf 614427) (lf 614427)) (lf 14093884496544902398014)) (node (node (lf 2080563219) (lf 9150395795362336374814) (lf 2080563219) (lf 2080563219)) (node (lf 8523341855) (lf 950357388916310052) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 8560081973902582349860) (lf 1876131) (lf 1876131)) (lf 3359035)) (node (node (lf 8412490009117514285188) (lf 9371756731943835041836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614601) (lf 1071979319612260414) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020815994978472) (lf 8707664940288851722288) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3408249))) (node (node (node (lf 11074183301) (lf 954876383787122766) (lf 11074183301) (lf 11074183301)) (node (lf 130304812916909) (lf 8265096218100487585864) (lf 130304812916909) (lf 130304812916909)) (node (lf 102762974726248130400632852) (lf 90169483231246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2040055)) (node (node (lf 13892706439) (lf 918839882200645660) (lf 13892706439) (lf 13892706439)) (node (lf 134702859460773) (lf 950363984375562252) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056347) (lf 855777398426681386) (lf 2056347) (lf 2056347)) (lf 3260675)) (node (node (lf 86871821664394) (lf 113260301500446) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691323553) (lf 122606687027238) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852630117) (lf 1062952877159186468) (lf 7852630117) (lf 7852630117)) (lf 3375433)) (node (node (lf 57727649128487) (lf 139649520484396) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 1099005866588143720) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944845590572) (lf 129754184122416) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3441023))) (node (node (node (lf 9740205152082650513412) (lf 16643981347) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288653839) (lf 139651667968076) (lf 3288653839) (lf 3288653839)) (node (lf 581655) (lf 10738630676) (lf 581655) (lf 581655)) (lf 2056315)) (node (node (lf 11879424137) (lf 1144026463994478620) (lf 11879424137) (lf 11879424137)) (node (lf 135252682358950) (lf 1004407180038225934) (lf 135252682358950) (lf 135252682358950)) (node (lf 14832804045) (lf 1310776) (lf 14832804045) (lf 14832804045)) (lf 3277077)) (node (node (lf 999903581619609742) (lf 98967321215016) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 97926681115943859833552900) (lf 122608164405296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 96768163708966) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473749)) (node (node (lf 128104447402149) (lf 9371864822732938641460) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 96766150443016) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 129754989428792) (lf 1957999) (lf 1957999)) (lf 864780749256523806)))) (node (node (node (node (lf 1597573) (lf 1008905283517022260) (lf 1597573) (lf 1597573)) (node (lf 1053936882281627786) (lf 9371846814931498893376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 6567779557548658819084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329169461) (lf 134153170223166) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403029131) (lf 1008893184392282140) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766697) (lf 139654620758136) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711885013) (lf 1062930883168108564) (lf 16711885013) (lf 16711885013)) (lf 139104664527069)) (node (node (lf 1220629) (lf 9297915704756752678942) (lf 1220629) (lf 1220629)) (node (lf 138551150149804) (lf 122607358967856) (lf 138551150149804) (lf 138551150149804)) (node (lf 1013431976714698912) (lf 91270471270436) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457325)) (node (node (lf 29140078370853) (lf 9298167911833444024360) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 129757338239032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 1062952877561839658) (lf 136904835915977) (lf 136904835915977)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 1144019869408149568) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 9150593972437638709312) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 96766418878476) (lf 15101206733) (lf 15101206733)) (lf 139104664330421)) (node (node (lf 9887797121271134789636) (lf 927836086473162780) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987412501) (lf 1044957718224109576) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810643) (lf 11007164452) (lf 1810643) (lf 1810643)) (lf 140204578889967)) (node (node (lf 14563942537) (lf 7527136360068471586846) (lf 14563942537) (lf 14563942537)) (node (lf 17114325151) (lf 950367284521107492) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 801730897383931940) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 10847144904496058220550) (lf 7822338316140471222316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 1044957722250641476) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1044931877552980016) (lf 7315742763) (lf 7315742763)) (lf 3187075))) (node (node (node (lf 1105927) (lf 1135020368882270286) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 136352864600136) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117540287063797563540) (lf 93468018163726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023655)) (node (node (lf 927828394254614662) (lf 12885426204) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675319574692) (lf 950340894765252622) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321741) (lf 1062942981286101034) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 1279072873654468620) (lf 123155906297886) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115624304800) (lf 1062972118746890278) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564517) (lf 104464611000356) (lf 7852564517) (lf 7852564517)) (lf 3244363)) (node (node (lf 31339370061861) (lf 8265006135112823734324) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634004080183119200394) (lf 1099008065611399276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639725) (lf 11945836594) (lf 139104127639725) (lf 139104127639725)) (lf 98966985670684))) (node (node (node (lf 1122439) (lf 16913031292) (lf 1122439) (lf 1122439)) (node (lf 7449485327) (lf 123159127523406) (lf 7449485327) (lf 7449485327)) (node (lf 1777863) (lf 846766899831537684) (lf 1777863) (lf 1777863)) (lf 1007731)) (node (node (lf 14027202701) (lf 1008922871206674460) (lf 14027202701) (lf 14027202701)) (node (lf 66524816023593) (lf 1044957718626762766) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 130854501482606) (lf 794719) (lf 794719)) (lf 3391773)) (node (node (lf 15100813471) (lf 7822284270745919422504) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853765) (lf 1004417077924724784) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 855787294433984550) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 97318121808009) (lf 116560312827956) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886822541) (lf 127552476479496) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017663206) (lf 936856480001851448) (lf 139654017663206) (lf 139654017663206)) (lf 864783498371137576)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 9150503900445091135552) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 90169349013516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 9003074085033454960744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476787339) (lf 1144001175226662940) (lf 11476787339) (lf 11476787339)) (node (lf 105564995944616) (lf 950337595827666952) (lf 105564995944616) (lf 105564995944616)) (node (lf 1843417) (lf 1098981673104474132) (lf 1843417) (lf 1843417)) (lf 1139548161054703836)) (node (node (lf 10182836931262867980292) (lf 8264916051025648255006) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362592287) (lf 1310803) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 846770199440212004) (lf 876647) (lf 876647)) (lf 3162419)) (node (node (lf 88255274414891845003001860) (lf 139649252048936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 130856045215854) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 114360618450986) (lf 136904835899561) (lf 136904835899561)) (lf 3342701))) (node (node (node (lf 4630814725) (lf 927853686511222860) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 138551351017536) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 9395699724) (lf 1745107) (lf 1745107)) (lf 9150688575524852891828)) (node (node (lf 13758472325) (lf 1116987273641295900) (lf 13758472325) (lf 13758472325)) (node (lf 64324987297813) (lf 1098994316682887176) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 103365234393126) (lf 1827019) (lf 1827019)) (lf 1148555360443678942)) (node (node (lf 14496727176) (lf 9150449838557864919070) (lf 14496727176) (lf 14496727176)) (node (lf 1441187619047669808) (lf 1062972118612672548) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990851) (lf 97867541135396) (lf 1990851) (lf 1990851)) (lf 3506497)) (node (node (lf 1035920284480454790) (lf 116559775957036) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7969930299079227113608) (lf 13154017348) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 1062952877964492848) (lf 16846282987) (lf 16846282987)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 14228414548) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 113263388508236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 729171) (lf 103363622928398) (lf 729171) (lf 729171)) (lf 13872496543863466033208)) (node (node (lf 14026924173) (lf 918844280247222300) (lf 14026924173) (lf 14026924173)) (node (lf 12819259559) (lf 1004393985898496014) (lf 12819259559) (lf 12819259559)) (node (lf 8389369941) (lf 11812470832) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 10551960982613777399830) (lf 138549069316126) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 1004399485335765034) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 130852890460196) (lf 15638241477) (lf 15638241477)) (lf 3359055)) (node (node (lf 57728185999397) (lf 9371810779537410097204) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 15973638254) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 1098981675117740082) (lf 130307497500845) (lf 130307497500845)) (lf 123156241842204))) (node (node (node (lf 11342520453) (lf 1144050653250650179) (lf 11342520453) (lf 11342520453)) (node (lf 4228210703) (lf 136353669906516) (lf 4228210703) (lf 4228210703)) (node (lf 1827015) (lf 8707628896098669903892) (lf 1827015) (lf 1827015)) (lf 16980599019)) (node (node (lf 14027202721) (lf 15033171996) (lf 14027202721) (lf 14027202721)) (node (lf 1414197357364789290) (lf 14161133582) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1843423) (lf 1062957274937262148) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 1581217) (lf 9298023796645367906344) (lf 1581217) (lf 1581217)) (node (lf 7822338331541218279556) (lf 14966718512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 6567833617236861780010) (lf 16040911047) (lf 16040911047)) (lf 3375457)) (node (node (lf 792726454291169416) (lf 123157382692916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898132620) (lf 8707529812508821061644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983758) (lf 16375513144) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 1134999473395925027))))) (node (node (node (node (node (lf 90119) (lf 13087637548) (lf 90119) (lf 90119)) (node (lf 1044931881915941000) (lf 138550545711156) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100949364644900102929465414) (lf 103364831576076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 13154877508) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490266249) (lf 756691601501437980) (lf 13490266249) (lf 13490266249)) (node (lf 7449600015) (lf 136354475212896) (lf 7449600015) (lf 7449600015)) (node (lf 5973385289) (lf 8707655917696434176020) (lf 5973385289) (lf 5973385289)) (lf 1711436586065756252)) (node (node (lf 936845490254872712) (lf 17046683676) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 106115557138605) (lf 1044951121959649300) (lf 106115557138605) (lf 106115557138605)) (node (lf 12986944728738600517712) (lf 1099008062188847212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522847)) (node (node (lf 319523) (lf 113260972589096) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 14161510456) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 96768432144426) (lf 1908841) (lf 1908841)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 1008911880586788928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 9298086860234290741312) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 846770197829599244) (lf 53331750395977) (lf 53331750395977)) (lf 139104933028053)) (node (node (lf 24740957888523) (lf 11274616860) (lf 24740957888523) (lf 24740957888523)) (node (lf 1089970077883973778) (lf 1004396184519131144) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1007709) (lf 134150351650836) (lf 1007709) (lf 1007709)) (lf 1139544861982818492)) (node (node (lf 14295408773) (lf 7379508364282998194206) (lf 14295408773) (lf 14295408773)) (node (lf 516127) (lf 1004396186398179364) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 792723698129174564) (lf 1925349) (lf 1925349)) (lf 3178809)) (node (node (lf 125906229502117) (lf 8264952087519248678956) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 1004417078864248894) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 134151828045866) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342709))) (node (node (node (lf 10000375941) (lf 1144026466477916236) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 112163608428616) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135043605) (lf 134149814779916) (lf 64327135043605) (lf 64327135043605)) (lf 16712130803)) (node (node (lf 5301854223) (lf 1116991671687872540) (lf 5301854223) (lf 5301854223)) (node (lf 134702322573477) (lf 1004393985764278284) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 801734202898137130) (lf 1728667) (lf 1728667)) (lf 3162371)) (node (node (lf 253979) (lf 112160789856286) (lf 253979) (lf 253979)) (node (lf 175926222979120) (lf 1004396186532397094) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852597349) (lf 11006312484) (lf 7852597349) (lf 7852597349)) (lf 3260741)) (node (node (lf 57727112241189) (lf 9371954890327439704108) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 14161674320) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 9003056039848619868208) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103))) (node (node (node (lf 891803995215036551) (lf 1135030264486920288) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 3288686607) (lf 9371954907919625748556) (lf 3288686607) (lf 3288686607)) (node (lf 679959) (lf 765699907515662356) (lf 679959) (lf 679959)) (lf 1121531563521933528)) (node (node (lf 14027071631) (lf 13690830876) (lf 14027071631) (lf 14027071631)) (node (lf 16510337202) (lf 122605076414478) (lf 16510337202) (lf 16510337202)) (node (lf 15101305045) (lf 127554087092280) (lf 15101305045) (lf 15101305045)) (lf 3326221)) (node (node (lf 105014032031887) (lf 94569274638376) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 14966669354) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 846773498109362214) (lf 16443547845) (lf 16443547845)) (lf 3375445)) (node (node (lf 57728185999369) (lf 112162266251316) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 1062937482117349384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 134152364916786) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 138549404860444)))) (node (node (node (node (lf 1138821) (lf 864790095440904244) (lf 1138821) (lf 1138821)) (node (lf 94569476931722) (lf 7822320312737077985344) (lf 94569476931722) (lf 94569476931722)) (node (lf 131405666967751) (lf 10738565132) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867093) (lf 15839232108) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885787659) (lf 900806791724777500) (lf 2885787659) (lf 2885787659)) (node (lf 4362477613) (lf 9372063005305799114848) (lf 4362477613) (lf 4362477613)) (node (lf 8120901705) (lf 8707664924895688933396) (lf 8120901705) (lf 8120901705)) (lf 139105067245805)) (node (node (lf 12013707411) (lf 7084306415907579953182) (lf 12013707411) (lf 12013707411)) (node (lf 105565801316524) (lf 14161182740) (lf 105565801316524) (lf 105565801316524)) (node (lf 1013431976714764496) (lf 747687701855387684) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309861)) (node (node (lf 1400995) (lf 9298113868637915480104) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 127557509644344) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 1062942977796014122) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211625))) (node (node (node (lf 2483101701) (lf 1116998271643877440) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 9298113881832055013440) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448521) (lf 792710503989641228) (lf 14027448521) (lf 14027448521)) (lf 136905641074869)) (node (node (lf 9887797121270128132100) (lf 810742494416699420) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864371) (lf 122608164077576) (lf 64325255864371) (lf 64325255864371)) (node (lf 1007643) (lf 103365100175396) (lf 1007643) (lf 1007643)) (lf 14093884496544365527102)) (node (node (lf 2080563207) (lf 9297969747952281223198) (lf 2080563207) (lf 2080563207)) (node (lf 12953575583) (lf 116009483042852) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 8707655926492527198244) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 8412526037914533249156) (lf 105564659515436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035269) (lf 14966833214) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 97868346441776) (lf 1925227) (lf 1925227)) (lf 3424633))) (node (node (node (lf 13221666949) (lf 1008919579315667022) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 116561655005256) (lf 130304007577741) (lf 130304007577741)) (node (lf 134705007206597) (lf 846767998940528654) (lf 134705007206597) (lf 134705007206597)) (lf 2023667)) (node (node (lf 13892837519) (lf 927847081589604380) (lf 13892837519) (lf 13892837519)) (node (lf 134702859460757) (lf 1004407179904008204) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956932425629850) (lf 882798996190953514) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3285391)) (node (node (lf 15944730714125) (lf 116558836432926) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557105825) (lf 116011094556710) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693637) (lf 1071960076413943844) (lf 7315693637) (lf 7315693637)) (lf 3408201)) (node (node (lf 31338833174537) (lf 7379562419573154644020) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 15570985064) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 134152230699056) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3473791))) (node (node (node (lf 9740205152082650513412) (lf 16644333688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449485351) (lf 9372062994310682837068) (lf 7449485351) (lf 7449485351)) (node (lf 974871) (lf 6493992585651732906004) (lf 974871) (lf 974871)) (lf 8523849851)) (node (node (lf 14026907785) (lf 13825064988) (lf 14026907785) (lf 14026907785)) (node (lf 35737953542185) (lf 950367283044712462) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353237) (lf 104466222415934) (lf 16980353237) (lf 16980353237)) (lf 3293461)) (node (node (lf 999903581552459918) (lf 9297969753449839362088) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111747322053) (lf 1004407182319927344) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 936839987327336486) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 97318121824393) (lf 113261777895476) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306960662733) (lf 9127264264) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735119) (lf 130854501072952) (lf 8523735119) (lf 8523735119)) (lf 927848736225869854)))) (node (node (node (node (lf 1138823) (lf 1008913530995081268) (lf 1138823) (lf 1138823)) (node (lf 128654337392778) (lf 7822338327135587500096) (lf 128654337392778) (lf 128654337392778)) (node (lf 8191291231262545068174) (lf 738667308461096972) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 112434528969722038816768052) (lf 8560226106682844512324) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11476770955) (lf 10603446300) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 139654889193596) (lf 11879686313) (lf 11879686313)) (node (lf 1777877) (lf 1098959680723943444) (lf 1777877) (lf 1777877)) (lf 139104664527037)) (node (node (lf 46731190509587) (lf 9371702681051725103134) (lf 46731190509587) (lf 46731190509587)) (node (lf 1135012671898681516) (lf 122608298491966) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1013431976446263456) (lf 6494019616045590200356) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457327)) (node (node (lf 88253503491431971867082756) (lf 9371954888128416448552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 134154579509304) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 1071960076816597034) (lf 136904835915945) (lf 136904835915945)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 927851487487967304) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 9298167925027583557696) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101206729) (lf 8707664920497642422284) (lf 15101206729) (lf 15101206729)) (lf 9298276040563618513108)) (node (node (lf 11610988683) (lf 954857684640038940) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 1062972116733624328) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 765703206855852070) (lf 1810635) (lf 1810635)) (lf 140204578889919)) (node (node (lf 10738630792) (lf 7822284265248361283614) (lf 10738630792) (lf 10738630792)) (node (lf 139650863194270) (lf 1044951123033391140) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990891) (lf 846774597486788644) (lf 1990891) (lf 1990891)) (lf 3375425)) (node (node (lf 11342766215) (lf 9150503889449974857772) (lf 11342766215) (lf 11342766215)) (node (lf 128107668971721) (lf 1071972722945146948) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 1062946276330897456) (lf 16040960235) (lf 16040960235)) (lf 3219847))) (node (node (node (lf 1006706695) (lf 1144027568137027662) (lf 1006706695) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 138551887888456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406036) (lf 846773496498749454) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 9597722761) (lf 1116998268757737500) (lf 9597722761) (lf 9597722761)) (node (lf 1098981675319574676) (lf 122606285078542) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389402717) (lf 1098971778305130538) (lf 8389402717) (lf 8389402717)) (lf 3178761)) (node (node (lf 10478164980977407000588) (lf 9150593953745941037086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624206496) (lf 1098994318696153126) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778560549) (lf 127554355527716) (lf 6778560549) (lf 6778560549)) (lf 3375437)) (node (node (lf 26940786647049) (lf 105565196386356) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 15839420524) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 855787295239290930) (lf 130307900154029) (lf 130307900154029)) (lf 105564055535644))) (node (node (node (lf 11342520455) (lf 17047249022) (lf 11342520455) (lf 11342520455)) (node (lf 4228210727) (lf 136353267253326) (lf 4228210727) (lf 4228210727)) (node (lf 2023641) (lf 9002749779680795328532) (lf 2023641) (lf 2023641)) (lf 1007723)) (node (node (lf 11879587977) (lf 14227767324) (lf 11879587977) (lf 11879587977)) (node (lf 1405189058262892584) (lf 1062965520066510862) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 778319) (lf 134153036365940) (lf 778319) (lf 778319)) (lf 3440925)) (node (node (lf 12953329823) (lf 8265006128515753967656) (lf 12953329823) (lf 12953329823)) (node (lf 125908377247941) (lf 1044957720908464176) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 1071960076548161574) (lf 16577798375) (lf 16577798375)) (lf 3490139)) (node (node (lf 128104984289445) (lf 9150539922645040398388) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132676) (lf 134149546344456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407344877774) (lf 13153894456) (lf 131407344877774) (lf 131407344877774)) (lf 1008898686447255592)))) (node (node (node (node (lf 1204363) (lf 1116991674574110772) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 9371864829330008408128) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 91268860657676) (lf 1712209) (lf 1712209)) (node (lf 136905641320629) (lf 130857722298476) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476885643) (lf 810740295393411100) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1004380791356112904) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 12617678868) (lf 16711885001) (lf 16711885001)) (lf 1139548161054703804)) (node (node (lf 10182981059645083369476) (lf 94568603549726) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523358271) (lf 1728672) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 8707628904894762926116) (lf 942183) (lf 942183)) (lf 3227955)) (node (node (lf 88255274414894044026257412) (lf 9298275998224501112872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 130856850522222) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 9003056036550084984874) (lf 128108474212521) (lf 128108474212521)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1008918479804039244) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059277) (lf 139650862661696) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728707) (lf 1062952875548573708) (lf 1728707) (lf 1728707)) (lf 9298262528114529304756)) (node (node (lf 13758734477) (lf 1144008871808172060) (lf 13758734477) (lf 13758734477)) (node (lf 103915996995749) (lf 1004380791624548364) (lf 103915996995749) (lf 103915996995749)) (node (lf 2056415) (lf 1044926383753330726) (lf 2056415) (lf 2056415)) (lf 1148555360443547838)) (node (node (lf 14496825480) (lf 9298023791147809767454) (lf 14496825480) (lf 14496825480)) (node (lf 1441187619047669808) (lf 1071972720797663268) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 936838887815708708) (lf 1990819) (lf 1990819)) (lf 3522881)) (node (node (lf 1384489) (lf 9150539918246993887276) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 14161576004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 1071960077219250224) (lf 16040943819) (lf 16040943819)) (lf 3441021))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 116561923440716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729159) (lf 855787292823371790) (lf 729159) (lf 729159)) (lf 13872496543862660726840)) (node (node (lf 10805698697) (lf 13422362652) (lf 10805698697) (lf 10805698697)) (node (lf 16577454259) (lf 1004396184921784334) (lf 16577454259) (lf 16577454259)) (node (lf 6241820701) (lf 103366039699506) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 10551960982613777399822) (lf 139648580960286) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 1004407181917274154) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 134151425392676) (lf 15638241445) (lf 15638241445)) (lf 3457359)) (node (node (lf 57727112224777) (lf 8265042163909842763828) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 15973736558) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 12617924658) (lf 139104127393965) (lf 139104127393965)) (lf 123158389325852))) (node (node (node (lf 11342520453) (lf 1144050657881211000) (lf 11342520453) (lf 11342520453)) (node (lf 7449600043) (lf 138552693194836) (lf 7449600043) (lf 7449600043)) (node (lf 2023647) (lf 93468420816916) (lf 2023647) (lf 2023647)) (lf 17114816755)) (node (node (lf 792721504878035080) (lf 1135030259721961500) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 1414197357364789274) (lf 14966439950) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1827023) (lf 13154648132) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 1843361) (lf 9371810772940340330536) (lf 1843361) (lf 1843361)) (node (lf 8412634141899923931268) (lf 950367285460631602) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 792726996664057898) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 1044931881915957412) (lf 9150593965840568942644) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854107422429315212) (lf 81373255860236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679219) (lf 1071961177536184382) (lf 7852679219) (lf 7852679219)) (lf 1134999473396146216))))) (node (node (node (node (node (lf 155655) (lf 1116987273641484332) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 882793497290637324) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846315699) (lf 13960183888) (lf 16846315699) (lf 16846315699))) (node (node (lf 13490266249) (lf 774706000279355420) (lf 13490266249) (lf 13490266249)) (node (lf 11142112670088564097038) (lf 138553498501216) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 8120901717) (lf 96766955749396) (lf 8120901717) (lf 8120901717)) (lf 1711436586065690716)) (node (node (lf 3422724115) (lf 1135043453861691420) (lf 3422724115) (lf 3422724115)) (node (lf 139101174472885) (lf 1062965520469164052) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 15839002732) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178789)) (node (node (lf 417827) (lf 9298086847040151207976) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 122608297689144) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 846774597889441834) (lf 66527500509225) (lf 66527500509225)) (lf 3539297))) (node (node (node (lf 1089541) (lf 1008913531800387648) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 8265096213702441074752) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513254010252525640) (lf 8707628891700623392780) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 139104933028021)) (node (node (lf 42334217805837) (lf 1116985074618007580) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1004399483054063624) (lf 1482805) (lf 1482805)) (node (lf 761883) (lf 747687708834709540) (lf 761883) (lf 761883)) (lf 2089087)) (node (node (lf 14295670933) (lf 7527082316872943042590) (lf 14295670933) (lf 14295670933)) (node (lf 1040447) (lf 950356289404665892) (lf 1040447) (lf 1040447)) (node (lf 1990885) (lf 846773497975144484) (lf 1990885) (lf 1990885)) (lf 3227961)) (node (node (lf 6641602578041397330052) (lf 98967589650476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 110514274869385) (lf 1044957721847988286) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150634525732254580904) (lf 801737494453698608) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1144026463994478659) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 9371864833728054919240) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 765699907113009166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114800375)) (node (node (lf 10671480971) (lf 1144013269854748700) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573461) (lf 1004396184787566604) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056395) (lf 93469226237994) (lf 2056395) (lf 2056395)) (lf 3195139)) (node (node (lf 10671579283) (lf 9150503881753393463326) (lf 10671579283) (lf 10671579283)) (node (lf 106115691421873) (lf 1004399485067329574) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258181) (lf 855787294299766820) (lf 7047258181) (lf 7047258181)) (lf 3293509)) (node (node (lf 31339370061863) (lf 136350985551916) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 14966980688) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 127555160834096) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 1122313) (lf 1144037461594194016) (lf 1122313) (lf 1122313)) (node (lf 7449485355) (lf 136353133035596) (lf 7449485355) (lf 7449485355)) (node (lf 778263) (lf 87970862792724) (lf 778263) (lf 778263)) (lf 136905708339416)) (node (node (lf 14027202703) (lf 1117004865827602460) (lf 14027202703) (lf 14027202703)) (node (lf 16510238886) (lf 116011094360078) (lf 16510238886) (lf 16510238886)) (node (lf 15101305037) (lf 129753110380600) (lf 15101305037) (lf 15101305037)) (lf 3178773)) (node (node (lf 999887088878043278) (lf 7084360464600666636328) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 97926681079912863791333380) (lf 1004400585250062384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 7674638259462424887334) (lf 16443547813) (lf 16443547813)) (lf 3391829)) (node (node (lf 97318121824421) (lf 9150503893848021368884) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 90169080578056) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 104466221613112) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 138551552344092)))) (node (node (node (node (lf 1204357) (lf 878307492533633076) (lf 1204357) (lf 1204357)) (node (lf 128654404575394) (lf 8265042170506912530496) (lf 128654404575394) (lf 128654404575394)) (node (lf 131405666967695) (lf 6272631652368769122316) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867061) (lf 15973449838) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033271307) (lf 918821190502694940) (lf 5033271307) (lf 5033271307)) (node (lf 4362477609) (lf 9372081019704308629600) (lf 4362477609) (lf 4362477609)) (node (lf 15101272277) (lf 9002812830075578630164) (lf 15101272277) (lf 15101272277)) (lf 139105067245757)) (node (node (lf 12013756563) (lf 8264898036627138740254) (lf 12013756563) (lf 12013756563)) (node (lf 138551351550132) (lf 122606687879206) (lf 138551351550132) (lf 138551351550132)) (node (lf 8302034753247350751392) (lf 7674593222366639472676) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326245)) (node (node (lf 1466531) (lf 123156577386536) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 127558314950712) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757367775272) (lf 11408965674) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 1135012670153392192) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 9371900858127027437632) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 846773496364531724) (lf 15101206735) (lf 15101206735)) (lf 139104664461525)) (node (node (lf 9887797121271134789642) (lf 900814488306286620) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 29140480991253) (lf 1004407179635572744) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608356753915930) (lf 1044925284241702948) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884494345342271550)) (node (node (lf 10805747849) (lf 9371756724247253647390) (lf 10805747849) (lf 10805747849)) (node (lf 17114341567) (lf 122606552809508) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 9002803831672416895012) (lf 1990887) (lf 1990887)) (lf 3506491)) (node (node (lf 8412526040113556504708) (lf 8265042159511796252716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 1004417079266902084) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 103365904629808) (lf 7449976939) (lf 7449976939)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 1117005970372755534) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 123158724870216) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704470204565) (lf 91268994875406) (lf 134704470204565) (lf 134704470204565)) (lf 17114783975)) (node (node (lf 113810124955787) (lf 954868679756480540) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322458773) (lf 1071979316256817164) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 936842191719497770) (lf 1810525) (lf 1810525)) (lf 3293443)) (node (node (lf 10478164980977407000588) (lf 9150539910550412492830) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305052832) (lf 122608164323366) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693605) (lf 1098981674178215972) (lf 7315693605) (lf 7315693605)) (lf 3424585)) (node (node (lf 57728185999399) (lf 7527136372163099492404) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 1071986467847127148) (lf 15772278987) (lf 15772278987)) (node (lf 110016824868412175078228012) (lf 1062947375842525234) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3506559))) (node (node (node (lf 1188989886728839174) (lf 16643981379) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 4228259855) (lf 9372081008709192351820) (lf 4228259855) (lf 4228259855)) (node (lf 1777875) (lf 6567779561946705330196) (lf 1777875) (lf 1777875)) (lf 1024123)) (node (node (lf 11879587981) (lf 1117005965339246620) (lf 11879587981) (lf 11879587981)) (node (lf 66524816023605) (lf 1004410478573158414) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353229) (lf 127555966599272) (lf 16980353229) (lf 16980353229)) (lf 3326229)) (node (node (lf 1319071) (lf 9371756729744811786280) (lf 1319071) (lf 1319071)) (node (lf 112713432342661) (lf 950367285326413872) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 1044926379994841126) (lf 7449944167) (lf 7449944167)) (lf 3539285)) (node (node (lf 128104984289447) (lf 9298086853637220974644) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323533) (lf 12617580552) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485263) (lf 1540152) (lf 140203773485263) (lf 140203773485263)) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 12080021539) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 8265060184905422045248) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 846766899294666764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434676543674628493180980) (lf 129755526299716) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13624254603) (lf 1116979577059786780) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 9372081032898448162936) (lf 12953460909) (lf 12953460909)) (node (lf 15101272265) (lf 9932570644) (lf 15101272265) (lf 15101272265)) (lf 139104664395965)) (node (node (lf 46731190509573) (lf 6641602572536254922782) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564735) (lf 129757338665068) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 6567806592340562624548) (lf 843877) (lf 843877)) (lf 3211569)) (node (node (lf 88255274414894044227608610) (lf 136350717116456) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 1826872) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 12617859114) (lf 128108608430249) (lf 128108608430249)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 13423370312) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 9371954901322555981888) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322191048) (lf 97865930522636) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 9298276040563618513076)) (node (node (lf 13758472331) (lf 1008900880973791260) (lf 13758472331) (lf 13758472331)) (node (lf 64325255864357) (lf 1071972718918615048) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 801732003874881574) (lf 2056413) (lf 2056413)) (lf 140204578824383)) (node (node (lf 118757994430600) (lf 8265006123018195828766) (lf 118757994430600) (lf 118757994430600)) (node (lf 1581121) (lf 1044957720103157796) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 8707664933691781955620) (lf 1925315) (lf 1925315)) (lf 3408193)) (node (node (lf 15503532199) (lf 9371864818334892130348) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035209) (lf 1071979320014913604) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 11811618864) (lf 16846266603) (lf 16846266603)) (lf 3375485))) (node (node (node (lf 2617319431) (lf 1008922871206674467) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 139651399532616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 96766553096206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306077753)) (node (node (lf 10805698701) (lf 1135012667535654940) (lf 10805698701) (lf 10805698701)) (node (lf 1098977826827436180) (lf 950349690858405902) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321693) (lf 11409817642) (lf 6510321693) (lf 6510321693)) (lf 3211529)) (node (node (lf 1302559) (lf 9298167906335885885470) (lf 1302559) (lf 1302559)) (node (lf 106115489988768) (lf 14161330214) (lf 106115489988768) (lf 106115489988768)) (node (lf 15906709733) (lf 9003074047650059616292) (lf 15906709733) (lf 15906709733)) (lf 3457357)) (node (node (lf 57727649128485) (lf 9150449850652492824628) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 15839518828) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590605) (lf 1062952878098710578) (lf 139104127590605) (lf 139104127590605)) (lf 107215269134364))) (node (node (node (lf 110512261111943) (lf 1144050653250650147) (lf 110512261111943) (lf 110512261111943)) (node (lf 2886000655) (lf 123159530176596) (lf 2886000655) (lf 2886000655)) (node (lf 1728711) (lf 90169885884436) (lf 1728711) (lf 1728711)) (lf 17114833147)) (node (node (lf 14027071625) (lf 1117009263874179100) (lf 14027071625) (lf 14027071625)) (node (lf 4228276267) (lf 1071972719321268238) (lf 4228276267) (lf 4228276267)) (node (lf 1040479) (lf 1540256) (lf 1040479) (lf 1040479)) (lf 3473693)) (node (node (lf 15100813471) (lf 105564391079976) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289221) (lf 1062972119417978928) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 12617826342) (lf 15638257863) (lf 15638257863)) (lf 3539291)) (node (node (lf 128104447385737) (lf 9298113875234985246772) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 6272559594774731063308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663182) (lf 15570108472) (lf 139654017663182) (lf 139654017663182)) (lf 1008913530189774888)))) (node (node (node (node (lf 1597579) (lf 1144013272338382900) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 7822347334334842257472) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 6494019602851450667020) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664576213) (lf 134156257230956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624500363) (lf 864783491727163420) (lf 13624500363) (lf 13624500363)) (node (lf 11289920812058490978322) (lf 950340894362599432) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777865) (lf 104463537258516) (lf 1777865) (lf 1777865)) (lf 1139548161054572732)) (node (node (lf 12147925139) (lf 9150359766565317345310) (lf 12147925139) (lf 12147925139)) (node (lf 4362592287) (lf 1826976) (lf 4362592287) (lf 4362592287)) (node (lf 942187) (lf 9002776810074652622884) (lf 942187) (lf 942187)) (lf 3277107)) (node (node (lf 99517413531813) (lf 9372062974519473537064) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485877828) (lf 1728700) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 9003074050948594499626) (lf 136904835670185) (lf 136904835670185)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 13691805772) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884139) (lf 9298276011418640646208) (lf 130304812884139) (lf 130304812884139)) (node (lf 1990867) (lf 1098981672567603212) (lf 1990867) (lf 1990867)) (lf 9298276040562678857908)) (node (node (lf 918828891447050372) (lf 864790088797028380) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996995733) (lf 122606285062156) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826971) (lf 1062940782262845478) (lf 1826971) (lf 1826971)) (lf 1148555359906676926)) (node (node (lf 1269787) (lf 9371810767442782191646) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 1071979317867429924) (lf 175926223028280) (lf 175926223028280)) (node (lf 8929278100447367282850) (lf 1044925280483213348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 26940786663461) (lf 9371900847131911159852) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 14966882372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 1098981674983522352) (lf 16040943787) (lf 16040943787)) (lf 3473789))) (node (node (node (lf 11208351879) (lf 1135023665269669972) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 9371900864724097204300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 974937) (lf 1071960074937548814) (lf 974937) (lf 974937)) (lf 1121531563521933528)) (node (node (lf 11879440521) (lf 1117002666804314140) (lf 11879440521) (lf 11879440521)) (node (lf 16577355943) (lf 1004399483456716814) (lf 16577355943) (lf 16577355943)) (node (lf 8389369933) (lf 11946688562) (lf 8389369933) (lf 8389369933)) (lf 3195149)) (node (node (lf 10551960982613777367054) (lf 9298275992726942973982) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 1062972119015325738) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 846770199574429734) (lf 16443613413) (lf 16443613413)) (lf 3539279)) (node (node (lf 31339370061833) (lf 109963242962996) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 16376389748) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 104465550524466) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 1335324))) (node (node (node (lf 13490004101) (lf 1144052854756982908) (lf 13490004101) (lf 13490004101)) (node (lf 7449436175) (lf 139652204838996) (lf 7449436175) (lf 7449436175)) (node (lf 2023623) (lf 6567833605142233874452) (lf 2023623) (lf 2023623)) (lf 17114816747)) (node (node (lf 936836692953890952) (lf 1144037459110920220) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1414197357364723738) (lf 950349691261059092) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 2089183) (lf 13959954512) (lf 2089183) (lf 2089183)) (lf 3408159)) (node (node (lf 15101075617) (lf 109962437656616) (lf 15101075617) (lf 15101075617)) (node (lf 8412670170696942895236) (lf 1062965522482430002) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 846773498377797674) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 8560081976655523119240) (lf 9298167918430513791028) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898083468) (lf 747685508469276684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8255332403) (lf 1098982775300456510) (lf 8255332403) (lf 8255332403)) (lf 1008900885470511148))))))
set_option maxRecDepth 524288 in
private def p26616 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e409a4f87897212c40b44f858c1a3ca27c1c31f067d3b762798edd1ed93e060418e469eff16443d54f7d80f201cc0124f7b85de3de6308865a9eef190c77c4ee589e6122c26a8ee48e5b1eec3964f7588720d942234455892a115239ec73f0e793dce3e6875d8f3e1d727b8c6770d793dbe307865a9edb122c26b85069ed71aac78c85069ed3049c22a4f678af216927b2c09300493bc62ae81a89d8f0504336832902a23b1c7784f638a020cb47b0805902d53d86280832d1e4a3b0c0a380249e670a7417246fd8e6a1cec3e387850dfa1e0c799815a9d4310ec7504f5f863a13dc7af47058e7e1c127afc77b0f061f1c3c2872b0f8a1cec17f86ad1ebb099c1a04f5b99c233d415b8cac9eb3139c219850e8c8b1924322853e9dab3b540ad4f578e6a1cec3e387850dfa1e0c0ad84a70a0d3d563238f538942198a793cf270df93d4620785f49e9f19fc33e853e9e9b10ec27584549e9710ec22a4f4986da11427a3c42b07920fda7a2c5570bc13d0e05181529e8310ec2284f3f8f0a1e0a758c5b51d613cf60a181509e771bf43e38f398e6a0d0279bc5731e6b155c2d24f3388c2141a798cddd1aa23cbe1548dee9e5b1564333461d8c3a18ac29f4eed88723bb2795c77d0f761ee4794c66f0d093c8e27b8f229e4f1f1c3bd4ef189ee3bc2792c501065a05a2791c5070ef61f1c778c6fd0f8a3bc2788c4f71e213bce2718ef29e2b13ec78a4f218292031c0b34f1f865a0d4a78ec0971e370cfc77ac7830f0a1cea3b3cef50ecd3c663bd8f178f8e1f1277ec1191df93bce1918ef29e2b124c27285109e271aac3e287c70e6a0cfa788c4d51d9a3be43dc845f0f761df42834f0f89f63bba786c387077d3c2e71e86849e131eec3dc4f0789f20c6c0a2815a9e0b1ef43b4844a9e071df404b4f018eda1e143e086849dff05fc09c474d8ece1eec3a64ee989423ba23b4c7af0ed13bf626e8efb8872120c2258e45012d3be627b866d1d9a1aac77bc7b91deb1eec3e44ef389ee19b476687b90f761bfc3e48ef182b611b43554eef89323b62776c44b1dd71da43d786f502a13ba60b881389dcf15cc35d4ee58d0a141c71ece3d0f713b8e30d86230a7d1c0e3c287029dc30c5c0ad4edf8c96198a76ece3f02a13b6e3dd86f29db313a42884ed7894204e276ac33f1da71bf43e387349da319441724ecf89fe191c35e4ecd8cda1a12765c1511d931bf4763c7c70de117a627d85e89d8b191c31684930cc53b0e0a48168833300ec0cc4ec189d60db42294ebf812a39822bfc5810afe120275ec5bf0be53aee32886bc8a7314d429c810f05493ae629c852d00b606ea75bc045017d3ad62ab85a29d6715642d14eb18aae178a109c5b9012a09041094e839d061c22757c57d0be53ab604e84cc9d5712742404ea98b72083a163c18f058d3a9e2b286369d4b15e40f78e849d4715cc2f942c7821a0b1c7324ea189ca115274fc09b04213a761ac83df06d51d1e3bc87469d3716cc2e74e998aea14fa74bc23304253a561c580249d2702340584e9186b211141b44e8f8b5e172a746c08b01511e9624884808da715642d245bd809a16f2334c6d30f49198633084750cd11e3e3d3878e8dbf1ed436f4e8b865e17ca362c6c500111b1e36380089d131e9c3cb4e8786b21544222836a8f47062402582c9035d1c6e3d9871a8f43131c1fd46a58da21e8a34ec69d096e1a921c0c35d07011e7603184808e8b15cc2d246eb8e8a1e743d046cd820e1d1436686eb02393a1602f81ba9d071ed438b4e638312398a3cdc6d30f351c463d987109d0306240278569035901861af8061082215ec1c94e7f8c0a18da1ffc1e7031239fc0d585230a4a0ffa73fc00b001a06ec29682109cfb16e4108471f8d9a1c7a392c71b0f661c9273dc35d009e15a41be4e7986ba013c2b4837e8ddb0474368c6d10dd9001e0c380068783061c0e783c1000f001c14f43ff8376005410843f987fe12d41fc4e778b9e39d60588e738f321b8e3bc86e29ce31b84737c7a70e8539b60c4804f0ad206aa735c7970e171e9c3854e698a9e00dc0ce4e678b86027c1094e658c0a0a92731c5670c0a0a9400781ae9cc316fc10845e989ca123c28745e58bca14942f44e5f8f8e1bf272ec5610d35396e30282c50c7539665fa839b1c31395e10181fb0aba168272ac09f09992fd65f6865717e9394e04d85b9042939462be85b50bf516ae2d589408ea31e7c3a84e4f89f6125c21a850e8b5724442c389588b5316ac29185a89c9b13ec21d848f0901106627d84990a210ec627e8418874b0ec41d2848096e316fc2fa4b6f96e22dbc2404acb95962b342404e4b8b820842714ce2902da052401243c18ae206ca1dec3c108e60ef22dec35d089e15941c045bb8b7a16ec2664e49893e04ea723c49f027939163be85918f761d9a2c7c5910a2e163a721c1490141053e0a78e418ed21ebc37a4e3f8de638f63dd877c87c70f141f14e3b824e04ea233c46d08ce1aaa71cc4fd070e0f24214841488330e1c20c4e3789ca13a44a84e358c0e0a922fcc5bf042917de2fc852d0bed38ce250813c9c6313e40a2867102ba38be35587030f0a1f3a716c14305f938ae04e82129c53051c0b64e278ab21682712c2ef067d17462e885d70a7d388e2e985d90a7d025e279848309a2141a049c093012e1332710c1830331) (q (ReplayFast.packedGroup 6 0x40c62b2837c8c7f0f2420946398c7e149c31c502f89321452741ce211d060a42816c3c5080d40ae2828e450895406632886bc9fc306d4174450d89ca123c28646c58d8a1b9a7eac04f0ad206ba7d8c6770d753db61e284049eaf0b0c0f582e688ff11fc3334efb809a0df2364c6c901593b1e1e484148d931b243704ea98e1a1b8c05946c78d8e1b5a288c4e50a213a760898f4c9d2f00fc02184529d1f01742404e6986ea3d0271dc3e1080a1d6c3aa4e31892a40621b8c43b06e138a626e8fd48f8f138c76347bb89e63d5a37ec4f30df91b3615686cc8f6b140471447b3828a3f823d7c4d11df51eb61948e30833315540cc47a789c63b323cfc4f31ed91e560c58ea88f27150c7474789831a3aa23c2c18d1d2d1de62a68e9c8eef060c734473f892a38ea0aec4f902b9142e279850a853f061c14f436786b20d9a1b4c35906d10dae1ac836a832f060c0cb419d83060672203c4f5080d112e21c844a888f10e4223450989e61422355c4f70d55056627c815882bf13e40af46ad89ee1ab2354c4f70d511ac627b86b0881313d4204440589ea10120cdc183033506560c181948e631cfc39847718f0a1dc237cc7850df11b263d386c88dd31e9c37446d98f4e1b62393c7a70e4d14863da85208d8f1ed436347418f6a1d02384c7b50e111dd63da87948eaf1e7c3ab47138f3e1c4a3b9c7af0f591b2e3dd86ca8ea71f1c3a9472b8f8e1caa399c7330f251d2639987488ec71de43b146db8ef21b6a362c7b30d8914863c48520895f1ddc25747718eea12ba3a9c771095d1b2e3b984ae878f1d4c1e340098d960022364c6c9001106ce3218671028a3ec20c2c1850365056e27c815a8a0b13cc2825029841e14d41069027803a0a927a4c49109d63d22357c4f70d5d193e27f864e9eb313ec7ac4fe589423f92761c5011d853b6627f8ed89d0f00e47434e9f831a3a7a742c18b1d093afe0c68ebe9ca706347294e5b8ace396a732c18f1cc9398e1628e62a04b15f45b84e4b831a392a71ac18f1c6917e60c685f8835f06240d741ad831206b21bcc35d06f10dfe1ae837e8c1310fc3044e2b831a38aa088c441022106a60c481a8835706240d541a78312069a106c18d0419144e27d85128a2313ec288450f89f6143a286c4fb0a1906ee0c581ba88b310ec22c44538876114a22bc43b08ad0f4e1b083d286f70d741bd437d86ba0df220ac4fd0829145627d851487270d7c1c94215831a0852107c18d041d08460c68210882f13f420b441389fa104a20dc4fd08351b0e27f86c28d7713fc35d46bf89fe1afa152c18f054905ae280816a82cf14040b341698a0205a235ec4ff0d791b0627f86c09d9f19dc7675023865e3dc2109c18d04253a960c58ea49ccf063473343ff845e0ffa0b6c50102d940861c48480a03f0f241fd4ee786663e1a327c64f1dcd407627e83870901406e3058664a03304e409e81211ef93c862808f209e0b184c7825017822640523dcc77d0f761ee4744501581063922744c4e31e511bce04181348a0f138c27986f30a0d1d0e74487428de71df43dd86f32027138c79e500b8c26402a3acc7c10f0a1d62782c43909c63c12808c76d0f81403e2ae85a49e0b1a1408c8f04a01b1d341cf40c7818e0324012500b89c63f52804c4f30a0d401e30690058cde3b92801c173027140063dd87b90d093ffe3d586589ffb049c7cd4ef183123bc27fdc31906813fe608981389ebf120c7af467b8cf619e429f4ff788560fd23a7c7af0e9d3fd679e8fdb06753fce3c38ff19e7a1bee39f86fa9f2f13dc3388f969fdf19743d487c58f8e13dc3e286aa9fdb13ec76c4feb89163d7e0a184d709e619c47af85068e3b1e9c38e4fe98c96189c3314fe789ae19c4791c143065238be791846108be38ba777c4fb02fa3bba7f2c64b0ccd3f8e27d84e9093605f42884fe1891619c41948f229fbf19dc75d4fa98efa1eec37981528c6712543194ebb8a020ccc75d474b8eb61d2a228c67109ee3ea2224c43908910dc62288f4906e2178a7eec28f12c93f6e76d87369fb3161c4d84eed89ba3bb27ebc18905a53f5608c8eec9fa7191c3314fd1823205427e4c2d31f920b527b4c2b302a11b3e00487790d9d18ce3198f689cc306347304fcf8aae14fa22ac43b09da1152770c4f90c8211b477082e49f9b07945f34fcb8872044c2254fc9809606aa3b6c7850ed93f1e2d48d028eb71f1c3ad4e7d831a39f27e2c4e91f2713ec0b98f929f8712b425281508f070bcc3c14fbb8872121c08c861109ba112a7a4c43b1e913b0621d8ec0868b1e1c39e83449deb13cc7b68ef51c491e0e2798f6d0f061e1439d8fba9f8313bc34d4f69887613b47b44fbd8a0205bc0b3813d0272031c7de4fbf89de1a827dec11f1ef93eee14783449f730bcc1a1c28f06851c563cf87149dab13e476a4fb788763da27dace251f3e3ece78487369f630ca4717c4f71c5d3ebe7bf865a9e2713dc7894fad8cda3eae3078ee49f530c9c3554fa788fe0b927d2c12100493dae27984d50cda3daa7d1c11909ba18447764fa18df21e143e04f9f8cde3e7630786849c5f38bc0ad4f718ca23dc27cdc49502713dc627f8f709f3310e4306844a9f2f190c18e8f129da73b4c1a14f9589f63e4e24d85109f230c6419f4f8f89e63db43be87bb0de6135c7c6c1131e793e2e24a8f4c9f13) (ReplayFast.packedGroup 6 0x9145888b1304ce2c64589826504c22b54587917f8afa3a128bec033032945ee27e85010136017c069517989fa13fc280899b1222261419585ed17552dd65ba8b8f16d2075c59751778942199a5bad17716ea076c594517783a6078459b5175806a0d9c73880aaa2e700b4710517180c6017c20a516f8b7208d474f516d8a9e45a4735ce6b0b9945ae2b78549222e45a27a8c5b50afa3d428b4c0331c4145162be835d031a398433d800d013a027c8a284cc8a37145c28d85cca2cf1d2436e51658a2a03e41ab4f59893605f47ac4eff8bda1ab252dc49b1dfd29265248a450846296a8b1c2b50556348a6e7cdcf056a0aac69b4dcf9a820abc6e74a498842109452451618b6a177a8afcc6b19660ad4675515d892613b43128f40a0bf13bc82f515b8766156c021837ea2a312840938f4d22a2115a8acc5570abe197a8abc4890846141204cc10b0132009288cc48922314556196817502d5454e24a8079024a04da78dc4d71e364022881d103041d454632586650276453e021855b07660df28a6c5b90ac608ec2f1514b8472011c05f514981d203dc1fb5147847644aa8a2c4ed09de0e0289ccdc11aa208946204fd992ca3f644e34c17a28a44e46128221182d44e61119138a28b30f46a5821f1b25450e00f8013017d45062b181aaa27f218c41b8425107d44f60b88168a27705fc7f641a98ace06a289cc22b1a3536b66d68db7055a0aac1548dcd190e43bc6984e5d89da18bc72e8f409aaf050c7144d2f831206346904d1f9a3e355c10e8d2ea26f34c460d82291ab144d617b8cd6a2670aa465951319b1e0aa46904dd18b7e083a69cc29906a934ce0f981a6991332246998dab043234da699c21d0442348a68bc01d025132266c48d7b044e345a637cc891a6634e415c8c6e9a670adc15a8c8e9913374464482bb1a6537866e98de50cae3782897c4871f4544b606685f4a257158c0d45129808a04a2893c4e1014e0552892d0f91c41448e2459008a24308246cb44a38946141288fc4d30a0944760258458a237012c0278452a23313542824ec189223b0281fc0450092114a358c5ed070a0f1481f86b0818f4434063816a80f701ec03a8024a1cb011c87251178b161ccc3875115813617e2889c431077944461c780cb0829443e29a863aa21b051c0b4504189a24102885d0ab06cd04460a38110a213162c883c06b0db61e42882c2572207097c04a82149f5f121c7d7451389ce144a880c497086a1452289c4330a2543fe29a85e2a1fb183c80250fb89b61834780cf01089543e638586e08f7b1da43de8f28a1ef172434350f1a1e243e487b8d7ea1f308641128c24a1ef087c61750f19a4e43c468d50f58432089c6c950f3844236ea878c21b182d43be02590ed8ace06ba4d3c209134d0ed6252900887530ed41d48480a1d715dc2ba8480a1d3134422550e79c2237741588d508f8b1f1428250e58ac6094c0d750e3819a059a870c3650891437e8088ecca1bb00341084e0b8b92382a1f1c36507c542d604a90b4a1b70a4c12f50d98286138c0a94e3f891638fa846c4d72119432e26b90cb0f3d1c8e391879b0b99435e0a181529def19b41948e891dee1aaa3e2c7c50ef5435637c872e9c8b39147dd4f039db63c0a869c4dd1fe6025a868c643012e433e3bd8f1708a1433626e809721971df476d908ca193126476f50c78cda3c12862c3610999430e2688504a183184c79450bf8c963f4c19786670d7a1b0431590bd8ae63d3a85dc145064a0572717c145065219c471750b9808e06ba32dc6430cb542de3218450a16b1494108459d8b2e167429f50b38abe16d429f50b18b3e199a857c1ab001606ea856c1d51b6d42ae3a4870ea15317c42f7853ea14f3d2c7a0869b024a1c162b0837c82931aec35e85eb062e1c1420440cf8292033c0b3503d8282056a7bfc3930901385e1b28e1687c713641f1903d088d1d7e2238f7f0cb11c163af870502b941b63098119193505668368158a14b15941bc50a385fa1cc639887c2a1431ef4744509fa11a38fe71f9008a13b3cfc80446038c0618da84dc49521214266089813aa12f021c723509582de04f2849cf211c6140d676d8f0920694246040813aa11f12a41f2508d82820542845c3c50ea542262b2837e9edb0e147b6503b89a2120c212836520754106820844aa10f0dfc2b083fa99cf195c67350858c8e199a841c0810269420633b907f8c8e1aea83ec08120e141ee0899012a0f3020409e507788e604ea83ac59b0a7d41ce7718664a0e3128409d506f8ad20e023c0c75d0f0141b62358406a0d710847b65069810e3922833c5b50bc514462478510a0cb139c20c5063866605a27b9c04906f910162028f730d514186328833305c91b0e32883330d85417e33d84cc9f97182c7e5505d88da196a7d7cfbb0c223eba82dc5d107960fd2151c64d0546182282cc4ad0d551dd62d785430b1617343ba878c8e9b1d3422350578136398282ac67120a7190c3555051870e1052827c365208d41361e683f69ed7190c7b545218b1214843c6504b80860dea824c091017d411e268860d012e411672284468d231a4426650439e324022820c5910efa402281fcf73080940f63ab876aa0571344308902aa07711242c8877d0a09403626c8365201a112281cc643206f19b435550359f861a12819c2a10221))) (q (ReplayFast.packedGroup 6 0x3b62575c5091e4e0572574c57903ce15748574adf841a083c0068ade92f70cdc27f8501066a25ea572c04722812b7e29281aa95bb02541064adb8aba2b6602381aa959f2da41148b92955715740fb804103552a865508aab165d2b3616d82d295572aac0ee8b8e95971b6c3864aaf8a5a178a23ec2db05ad024604881bd08fa13fc2808ba1060a0cd45648b871596090c5988aaf05d12b2e23e8aa7057a0b92557c1db03b22e9c55c8aae959313fc2808aca958b047c8194a9d837a2b9456c81db03b22bcc55c8a9c956716bc2e64aa1954207940ec8b3695432acc0ed8aa0954f2dd45648ac516d207040ec8aa695932dd40de8b29165e071c0ef8b2315722a82562c1bd037e074c0ea8b4b15722aaa553c1bd16ea2d1c55c8aa6957b016c0dd4ab980b62ab62bc81ba954b13f427f899b0bda261248ac32712292a8e2448a0c812302445d04a9989aa38ba4bdc31917590a1687c80a885031b8c0544269818a0572048c4ff0a020c1418582850122067c164897b155a13fc2808471066a2c54131c0dd02750246048830509fe140414083050616024454c8b2904c609c41348b25167e2c645914a99a3062cc414a831912f50a16048830515322b641428231164a13fc280833504f62cc2142c28515330c1415e847d09fe14044bec33505c925ee27f84fb0a0225ec486897d12ea227c1bec4e30cde3c8a142c091060a2b6459484ff0a0209bc140c335166102461828a9905020df40488191060a028c12c828515462af254cc29509fa13fc2fb8501066a45e2142c06708e22d6c1428ac502750a061be82a7042e02448be87070e220c141188a99050117ee02a8068850313f427f8501066a2db41408b790b7e17ec58c856d030a2d1a54cc2a7042e02448be87090e2e0c1427f8501066a0a4418c8a99175617e458c809b16a209ac5754a9984e609b4575917b16a10df60488191060a028c54c85c715922a94566825915720df4044808b09fe140419a8ae90bf22bac1388af895732b3c8c18aaf04e217e455c4acf89fe140404d8a9d066a09bc557437d8122028c0c88a990b8e0c1401982a7042e45f438686e315922a9412c8acd09fe14041be8335015a0f541ee83df15b609bc5d28ba3075e2b3a56dc09b09fa13ec5788aef075e10da1bec2a722fa1c343718033015a0f541ee83df15b62ebc8a7804317822b741ca837d0a4a085256ed16b0bf22f0a56dc3df07aa2b3c1ca83b7075e2ecc8b585f9176d2b3e27e84fb086d2b36048830500660a9c10b917d0e1a1b8c54c8ac9154a2a9c56680ad07ba2dcc07b8b12959b02240458ae915bd2a961188aa501ea2c42564c5c70322028c27f8501040e096419a8ac915970c641928327127d2b2655780df15d609dc13f8b5117562b1e0f68abf80b62ad62be81ba95332a6455f8b77156a03d458b4abf81222a6455f808d054e085c8be870d0dc600cc23d847d08e2092c55380ad07aa2c4c03c808301ee2dcc1ed870516dd2b1615f82f716cd2afe55f823f04962d6a55fcb7704622d7a54cc09103220c14051828915462af412c8a9917a213fc280833516322ea41348b52953313fc280827115312af627f8501047e2af45b08271066a2d7255ec4fd09fe140419a8e5116ba09a45a24aa381222a8c13180a303220a24103825904ce13f427f8bab04c239445a84aa3860a460a54cc33517510a168c18b6c81230244182847b08fa13fc280847115462a645518091050a2b241188ac704f62af413a827d158a2b3c14a917e95470a14048830509fa1404124823d16b6460c5b6827b04ea2b7c8c58b46850b02441828285154613f427f8501066a2afc131826f04d2463255fc4fd0a022d74132826115d6462c5a84aa388f611f427f850108e22b1c1318a99866a2b2a142c23d050a461c567428589fe140458c8335158a09a45664091842e0a1488b8a99054e460401681950e0e1c4455f809109fa13fc55185bf163217ec2b68b59030b015c0c24ad5873a162a556c321063e2452551d11717b90246144825704aa13f42808aad0122034c02f80d7161e09845884a99a22e0a141448abf09fa140454c825704aa2ab404880d501a62a9402f826115452ab627e84ff155a394456a8add04c22b6a56ac26515a92ab65b0826515f12a6688b8285155a09045678a9909fa13fc2808e51158a09ac55e809b23112ab688b828505122afc12f809515592ba627e850123112ab627e8501173a2ab458c8b4f04d62ba48c4c05901a5445e1429189222e09b41398ae901ae45ec5875117850a463c8c441978a9215bc88b8196a32315bc2c5518f89fa1404133826d04e646365a28add2317017c04880d2a3130a141448abf04aa461e1368273158a45ec55e428596f60a145d6829723052bf65b2827f15f9460e27f850106690a1655f9183050a08d4119832709fe0c9428089150632436c49f4285a3062b2404a85f916f20a061408b4722f60a1456f518396f6460c13e8b64a307460c8c2c4fd09fe17da8c1cacf16c209ec06c8af8a3032afc5a14b6b8baa14fa58cc4fd09fe16fc58c4abf957e08e45684abf95a2091455f824f16d52afe55f91812306067c8c380bd2309461e27e8984a30b03c406b8af1084226028c1c19f09f6263a8a8c62d22a1430e24190c2a30309945b24b198afa17ea56ac26b16892afe0cf8abf0472) (q (ReplayFast.packedGroup 6 0x47d61e4842b07f546963bd877d1e12480281fc49b207e183426d8f290f821db47fc91a48f7b1ef48d2503fa07e47bc7fe88f4a3e7044c9038edb0e6e1bc43958e5f028247d281fc141093640fc243860d1ff23bb281fc49b23de3ff409c8113240e3b6c39b849b20f2262c7c1c2f31f051bb6376872086e7136c7c241038512040a028c3731d2e40fc88d8050a11f0a3c4524f3b8c1a050418d866f1d121edc3e18e5f0e561cf48f947579e76056a37bc6f70df61d5c3e1908e9edb107c7b6521389164812903c141240d484626d91a493f318e44fc8d08a2270db40419112a41f136c7944a45948a161c4c0520d84e60572905c113219548268f8815c8c07131c25b8f4906da180c2af83f4a40f138c0a8520589aa402287dc60f05de0cfc39c877320ba43ec2538ed4a0bb118482e51f78ef61e1c72f872b0e7a47da901c77b0efa3b6c78481532403137c3a991ff87ae1a1a753c4531d4e3d2a8fec737063e0d028fdc31f02b947e618f8ef4a3ef05148fac31b0cde47ce0ae834123e3099417f51ef866e47b61878cf6a3d70c7c0ad4e29890e18440a08e28a05b0c6c71249cd884240b24b6c2f305de25b24b8c9cd05e225c28f4c365090e136422350218ca640828f3c64d09013de674b813a8f4b13fc32887a5074e3922216c387085a3de28f2c48d09b20d942238657073d477e17781450636477c2308ed4a3bf0c6c0a282ef1c4a3b548ef87388ebf121c3af4fef8c86051419486711fde414c3e487cb0e5a1dcc32c82ad05f9478e1778f969da73b4c0ae4fb386363ca47d9833ea3c3170c1e951df8ee641728eec20705fd471e2368f069d43148c2fa448f891e3a828a5d1c72296281274ac35f1d2927e630789f8a3b7044c34550f38dbe1b5a3d5d0f30f55476632886baa3af155c2d051d5833e0a548d54071878a01c287bc4df21ed474e14689c0a3a30a3c4c747318c1a1a1203ac07500490e3e1959038819719bc26f873080eb06d403a80cb071e01928e7c31b065228da8e6c31b144d472e29e8636820b041420780fca393085412c50a3a1463ca28e3d14b0c2229f28e2c5290a6216824fcc60d13f1106e298835f0a6e0d8420d51c3957a04f28e0c2e905c6193415251bf85260d5a1d7c3af075a0814837c04f20dd46f61bd83791cf6010c2ad8204a377161c7f7c6430ce20ca47f751b9809606b28dbc04b232d46d60cf82d8a367043415251b1813e085287fc52721fd46be73384cca35b2a945ee51ab80ea06d40fd51a98312063412a43cf879e13328d3c20503f615e471351a5890e3e628d1c5630359468623a82e4a30f11d41739075230d467e39582fca33b091c2f24c8d8552323216ec2dd0901466e32886c09497121c2468a4aa333108488f51978ac606ba8cac60b05a5464e2e3825aa31f1724341518d8ace06b28c5c6770d41462627e83870f49461e0da8024a303122c2698611208945b68b687b68e6343dc10487308f8b0c9c3e250f78cde43da398c73105fd41561949054a2f710845115045884a0d948228504a2f3159c31b516d9e2e40e28a5c60d0c1e27ca8a0c671084a1f12887c525221d44ee10482fe86e312441b851179d2e04da87dc33f1daa1cdc25690f39e123e72847c687094a423a4e8d0f30c1e18344e850f393b2184451650ef833e07ea866c2110a4a06ba70dc35f087a12026e4c8dd0b0e22926e2c4ff087613b433b80929b3f02d405c80249b073ad42ab8aae9a3f347c6c182270432367a6c1cdc90442360a6cecdc51c3608746ce50af88ea04e283ac18f03160b9a828c479087e0a941734b7996f204f2827c473026d0e2e1c580649ef30efc1dd855b07011d362438f7880e310e426c86ca80df123426f83650c1a1d341cf400180de000403850478f523c5c5e1502b863a40aa819c42d20a140ae32184d90c1a3be2806c42f0a1e11cc20a84c902cd3fa626c90e0832f075c0cb4fa9845645b2793c489209d3c8e245902a9e0312148064af98b722be2779c21921e50f1e241904686b70d6c1e34ed982823bca5c7c4ff171d0bee2b282fa9ca302548a54d33808234ca71dc09b0419376624c8fd28333060c0cc4795846a1e526a6c2350f111de601a87788d17123c3454c23893644ea5e8c2cf21dd2f0e338831d20a52f062438ba4976f04648664b5385fa1cbc39687030f922d4a5d9cf3b02b92ebe0bf85108f4b10ec3d24bab9cbe13e43378f07028a11943a94ba9878a38ea5d2d00b095a3c125d1c16f027a3c847be4b8f887a0d7c250864709012de623a82e696ef02042d24b738c263c025b7c48321f5125e24784e51e810ee61ae835f0a6214a424b843507720eec04285a296db0a5c182835696c3191c8bb4b5f86ba14ec294849508a63d04093863696472c8c41b4b5d98de32541548c74883717cc20d4b5b83e606aa5a9c14516a30ca45a7c6ab169711b40ad4b4786120a5c1ab4b4585522cfe59b8d8d044e35f259bc219044236d2597c4ff087a0d7c592c65109012c8e1ae835f0106127c1dd4b17985a30e410e8c22962b13447d490c2962712847f44b1183ea2b6a587c4a1087a0d7c325848095f308d42f14af3865e3b42578c6271ea91e166ec8ded055235322efc0950f0916de8b085df0b6e1aea345c4e508a50bee227837e85f30bec25682f88b2b165483a46838d0612943454aef8936) (ReplayFast.packedGroup 6 0x12348505195871a1202850c975146e0bc48dd509f850e040c7898aef14614276143810309da25c4843ce4f142140c631989d49e273c4c28190309c8b391404b4f278b0e0bc432e4f138a0625c424a90790b3b040c2ce49718206428478981031e4e0204041897119d5416e26b909e9e4f3c9c818cf13020627544698bb714513d5e1788cea9e4f125409e4f139d8e040c7898a17050e18cc5138365072a1674633837b19f93c4e76381031e2602042ce4f139d8e0a1c31981031e4e3c4c09a447588ea04f2793c4d7091a40243be8edb23ee04d2789c113119640ec4674ec79f02040c5084ce38bba02f418591f2944303145104a15861646d22cec395210d10261c280c50811165e2778431010a3d241b6861f077a165c82d859c91d31cb417f448f8846288a1c0c5610701040e474848f02063b1c0a09079210611d424d84950226432c6718a148ebf3c4c3af833e99c70c8c0ab833505ca0a743388b52941b2de40fd897f821a012c09448e9850e2bbc2478ec7020641e484184950226432c506448f91d20a1c57781032106044c31980811d8e0504247848d21960c7c793897f19c53c9e0a083410e6e3b6c0a884dd14ed25fe3288aef022618cc144897f05b629dc8e98eed0616067c8ca4ec782063b1c47d849b20f13b1e0818ceb2106044c177848f050e230c319907911ea11cc04b903b0ef6239472f831f028a057406080c51d8e23b217dc04d05f51ec637e83408ed71ea43b587b09a0715a41bf497f84063d5c0fd48e982ae23a2081c48f1e4e0a1c081897f1a0640c4177839512d6266c4c78633178606cc2748f590936143c4c587c90f9611ac522841d0b221d3c8f25031872a19547e34d0395de263a4bfc98f15de3e5c4cd4103891e3c9c681897f0f3e1df476d84d7213a40c426b879f0efa3b6c3c3873d0ef6397c0a0831b02ba0304081842b018a261284ecf8d1f3540c63cf877f0e9e1df42c8877b1cbe050418f815b08d6262c800898092ff340c4bf848e9e97114c8188f4a8207054c1a080a30205400621291e49a07123c1ca86550b5237246814f99a13a1cea7a1c4ef017a17748fa4f2785e633aa53cce5f23d525fe24687bc8d470a8c2e886a2891f123c24d9079091e0a1c2748e4f12fe0bcc2748e4f12fe13a424d850f093604f407c828f1b6d28565008e2914f1283653b88a99c5227ea028c49f024a01423b5cf171e7e22a2175c18f03160baa3afc7371db63f0a247cf81091d180e37e833e891f33ac52782f311ba432c089908312fd11a6305848e871706d41c543cd9cbe3c1a143c459147611a47ac8459079a0a1c30686031f02283c24384db1d121f043b68f990226420c84343cd88d2180c0a08287090e183426d8459012e0f1c3be83631db616447848f431f32044c84186830b8e0fe421883cc8c071164469447b8cde136c800428788d211647ac8287144e233c24592050efa3b6c7c08a0d210e41ec84142878caa11a4143849508b241e41e6d08714210a1e2188ec1024a049c7a49113050e15648e54287892a13ac21d8ec106da020c3018121077611ec74a8093079a0a1a3a8c77d1db64232234c4591432285424d84df08b241e43af848d1e4e18341b28977088e161c3b5813d0ea2019c2344f279e4e1164514475f88b23e045084469891a1d7c23483a287430e1420f83a09e4f144450ad1ed08b228545138a1708b23c9c850cf81141d3c9e243860d234a138c1b284470ed2428258dc113026928568f684591636401c50a4b1b88b23e0458d8f26a3db3ff48f651f7822642328f9c19f052a097a8e6c4e30b9223c47d08686a34b11644684ec788563b1a89ad13519bd2c6e245920516361df476d814109f219bc8d290d89e4f233c79388c8a1c30a544d650878caa16a4681903f8b0e25da81cca4f0b0e263a7d9ca4d084629c279dc7cb0ee6196276ad0390ece484238ac5c7162e088c1148d7c850f10c41b683f683631bfc380872d0e2a0be4143829d03620b9a674c3411fb6054a4c6c02d033522a61da905290af421c1fb445999d60bcc18d814510ae11648f7849b1ffa04e409e811319d202044c688a919db13740a88fdb068133a624d813d010223fa671ced1057e33b2633c07d024604d247fc28f133123e621985e891e31384053815290af1164543833702ae215c474c31b066a33e242bc48b08b2215c26b879f0efa3b6c3de8f3d05e6044c841899891c31b3c17f82f90e422166339829e90af47bc32890751ffa122c22c8ceb05e6051418d88570226048c08f87e711f222a42688097212e1dec3be88e11cbe1644870815d11d2030406288f100ea020421580b701fd215e22c8ceb05e6420c45447bd86363c6a22cc4590d4e0c8c67c833702ae0cd2362c14516a511668fb903f23de3ff422c8a7919d6121c30682f3132a23fc0a08eed0226420a22cd1ef23ee40fc3de91f308b20bcc79d8fb288b3138c0a08ffd054e0cdc6338ce108b20c5c76a833f025604b439a87370e72397c76d877302ba054c82e808b0062183408e885910ae1b1222ccffd1da2338c160845923991ef68f78ffd23ee40fc674811311e6136c30687bc99d347dc81f8ce905e6420c4514fb39ffa420c4c44ce9a3de3ff48fb903f11e6136c3068fb28ddb041c37644598c1a33a21bac37508b1480678491ff0d9547de24591f72409)))) (q (q (ReplayFast.packedGroup 6 0x1cb493743458f3e0bcc1a252ad8ab243ac2d2513582de3c8489a8f7ca5570a3c39252a98412332234ece230d394a9e23092048cbf156c32f436f899212e4218836f01760fda952c49d077d24561928914859f159c16752a3831e062c17152158a8e4852950ce0f1b2e4a7e13c8d768e4b0ab4392529d89b618347bb51ed8c9612847f286630ab247b294dd0f104aa26b294cc319213d4a5e21f82a496e7044c5b94b2589fe2c9268ac2231a2927464e88a3f1456184c4eb405d875601741c9498d8aa626328a5d14b1522280c3098a7a8e9b190c3a65295893605f483c50f58b82374435d45758aea43ac1d2837f092616a2755c5a50b46192c7554ef3a52a43d47798d7ea52b349c6a5821d1a354a4e0669154a5231834744901124214a3e6f78d51038235da79dc6431e764152946ce110cae3822778c1f51de14a2e19786511da238d435e5289a2ee15647aa52878282402c7e883cd88c20f343784fd189ba3f42942c1730a291c9617a872524b94a0e0158545073611141b492819d8e163293fc2431a6549f62a7822b22d149ee32582e4a4f33b5c719803f025149de29185790c7a199293ac0a70b9230f2344c7590d114906920816a96a719c40a2832916a549ce250864b09f643240bf8a5b077614548bb8e33058e12cc1d4855921d60b9c0f885a4a4e312dc1dd526f828644ea936c66f227549ae3378e2c9be337c41a38db69ed7122c7b54f999f320d02934ce8902260a7430582d6a3e347c48a2526780c606ea932c4992109428e1878deea0b319bc85150438916410c5e143b58e6a0ed437e8f1708be4162202c5ed0809447e237813a9d2f3a5c7a5508b8842447c845877a8d83191c36045c58af23a121e8c3d10b8a132c050526398d233d415c8ce08c33154430c526187b20e641b346eb875a0de228ac49b0a2918662228e910dd618626edc4451d221bac30a44278806109a6a7c217041934d61d485a899170ecc2d34c73991631cc6a782b31a69322e6ed8c8b0562326a6edc2bb055e376a92fc107023949762fe829e8337154c15d803703354916017924500d5496e2a4819aa4b333dc67c834719b5495e35f9255899605b2929c1772201169e2ad85a6a4a305f47ca524f809a0fda926c11314b544d6070904d828e059a74ac52f05490eee0bf8f94816f05bc064816680a3020c24f84eb06da3b0421880510776048474a80b720993a6e89a8cf88d4b088474d4617820e11142fe811d0d4a185a648cc91056a0abc6e94c91992e0aa4648524b9aa232741578ddca4932fbc1cd8e048217042c0a552478312062c0fd524595960662921c08302f6391a143c48b050d2bae0a08aea968f05ec5a346f382f61bca08dc11d02361374223451d8e221c6c0c2851d053d459e2a3839b0002459c1b35241894248fe09e813900b200fc04c523d8aba06b234cc441087604a2348c6990d2148ee4b5858713bd48e61aa8299037548de29d8013054a04a485782e4a37305c4196816b1e4a051c8e0805f098a140424a857f20f206ea88bc495024a445a167c2cf237148d602a9233805201aa918c5430ae22b52917c09b04293ede24a8fb6a45b122c28544698de21edc8098e89022611a23dcc7b9012d48ae00a81baa4530af411b9219054a00748665227846e0832912c1d722d1488e04580ac9a7f349469f81cb1a1931c663882b31a853dfe2bf8f7e8b831704107508b89ea134c845522189da19dc34d4ca5994a37ec15a8d5ca43f0c6478d521d8ca208542e086ba9ebb1ab47ae82fea01b03348068177243712e40b35219801e003411b82110a6a0a9290bc0290a860f7c90ac39b06cd3ef67de81471745481e2428f049df3117c77c51fb8b723a7a8f9c17b20f146c626b9008a28b05148fd4b4b86462d2a2ccc64b20e9164e2cc85931e9d2d2e78b8e5f16951d460af815d08c21d42734c629092639a2806c177201943a624190e89497122c5254fe9890a3fa22e1c5c32361429e27690a696332c648a24dad854e36b28b2c18122c91ac620f86b09e5713547959204a3d7124c8f551ed8c0a18f28f5c6251dbd11fe239847e96a3051478b8e5f0ce22d428f2c57d1d79472e8ad804306fe15943324b4b82ba057c25684668f77397c78b86ad0d5e12b45a543b586461cd439d87bb1e2e3cfc1da8466a347096c8d18254a377157402581ae86eb43b41ba81aea36b0d841ae83fc8f031e04203448f891e28427a6c4931e991dae245876aa34b13547cf50c58bae42a2351c6a30c4214fc31886a2a14310f4862509f851a0d0284ecd211ab2088c60d50878a5214ec31d503189aa3b327b7c42b1e270f2420b4f0189aa481471ece3d0d0d12a61778f6e82b31d6c72f84ad095205621bbc37708a53b1e3a0878c92e318448f444a38e02397c3ae877b0946101a3a8c4a70a091676328832f0d810a1e26b87510a09040e08180810b3a3b1a081c2871eb2040c5188971026a044c763848d20b523a647487c892e3040c4694287820628644b8903102060a1c78984e90936143c83c841d085e28a44bb8a230272161c1c281131e013c4e7898103146125c6081828712e213a48435031820628641438495213a41e40818f132062427c85085e9085e46943d4875b147a288c2f68f6ca34b0a1c0819031092a41e484e848d234a190c7938976a34b427c0818a3ca143) (q (ReplayFast.packedGroup 6 0x52c85041a9835244740d343698ab63dca036c657073a07942c7402b805601b2013c209198e0f04666854d06ea0e5452f8ca9042e009c66483f1034e01047234027999206f41e08ccd0a9a0dd41ca8a5f1952171c10b83f106d2009c778927f03ce33546688be3196a195c2b88a650b1a4a0c600878d18ca011c30b436994be32a41e08ccd0a9a0dd41ca83f1037a171c10b86c90b62011c3c18cd52172157466886570b1e1e343a0851d18ca0da40438be28a3b00e474843f187e20b2401c8c6487830dd41ca8a5f1952085c2b4804f1cda06bc0de82a7198e14745f18aab03d2334465a85430ae2162c664878b0f060af4388871b19aa33142fe83c08a3b331c52f8ca9009e085c28e8cd50f06332228eca5f1952085c73681bd06ea0e5428e8cb503d6334432b858f0f221b6c000451d94be32a402782170ad206bc1538e6d037a0dd41ca80570c2a3194015806d0daa147466282bd19911476083851c8c2b297c65482170ad21bba1baca5f19521de45f183750c2a06f40f38cb50cd21b3466646ef8f463322366c04f042e15a40d786cd06fe39ec373c4eb1f6d1b36153804f0ad20dfc22182fb058a3194662802b020e497c28e86e68cd30dd452f8ca90c2a07d466881e7196a15c43bc8543037a171c6648be3073600bc1b18cc7042e0fc40138cd5026a195c02588490b1a30043c686178e820da21f8c2c90596319466a83f11d21185652f8ca9042e185402581a70592332230ac77902690fc61658cd5088a0af466286cd198d0dd63bc8a5f1952171c10b86c90b62011c6648375034e0b2409a4375842e297c65485c70d9216c40238cc90f0633542a5877917c606f41ba87a3059215742b48cd1199a0e6c1b487470f2226dc2c74369805e0e6c1b4921508860f54094801d1d6d0dd60de821714be32a42e386c90b62011c664878319aa152c3bc8be318ca00ac30b8ccd1cf6340c1f8844306ea0a9c15e8cc5198e041c2fe811d0dce1bbc28e8669196a18540f588468c2f00ac0de821714be32a42e386c90b62011c664878319aa111430b87490dba331c3668001198a0e6c15e8cd10aba42e230bc02b042e297c65485c70d9216c40238cc90f0633542a58e911d0e0e6c2e48cd10aba06bc15382bd0c2e33123bcca5f1952171c10b8aab19a2150c3bc86c9198616c46648be503d232d413580d5188d2f9610b80410f06335436485b11556334473681a7199a0a9c15e82c9198a319466385fd0072195c6ed839701da333a3bcca5f1952085c2e38d3316b6159c2b48cd5199a03ac4a48c01057a0b243bc4be183de3d9a52fc22119ad009e10b81a90ace43b485c81bd004e013c0208be10d922f9477881e71812297c6808cbf0ae2015c03686d519df1c440c24c09844633346688cb50736485c603c05717ff1d2436e806c97c306f410b85b11816301c5f08ef103ce15346048bff0736339e2b88057221125264a48c0499b3111467e477998ca33146638445006a1b343bc4be597ca088c5f14b5b80822d6a601c0430e092fd6664821f1959212610b8bd10f460b242a08563042e3bc4014804b1092069c0de81e714ca088c6808a5f197e15c402b91070b1929be36d806a94cb334c6688ccd196a485c1cd85712501297e680839b19f5260e24a8f409093085c0258849130625242b181ab03ea3384677865719e9260e3d1855d0ac6260a424c2170446212466a87a30aba33444dbc657198d260e6828ce71a012526678884984463322423c65719a1211666d821b19ad210e15e8e348f070b2c87646c98d9208a41118cc28d93334c10d8cd88b63300c605821d180102de0408e32814b23ac05b89490282210c42385b114be1374714878314ca1e7c3bd877d0f0e397c3958edb0e7a432c0a98115022e1b244db80a502820c6c7838341025a086c47046c9816e25244218847042e4514783808b025a1b222d8c5b10f070cdc05b89490d0705f408145b1816e25242d88a6f0c6627ac8fc8a64816f23ac3418a650f3e1df476d84d7109221145fa89eb016e1e0c4c14bf582de1a0c532879f0efa16442d88a6f1092211477a8fbb062e297c06384ed222d02de0b78f2118ce420c089811f02a2009409f80b68d0716c47e28a6e8b6323ac2d889eb05de183c34145b18b622fd45328ffd200e297a5fac5b109363ff409c8a5f02264a4253cc14109ae1ec2523c6e301591a0e74487c30e7a3e422d8c17d0b6205bc4a445b18b6229e453245b18d0211842d886830f7a2992341c68102fa11622d8c45902fa0bcc4c182ef13d611b42308a6f0282138c532879f219602043be877f0226392439f8edb0b223c243b98a4714be054c3068447022e3b94341865906c6459c2d88fa917ea49241658be694f305043cf8a790ef54b1e19187ba88cf1f2437f867108ce3c1a858c49d0c9642c2855d0ab03314476027911ca58b418c26586c28da7192c2508fe50da6198a961c65105d13ce61918b511e714b0614c808101f91d5e0a08757068211b439a87371e2e3b6c7e186aa854719e415150cfa19e448a820c60d20811d663ac86869e9b18b47a652a58b3e4a9295fc1430ea54af627684cca57705f42884fa19f421e9a7f9c09702323fca95cce5f20794ade2508fbca56b05f428a43e3891a18341f152b380fa04ea958c62d1f6d4abe0208134a4df19c422883270f92) (ReplayFast.packedGroup 6 0x430203bc07707150dae01d836a9a5719242bc91768b1b163431e47b1828a13543d84d11a2a6031a686c307140d342e2aa910b033130562a78e2097772c8c87c927c964700cc1ee80ac821f0b040878e64962b14e42dd437789d60dda310cd410452305228ec51d0c4234fc0e381cf1a55147658a851d03a6076c6b44b159a1a342c0f08d108c4306fc0e2862095d72fb40e18d4490eb153c8b9487389ae2baa42ac4a102e204f241fce31025120863788fd08d5f12548f9468b8bda0c8435746358302440229dc14102b9004e410801310e10ee621c84832115004e3f0853b09ae004c1dc848b0c6a1a2c3e78f3f0a0a455c20e8b228d17408c34588748c6b004c29d882110e6215441f863510e52156245835d23322eec3be463590aa401c42e453b90c60ee4410853b0a52308c2388b150c6934a6089860b100918d631a817f1a112eee7848edb09ae050c33790d921161a1c1ef8bba992b05ec1aa4c8f82f60cb41aa4c75866244f258ac85d0c1a21ca525c4db090e19bc23dc60d10990ee640d847b07721f8426b81430f3e1df476d901702a10ee6410847b0772218a4bdc16f1f0120de24f8b24900b138c80986b18df61f0c794447b90421ac423d880509da21c4431835d092a1f847c78452900b1ac4402913f086e206c5258821238a0d7441b886310ba20fc2688365208a385432b8df2900b217441b87e108f620ac3588863028613bc40d801308461e7c58a878701461cf48da85dd2532201240dc82110e111ee35888210026206c41b887110c621cc42e84232186183423d877c90372084009835d106e21c44318873084619bc26a91190efa3c247948f9d0c1618dc40d46b192f620844158013106e21d44388643063a19c47ac86b1107d31c66ac8c43043e3682637c31d253909a618d8268988f05bc8414b739b2e370410e8e0c91f31cac18c913a90ab13ac5af4853887a0d7c24a8b24880b0e1420f83c508091f16338848b0f891aa606290ba82ef05dc47c468b8ce2190c2f686a8892f1a2c5e88496909f0ccc92b484d8d0a3c247ff484b8666495475d483b89064112251c3850846128a0bac17518de0ab41588c70906b16943324821907620ac0bd8531102212843258ed723861b3476f4811894247ca3f6c16f016d1f660b781388ebf0ccc7674013906a21340be8b7310aa004c4108c470fda0c8c41a884d093613ec587884f0fb21d7c4088ffd0272212c0898ed51fda214a3afc01310422dcc42a8c470fda0c8c41a884d06ba38a43af91db1095311e3ec8835109a13ec24d8e1b0c96213c623884b16e62154009882102e62f0c3e48edb09ba3e3409c4c4796e6215441a884d09f6126c70d864b109e004c410817317861f4439e831d1ffa38944084b73906a21344bdc49b165d20d641a884f0026208441dc97b161d20d600988210fb210f41af879f09161dec3be877f1cbe3c5c2c8874f1786215427f8b25092a127c4258835200e214c33b8fdf0fda052c78387bd09de11ac800883a96df12542294b5d89164102238c4e516bd006e32190ce802711c4426801310222d7442986332046212c42a801b21a2213a5aec471109a004c408801b109e0d7480390051096182c31bc495188d11c600988110036213c0bf8c2314b61f647fe885302264a4442540138026212c2388baf109911c629d801b0a520a9c238863709da213c1ae849508a63e3c3ec4a998286135c76e447186ba11c4276898288e3006c427835d092e213487e88528027006c4278487004614ec15382a50026214c26d866f16e61f6400d884f02322dbc52d884c82eb31bc5ae82ab055e350a009c01b054e110c843884f0c22004c01185290fb204a408c8c8f192a326c1548309035e31d200dcb0f08e23b7c3058d291096192c0ba884d0906006c4088d570fb105d627d84991c35006e00d87ed02ea214c54c884d1a6713ec5874a9995322e3c42a417580361fb43ec8d2910961374313902321922154717884c803705d4298801b0c960cb491c82e89a1f192c6874d29975e21341ae915d10a6124c21e835f0c96343c3f68a99164a2152687c5011c35341626184bd0901340e25884b321d534062768f4099f708c414d42c980960b240d3498d856e263266ac237057a4332668c0dd06ad1d561178b5a8e97012c0d5440789ea0f143a9875487430e141b283c507421d2c2034ccf8ce2414c78c9122999b481422f9036998f3f5c7e44c939b9e324a310c1c11b650a8e31082a2998b19c43624cbf96a21bc479e475f8c860bbc3af4cbd9fc6272265ac3071e3d32a61928cf898cb0bbc6f74c47824e115a604c1271e99300680484611e0d2f961b2837519f926c688089b08eab1d541f24849893621247e94be38666466a1bac375209604d2273c4e70775299621792b494bf16d47509066936f446c876479d8f3a3dfa424c17f205e2d841dd84b720fe193c3239289175e308c880842f0b4a17d414c90830a6a0d5c166863c908f05048468ec902b51de617386ef83e22ae2366c2c705cd1b2665e81db194d19a63348db11ada06fc69e46698cd234a40e38d0e8cd307040e98d668c2f14bc3298615854a0b922d8c17506a9164e01792148b1f0cbc174458d8926199a24ec647093a164c333451d9ade075c6b143f188620fea1e0c6470d8242f435e4375809a0dea0a5c01f0046))) (q (q (ReplayFast.packedGroup 6 0xc64670833b01c61cd423b8c5a875f050433b88ff063619dc23c82ed075e2ecc26184a1164a19dc26380c1018a261c819838d0da511e618d866b1bce3b4c19d86b70e6a37b423bc72b04fe0bfa222c27704fe35d21d7c2ed12da267216bc72b0e690b2e33b81fd120e19dc3f287e704c719f433f84c309fe12847f2849d0b2a43ac369423f8cee0c641998337061e38020fec2ef0cee0cdc85141e1850609e462e922f1b21026e10a809b18c1065e220929683230bb46d7414d88f20b9202dcb9f04c62d8c02d823f0f11016e165814d054e016c0c88f2703c207f40ca870f0f362f5416b854f05120a9c21d8bcd17b6065c2d7819d072a3ea45de83d523790b2e153805b03223c9c0f081fd032a1c3c399879b029a098c5b18965047e0c1416582d788762f6c5ea854f0b5e06742e68bbd07aa0f742ad86eb17890b2e26184790d7610ec5e68bdb17aa15242b787930b5e17342c48977131640ac4cd41fd83222d020f0c2250322098c5b18a1d042e053459e91fb088906465cf8191059610fc1318b63245207840a682a703fa2f245838bcf16fe2f4c5c881070a8a3c643c5871b24b907f61318b63046e1e220c8c0a3098210ec25985c7032241bc1f88e78832308a42e3846f03c20b2c23c8665087e098c5b19229046e016c0a680a3098212cc1fe81fd03220f7c5da8bb116fa2ee45c485af0ade150c0c385fd0cae201c290419192ca11bc23c8665032210ec4d989b5172a0b5c5ec8bcb177215bc3ba839b157607a41368b2085af195c16b41fd814612cc26083fd08de11e43328b050bfe2c2c5808657136907861318b6308de2e7c11b8aab0275016e02d81bf038e2cb402d81cb0392071c1318b6315522e1411b8aab1719016e02d8b56833b16bc1ef85cc80b706f40a6826316c60a9c21d819d0062016c0f085c50af207f450e847703a607541d7915b17221ddc28f870d15ee2ed4371808b07be02b228fc43b22b60a9c2a787770b5e1c3c3cd85cd07be2e221d7c3af156d11de0de85c5167a11161398ad683fb063421f843d03f9078602d81e103a6075c5c641e1966a0784596405b80b63b2488f43af84e62a6a02dc57900b6077c0f18b8c85af11145d8405b8af2016c55881e11551016e0de826316c6148c02081ab087a11040c6805b004a026c11b8ae7037a098c5b18523008206ac11b814d04e62e6a0cec14d04c62d8c0c682a7087a1104584819d075e15e458281e3153e010402d802501360b5a1d7c2a704c62d8c0ce814d161206f47648a9f03c62c142e282d784e62b4a0cec1bd031a10fc21e843b1e4e2bfc11281d703aa2c1454f85c50af2456c5698b03011615540ce870d0dc602b42ff81fd8b723f3a0a6cb0d04c62d8c88a82d71e9a085c0fe8f27029a098c5b18289054e10ec5c2823f165a2b8c5a48b91011615f43bb85f90e1a005437181bb015a0f545c583df075e2e2216bc26b15f507f61318b63029a0b5c5c2414d829a098c5b181fd05af08dc6e841fd829a098c5b185bf031a10fc21e81fd0afa14fc0d28dd083fb098c0fe8b62829b0a241318b63031a053416c8f4d0146097c76e857d03fb445457d826b169905361318b631e9a147c88a8289098211dc0a681fd21de15cc5b8841501ee2c720a6c26316c6053416b85bf0afa0b6c26184790d7a17ca28fc51f0abf15f40dd80150bf1147e88a8afb04d62d5a0a6c2c1029a11e4173414d84c62d8c0c685bf05823d3488a823f042e3c9c153843f087a15f429f85f90a82159400a8089037606f45958b550e0e1c6c0a68ae115a62bd4576810707be0a7c28f8fa8829b2d5438686e308f20b945b185bf031a10f421f853f0aca182c05685ff029a157c5be45ff960e0f7c581414d96aa1c343718e8d015a1384387879b0e0e1c6c18b8b630b7e063421e843f0a7e15040a68107053e147c2ff82ff0e561edc79485cb17a92cae7938aff16722cac599810707be02b437086e50e3a1e6c14f851f0b993d361318dd116c53d160fe851d12c93c9e019803115fd3c7e2a185cc97172e441ee8b8a8abf0f541ef8b7f0abe1a548b04b95972a11145c44f198ade078432b858884c72c74132826315f53b7621f843d2165098e23782629d9307a455e4b558066074c0ca4b21969a2d541658b208703010c1c04ea18a9207142b8858a935326a430689a29d3316d42fa4dbb88de03ac077813c9b1b01540354d1d83da2ae2617c0450d311d861ec876097ef085c10e8c250f462fda58bcdbb185e088c6bf47158e2a2c5c10d8d8c984f1c546da4c1998320894114821b1a3930666078c190432309a607c21d044e303a50ec22504522ce2052c0a514393a4629185250be53a1e2428f7494db127c0438f0c814b02945364e69a3b20cd23b0cdf3073239bc3b084269c93193474c465f872e342a1bcc379214a197a30cc60d23d10ed619183b4807300e430c4e35805e459a685c03b1a1517ee01485fa9c3705ec9604e158ca243d26f9c54d24c1376e32392888d4b153c3524db1844a489241dc4d3107535be220905086d715541b5498d83b2263266acd6919a935b62da8f449ad30af490c44598d02116220dc41b00252c461228b1095cb094c572409f813e47826b3c4eb1cd1358e742852d1d3d1a8e27786a29a8712548534d3f891a3c9a1d7c3af23791e9609387a49a7b12648b2438b89b6) (ReplayFast.packedGroup 6 0x391c2d44a9b8ca20ba4540d2c522fe05aa512c1270269279e2bf8abc936b27d44da8f5b058e279a4dac9b513eb338466e82a9055a0aac67a8cad059e31a2121c243068e33da4f3cce1195a0ad463449b5936a498c732800f0ea526d602591b30a4e06b230acde71a8e185415b82b51bfe0b1c64c46159bce351c1548dd484870a4c1448353048626a44da8615122a279a30ac6152031279e6f88d530cfa0adc15a8e13058e327a4dacca9121526ce0a19058935344340b591c10c2e3a124ced13d09723e4a4c3c64703c21af22bbc17b1f110b7621885dd07f102462ab85a50a5a15e468185770bc20ba417391490122130416e496d82e249040b4496ba3e21ec2489c17b16d923fe1e48ff6917f01ec09a4807983234b46c0821f18611d0e3ce82e68b9f153439d87430b9d1f9e15482ad1ab91f9671591ae8faf08ac5dd47938bae0ff2301c1450636180a3c2c6110f5d0d0e17683428eef138c81a475982e63b5a3a9c2c523191cee2a6803506cd1c6e2a481dd1c411c1e02b81c300d51bb62918aae87f713bc1fd4027804e302c669821f19611b062ae81f50b491ad62ae81f50b450fde27783f68d6307ac8bf44ad8ac609443d144ab8376018c75543e5895612b43ac83e48d0b4a9c0ad42f785ee44c233ecdf11aa60aa46ef46158cfa1944174859d0afa06ec00b86148bff1bc423092b88a3f3704263cc6108f309ac6bb4477817a0fea1d7c143225d0a1e6a282ab1a75098e0bd847683c3026c0bd81e1013619dc33f41e1865e026e28f866b0cee026c143826303c2131c33e84b7075e12548d98478898f274426389d7200a274a263c4c71aae120c2438a32898f289c7d58a2a88f312dc33b867d01360a1c131830f03c22cbc328814309c6130c27f83af0226054476d877d098e17fc41686850c1611e47a04685850e098c33b84e3028612dc33e83af02261ac40a845ff89c6050c25b86770cfa0ebc08981511db61df426386fb0f863e7a23cc4790afe439c2b48f4e898f275c90989d288f30ebc200d1b305cd098e200826308ef0cbc232c6b50b3910060bd8263813622fc25b828704c6235487e925111a1098e04d87d70faa098a143c677050e026c46b832f050e19dc04d88d70b3a026c33b828711ae1ad433b8287013605ec46b4287850e11dc5f142878cee0a1c04d84770b3a078451a4287813619dc143893d065e17fc14384770cee1b044af848b028619f425b865105ca46cc1d78fa312a10a1e23b867d0cee12dc143832f0d821944172829d23660ebc33b868523621dec395866b0dd90a1e0a084d709e611dc2ff809b0cfa19dc263866b096e20bc4188479062e098c51f848b1f4628b41d78113211a0a1c42386f1083a119472f87530a7610040608417144911e633b809b0bfe19f425b8bb7145a11e451f920b075d1bb61928e2c8dd71dec72f90ba88ef1adc23b817b0d6b4b0c9458ed106aa0434359cac702691a162458483150111de2ff809b0cee1a1451a86b708f219dc33e86b702861acc25b8a3f09163e8c5168477075d1a1635986b70bfe026c33e8677096e49c423c8477075e28b408c8639061e274464d45ff8cee026c4ec817b0bfe19fe1a98355052e0c4a2ffc67701360cbc4ec41a182f60d5a04dc6770342026c502423f82de33da04dc23f0a3e068419b83190bfe2314444809b0e763cfc90986831181026e33b8337061e026a2ffc3190a3e068433b8337061e17fc495867f0dfe1df47838461240a27f40f0c17d03c119fe2718edb1e7a044c33581430e5a0bfc86c8f0909f219f433b84b7075e27d421c86cb040e028c263866b096e1a1c34285c704460f5c4d489e704ba0ff474090691cf117fe2718319034219ac2ff8edb0e5a3c249358f850d0a3cf486c8107820e00c4376925c8bff0c6433b8337061e1cdc04dc33f01360d022fec28f12d516361418d768343147c0d045458c8e12647968dd883fb0aac64e41a1834219dc19b830f03fa110c30985fc83fb07f418c81a10cee0cdc187867d096e37bc176854511ee229c32883af23660b9c04d8f3103ce37022a2cdef0cee19ac27185450d0a1f0437c858d0bfb18e4708458d8cfa19dc25b907b075d151615c82ad0a43404c86a926a8a3f13fc2cc8b0f04c512762bd839288f319f43288477098613fc25082e9027615fc0408abc88ef46cc17243af892a3a9a19cc17302d10b2e025923c83c312dc7ca41a183c21adc0d041e18cee0c6419b830f1bde026c165867d0cfe36e40f086b305d23b440f391b31a8e0ad464c41e19b7237f40f08d7303ce351c15a82a9193246cc6ea41a18cee0cdc1878def01360b2c33e867f0d6a0ce491781a101c633cc66482791976079c16d83ae834336f46bf82791aca0b6c6d482ad05560aa46df8c831a4e2f448bc81a103d6163219cc677061e19f433f83391b7a315413f82831afe35940c6921d041e0b6c0db801f1b5214fc15481a11a4d0ebe65682a919b90ce633b830f075e317c19c8d95088a079c16d8784875f19dc187867d0cfe0ebc23c8c4d04f2314490e820f045e409c23b447983ce0b6c23bcc49055231621d7c27f05060ce46af81e705b6346c1548d86867319fc14a820e813719fc19c83af1c1e099c139809b1b2d0ebe35b8e00859708fc1658677066e0c3c33583af1226050c18c82ed051e379c35b8ded1b5e)) (q (ReplayFast.packedGroup 6 0x20407b83f90baa10c402d8091164a199430e857f071a0b9c7d982c1058a380c334836a886327cc176898a823b297400d8bd509fe050c26b84ef0cee052c08e843114522ef4260443189de12842cc8af1210242147e9830d0ae6186c2e8918a823b297400d8bd509fe19dc277814b099210c44a682170286135c52e860306360c0479e8153022600c47a190151f661424439877b0116397c0568f070dc204ac374811d05de29ea218c599086113265ea84ff0cee13bc0a58823126a10c4515879f0ef6397c85d80c51e86287a218c5dd09de12848408fd3210a15cc3118ee3017a2ddc1e583fb07fa04ec21882fa8983253c48c879f06631e1c39e929886031bc476d8e5f0efa300216ec64b0b32128405e84ef0bba3d0c8da830108620b741fd84c109760f2c81083a520e50c0632584a109ae3ecc284877d1db63cf40898ed7027603dc8e583f88037006c1808171066231d43288ed10b1e4b1454081b709911ace08988be899305c40b58b3f225a319c29c430180360cbc768902317960a740a184d70d66132453d879f0ef61df43958edb1e12054c53e866f06021a1a264c919137a2724264879e8d67006c0bd832f179619442c7814309ae0a5c1a7830503c21afc2be8a7b0f3e1df476d815102262da455e813489931dec395832524d502ee15f86b2803729745c0801b02e20cb405d915501ce0d5200dca7f09ae3f9c00d894e817705ec1968f25167e3e1c26485770176493a5c0c4a102f62f547748855007e16645c04bd5929a3f9c53f4b819a1e2e025e9c4a116263b7c30d8bd296ef020c5bb4bcb894216645978bca97a7192c7f284a102f647cc76b8a9f0801291e52387208603088c1804bcf8f3e0c945e6c77b0efa1cac76d8f09020d1c8e228864314f5132e2a5866f028649b493582ff24ba082c39142d7a4da0b5c94c407d866619447f0816d0f6a131403e812320ee2c920b4c16f02d2132c35e4bcb865e128485f898697933bd453d4bc58aba159c3324bbd863e1bf41a0828d13752ece5d98a7e977744e45dcc21322412ed676d8f0902a61a1c051919297670df453e4bb189963aea5cdc77d23612e56091857697271e7c3be8f091db61dec3958b918632041a5c6c3370d052e2e0b9849b027a3d8c01f8a5a971305cc7738f92820f050c93584e31d12404c86c8f69020d0dae1b58d48970b17245228a6697030cb406342e185c21e7209bc49b02e604da1b5d0ab06d52dfe5f78d5103ba38225becb4922511f9e3f38dd31a760adc6f24b6d9826348c1148d3696d305ec84141fd83fa37723f3c7e71a8a0ac46fd4b678016005405f4b639b822d365a68d9696af09946cb44138826351469881df17cd104e2098bed03a62faa209c1d921590d861af83610826004a5aac0950426392c35048ada1ba06aa33cc4f50a7d0a2e183828b1159136626c8e8689eb13b433c861f0d3d01c627a8070969b086c6204b17962e2d345aa821b18792d566c98b4d845208746124b49803a003c05f4b4188764af24d5c9a5135622b47f38916959f348410c8d30956f00440108128949304647dd8e41224d207e5678ab6827f0c1c09f8b410516308c40f89fa913b08341078015003a14b429a81bb054a0b8a145cb410ce204fc1838889028a0ca4145820714920bfa145cb41027e0c1c4448329028a19c40bd820905fe1cb43e48b4919860a2c44e881120aa23125a4c17b068e332a5a0d0231a19005e00b800b0251053e08c84dd029e3eea59fd2a32526004c0634ab7956e349259ed1c105d204348574a498e5e1cb438187c9169d207e7f389288b632bec08542c9834e0b242bb413f82f604fc19685b0900f306440345b190aa05ac06f85b0827f0cb409f481d82862cf21fbc20d1c7602740b3413fa04605ec183816902d604fc52483f7103e207459ec64311d319c4104832711d21142524c0cd00250fde0bd8169027e308c811830704120fdc50089fd0ce20c9c474905287ef08240bd8ec3061208340b484c902d6443418380c71a2203347c085772252013464a80e707ee29246cd4b3b87fa10da59cc041155643b433049b7892a13b47ea89b71a012cde1148d7a966b0ae461d4b339666086c1118c8496672fe410e8bfa8e2b1c546134b2d936e3d0257fc4d715fd086610c821d1ab12cae10c822518512c165828d30961b16d47514807900e2c341158d14961b30441108c1e959f2cfc68c821d1a812b0e5678b0d15852c861138dcf191a324a143cc91050e31da58ec227186a0aa461c4b0d961a089c5c082a917252c365b482a916cd2b3e5678b0d167608a45944b0d855208ac5c04b0b810e167c1024b098942182c76f4b078afe43ac28e42af960e2c2464082af1b4d2c2615a82a918fd2c1e692916318d92c166c2821f18652c0e6e58b01845630ca57fce3f02a52bee0068d1695ef025475b4af5983634c410d8d20821f065c08742bb994a0aec15b82b918ed0aee64b82bb1a892bb681382108f4715743d14ae78ace42e2571cead04192b866d68d8f0432087410d8d451bf2439461d4ad78082069a569c4a11dbd2aee25884bd0d352ade59b8d7c821f043c2664ab1851244dc113822518852abe683834d1b952a7e2bc8abd153d2aa619792c28d932aa43648cb895532aa467281c1195d2aa60e281cf1955090e5b682428c8319043d64a9f9c66) (ReplayFast.packedGroup 6 0x2af2047c09b011e13e4221833702fa2bbc31c830f229633d227cc4f90d0e1a7608c90d28d0f026c0478a02899713bc345830d0d3d13160f08eba893b126c27f817d1f024944532813d096612dc0398481093a1aea047c09b011e2e2424d84dd252a05f433f813902261a744ac408f811e1314265831b01360a9c26e84f90906025c18087bd1f321dec79e90d71cbe045408b8f07228a04b4045867f037a0bd4394886f10d61b3a33fc28f132d13e604d8a848997026c19c84dd0886251c4aa84832012050c3be8edb1e7a23c4089891f202a0c2c4a1883b06ca182c4a782d8898b023c33b84ff09de0ce40a5809b0546194483a84dd0996131476d90d701462a1404b877b1cbe451406084f9028209a453a44f98856407c8628f1289970ce404d89588673194483a8333098605bc0b58a81019a004c032408f82d2023c04d867f1522026c19c8edb09890ce604d84f9028219bc26e843902a6054408a84c524020ce2047c16907aa132c0a0809b054e137418d84c50d0e3b6c0a98151022a045c047468781362a42047c66f028213e426e84390e5a3c24365926b05fe3ca4343808f24ba088c52344cb81360a9c26e895512be120c902866f02861dec3be872b1db63c240a88f290d0e045418c84ca8e47099417c43398cde0c6c0a0809b09ba298c24190090c061ee43d8828f06721dea33fc4dd087225544af894709e6120c804866f0286480a048cedb0e5a02422edc5db16d5199e185823e8aef048c95944c58efa025c54244c38ca20ccc17444a3818a128c134416d9e16481204dc09b023b191c25086670a8a05f492884b70c9e2ddc719410989fe042417440919e120242084c1090d86213c261857f1d090426199857d22fe06ec0b68063098a2c9204dc4a1066e1374084811d013615dc7f28ad30c9e182c3118b770276044c8748ff10edd15de0b484830aee050424184dd20122edc3bd8a050632397c39583cd8cde25aa08ecaf1023a12841e6411d89421fb40b78b8f1f7a04f429585330316062408e87f8879b120c26e90090f0e1cf43be8edb0ef61cac72f83cd028242340899091063e0d0429d828f04ca19fc4cc43cd8906137480487870e7a1df47848edb0ef61cac4ad866f2026483c0a18319243e3fec17e81152555042608489fb02320f343af872312a50f36543928702d2254a084c4a115e2218c4308fbd12a62a1c33782a70632050c26e81090e6a1cdc72f872b17563b6c784903d02a6483c343812b07ae132a084c31909ba3fec19f91d1051e42440898f3d079a148437887251cbe042481e4779898a059a391cad30c160f360a084dd02a20f34776469d8282054476d91fc8d1717747e0467f8cde0bfa2c7c39d19cd15de4ad8ba51251041608280d286731c948cf40d19f2612e419c40c9819e03440124091a4d649a4809405b885e016c0488b8914f628a453f86431eb2403452e8a71137a1a2c3e6875d1eda494c5264091929a1a0c53d405b885e28a453b805b0122253453d879f0f0e1cf43be8edb09ae05bc18c8f3d1f72044c841898a812329ec5148a770f3e1e1c39e877f0ee61df476d877b1cbe122c42e885b02820c7c134903d11e23bd47dc853b14e211b44dd89f313160304081819f01020a548778205036e161432c860b01222ecc18582a30d39024653d879f0f0e1cf47dc898b1dea27cc42e885b0aee0242032c16f20f211cc84180811e42319c08f80c7230e009416d80c900c915de14a830b21de0a8c0cf81b71c46095c12f91050b8603c42f78416885f10bc47a442d893e020c216450f884a293225acb0f12d910be217902314fe308c53b877914ba13845e98a7b0c861f142129243149910be2178171065a2cfc2bb81230cfd10be2c7842f184625347f38a76885f05ec2c7877914ba253453e837d14ee4404939894d14fa0df453b849b065219bc42e885b02f6050c2708a7b13461c8c3218ef7019610bc3e4914b1376143c3968f09052e0c1425a84b905fe1a1c88882070b8e096c5628d9e8b1f29fc232c17b01771944197858f1da2466c232835501760d4a4deca7f0bda29c24d1c66d14f629c45268643080916de32391590b6d25460a188f0929f41bc70241b1841206c245fc3c307f521ce2b986668ef3139c1ea805b14ed1ba656e8c408d931bc43db872d020d19a619683508ccb0b9c3778fe48cc70b3456945d5865a4a8c5c544c99b820d2c700443182f60b121b7ce651c210b162508e330c963b5c8bb8663058e1de202dc8f50037297400d805b058a28a40b78cf7061e0b7418c809085bb14042cc8b0f256d0b1616283330ca20bac26b816f1e42418c0b5910d019a004c0638f7d06de3ecc284877d1db62c6c79e42c59452135c16e816f1e4208341628cd7041210c2162c16f1e42083428084a10b322c3c95b87ed1dae2e8c18682c5021a27d216ec16f05ba33dc1858319179227ca260cbb120c510c64df9043137905a6199865102d10dae1b58edb0e5a3c24193810686d71df43e4832719990b1618692a9134504765bb86c880b7006c0a184d700b628a45de894c80b7006c08e8a2900b60b144a78b9312a10b1602d801b023a28a418d809194f629f45e6879e80b7253452e801b17aa13fc58785990942047451482170ca2050c26b860306360c0437e83411e7a054c14480bd02263b5c80a813b2396))))) (q (q (q (ReplayFast.packedGroup 6 0x324637805a90b701f45c6885b075e21ac5c4895a90d7126c4b1887f11063ef4505486180fa183418d8f33023921761b985850f6e292c72f91c690b701f442d849b02fa3fe4948485ba576213e064805a875f4aec03e80c9075e016a423d21b1f251e4e0a88fdb0f251ec618d87b08faf08a414847939c4a01f23bbc54315651dd61998a9a8ed313bc3c94761805e1d823acc229181d1d5e04587d68a4308ac2904345868a01f239dc1d1246108f611e8af685170c24145471b805a1c6a394c3df0e751bde0178df28de315246d846c99c5201f233fcef500f9190621788ce86ef12541bb46298f3e01f2064c6550191008e01192368bfb14bc93b45758a4615d22f4c4df0ded14860458b2288cf0ca423343e3883e0f8a284c56f0ee9023e630826b1b8101f604780c900b64aec03e44af84ca1902175c4fd0ca6465203ec08f0192016c24a807d150a2a4c26b8321095e25641da83ab0682044c17544af8192023c02d887110da116e0b79092821319dc8ec8651092a3974319843b203a42a430f84ae80fb023c064805b092a2a1426b8143063201f44ac81090dfa044c7fd82eba12219fa03ec0c9011e01f402d410988b6142203ecbe3098a194419982eb087612545928b2f024e04ec084808700c201f2284c0c912b1132e30b8abc893b14bc8d94461836a0b9a08ec4e31365032606492bb01923bbc04782dd01922534325831f023a127419b8a830603213c662411d811e032416e894d063e04741808a7e88af020410140c981920b7404791eb129a050453b84d71626115c4f98a7f06460ed419f834105da262c83e811302a2033c37844578cee12845698fe50c46193c5bb813b0226116a1a1c60b1d390b5e147896e83233a0422b40cf90ba2d2a064c0c905ba023c2f4819109ae033c23082d7152a281419183b506862664858907d14aa044c244905a85af2b4c314860b1fca124c19b82d716ee0c7c09d81130a11118604782dd019217a40c880cf09fe191c0a084d7092610ec22d811320fa13e417482e7062e0a7437e833f08c226641768a0488c3050426b8a79099617f222dd08d1db61df48d8831f08c2211a16bcfe50c96124c21d8d2b21d615cc17484bd1cd1033e26b83371252256c3f7830f02860c645e682d72012247424480cf1282244402882ed08b625121bbc12506ed06462f480c909260b7419b8953028227ec54384e3061e0c6c16b89c1019e263c8e889b505da06447fa80f52131033e33784e320fa0a5408980cf100a148439b82ad067d17a68a880c888b719bc0a184d709e6116c19f450f82260eae84688471db60eaa284c8470eee0eae2308b9a86032d4436484668193023c16e80c9129a29f400d84d70602404c18d8bcd0226142480a850e8193023c53b405d82e6139488b85e90e5210ec24c85010c9634cc2cc8ed71c66393409080c907561e7402e8e9505cd1ca6093875889970ae482c44af8996350a16ec2dd0a0212ba1d1c36307450b7616e8768895f05bc7908599161e38c222dcf1b0e6e1cf422d8edb1e1212bc8ff90d88e4b09dc6cb43a184ee35da1c5cec11a523d220aec18d224104e624986251fa5045e20e810080e3050c3388070822b121420f83a0814b3c5c81b408f811e04540be849b1fda04540be91ee811f029404783230282045424d84dd02fa04e4089875702a21bc472f920d258d02960ae8959022a4034009849b02ba21b47de408f822a0574047811712c2126c0a084dd066e3d640be80a5027a04e404181130e4a296208bc15d011e045426e81170232126c0b98f3d0df61f0c1c58fed152d045e047815d141221e443e811509363ef208ac1171ebe057408a808f09ba2a347f98a0885a30b441694115822a3d7c08b46ad82820c8c33884671e721cb417f82670d5a09943e7870322890c76185829a822f05745424115811e057454681430906023c0ae887b10ee0a9c26e80970ef61df43c38e5f1db61cf40a98151022e045442d8961228a3c1c301831b011604b47cc86cf0e520c7242dc15d011e21e443e8065133e0a3c7fd476982de128409c813d156e01e40948023028d1d0e1158c04819f050c39691dd1769032628080cf01921da401246c58cda481a18ec28f05e9057618e8eef02ba023c18e8f5f0d890576047831d0d8a0c8458989fb10b6254c0a08fd10de2397c0ae874310bb09cc963485b90c2218c22181468d8b2c4c503869d1511051e28084a102de2e8c362814721c51fb627c82e68f8b218c43092b68347048c0d147bd80e604f20d1c30b03460b6203dc0fd1c86413403d477989de3d1a3abc3230ead1da63bc8e8e8e870c8c08c875685a33f2c16844f9890215fc933431d811e137422184f902fa0c7476b86f502262a5465f895a8deb05f427d900d0d890c7627c817d09ba1bd43368143063a3b5c08987bd1e791bd604784f90f8a05f47ac84dd1dae3e04089895d0282054437a876914d63fa452b46c58942192c16e8ed724f225ec220810d0e8513e604787ed09f21f144ad864b0ce20c7419b86c5109f0a744be44f98fda1f1418e84f912a61fe65848f108fdb023c54a808f15121f3658487b88f8b05bc16e91ee80e33bfc03887c88f7b1bc476d872b1e2e1cdc7ae476f89ba184c77c90c68ebf169428e47259dd63fa235dd0df08951a1e2ab8be089f32c2476c409b9a56) (q (ReplayFast.packedGroup 6 0x21443e0876d1f761444517407d975e10ba03dc60f00c901c64ea8613145101962718f76806305fc67b40198c1618347db805a801301c400c80650c521dec72f831f0a76030c0a0815b025a04ac3c3873d213e01ec153877d1db61cac26b88031002435c79e8ffb019e00c4132800902aa0bfa00cc0c900fa019426b86290ef61df42c8807b00e2397c18f853b02220064319805b0916067c18582d1053a033e31487870e7a1dec39587231ff5006603286290f0e1cf4038831f213e1dec3be8f091db61cac067811100ca01c40a086290ef6397c18f815b00f60204236853b0efe1dcc3be8edb0e5601f4245819f052a43bc10285850cb2182c0c180191b863b44132829d05f1033e15089c8803301c418f80650c521dec00c80cf1b85060e8fb847c803301c403286290ef6397c18f853b018605040ad812d025601f43c3873d1f061df47848edb0e56135c00c8337066a2fc46a990d70d7600b42fd818311021b1a08dc0810409044603880650c521dec72f831f0a76030c0a0815b025a04ac3c3873d00fa427c7c1807b054e1df42c88edb0e56135c245896502220c2c86b8f3d1ff600c4089826505fe0be4339829d030e0a7c16a87210c161b4436783590235044603286290ef6397c18f853b018605040ad812d025601f43c3873d1f0601ec153877d1e123b6c39584d721ae3cf47fd86bb006209943fd87fd11c101c6032807b0c521e1c39e877d1e123b6c3bd872b0032032494c86bb068a256c3f887ef123a01c4488407b8222050403d80650c521e1c39e877d1db61dec3958e5f09ae0c7c0ad853b025604b406190d71e7a3fec0188265102e206447041558e3e2162088c07b003224a203dc065063219fa032c0650d5a01ea084c0810e7d01c614a833080cb01c4064806500f605543288111010241d4084805b0d9206c414491d313f6067c102833106be10f441b91c48663020487781b7033e081415191d50616388c12f91051b3e149408f90690b4106c608880c90212016c0a0831f19da044c83483310546194404081b120ee41d40a08ced02261374038834119d21cdc0518edb0b22218c527831d14c21364478860b142a2702198c0710d9227ea0d8c0710d9227ec18f80c903620a54185819f21de36e48d38acc836305040388a73138209a406281b0821301c431989fb00e21944429849521220c7c0898633010213fc0a0810923a60cc47a1879309c22982198c289022610ec83a80c90662165c0a0807114e6298413484e11d950cc63ce82e7093a395a084c65120ea214c24a9091063e044c27f8141066e0d0439a87370e563b6c0a88fc309c20424038831f087641d4716829d05ca0b9c170859714c104460a0807100fa0324198805b09ba1b244fd831f02220bcc4c7411180e2474403e80c9066e0cec39b8edb02a2044c80a85a920720442198c0710c6627ec03891d1028201f418f83410e6a1ce472f877302b611b41348a73131e19448c48d3f149d0c76277842b203e431431f41119bd20c746d94065822201c40aa806500f62a1c19880810e7e01f4038831f02820a2432880c923a6016c0cf90ef10c2081404882db0b0a1bfc7708a4a866301c48e842d7874618da03dc01900e2254a032c06500f601c454342a180fa0dcc083416585e61972032c01900e2255c18c806482ab01c4544411180e201f419b830f18ca27ea03dc31f00cb20e41a0401985ae00647f5807c80330b5c00c881d00f9006616b86a700e201ec19082a102ca05bc790811102aa006403242a18026033420d416580fa01c45e187d10e7a3ee44c741558102319c01287ff052a491a03dc071064201f4321816f00f626941778faf178626e43e884950e7a41e47dc896480f705bc7908071064213dc280807d05420bbc179897b102620544ee89691c62050c3388bc3091a020414a9079210627c43e487cf08de044c506843909ba4a7476d872d0b2206dc3b8815513fe0bfc17e84491fd20f0c0518207053a0d8c4f1807b0ed246840b2905e854305bc038807d17861f2c3b982a120f21254427874d13f50a8603e8071064205bc3218bc30fa21cf47dc8f2112d21fdc3fa8faf1c622622088c11f0542044216bc2d706621dd2404c587149d1dd60b482d7042e01c443388690eea05bc67b8065066e0c323bac071066e01f41468217053626541798db68ccf1c1412f42d78cce0b5c314877d1db6135c79e811302de311c3ba46bb8d7601f216bc6670c521e1c39e877d1db601f426b80c905ae202479e811302de420c7fe8cf719d6016c18582f3200e2682404c80910163fec0328fdc85af18a43be8edb09ae3cf4089816f21060c6416b46758c163e2a16bc07d09ae122c33f82d71f31199e42d8fdf00e2271433a8667140119d603e82ef0ce9216e42d833900e201f4433886906322a3c41c8fb900ca265242dc4c500e201f418c8a01151e138c7da467582de33aa105c67504160bfa428c4e31f3d0cc6198862887530ea42d0439f8b0e0e7a420c3df1c190d161478344907301f439a87370e563b6c78486bb86e62e421d7c4dd09c2297209bc113026d01c67f1885b0d5a01c208ac4870c1a1aea038c86b24a2256c25c885b064205f47ac849b075e4aec806816700260304038813d12f63ef403388391082214408a885e80e327dc4f7807113d121ae03e885b2576) (ReplayFast.packedGroup 6 0x3182237c40f16e108fe0718cf6806308fc018416382c633da234c26d1aed11266bb82831c1d11069248e08887b38144208c408833099c6cb440582f633da1f2c27f1b2d0e8e447888d06ca22421bcc0e318c10dd613f8c60869f2b1c6bb4031869e00c447d434f912a23ec24d834f24a205f4081910109ca239447a890111ba0d9432383791c090d7e46a860d0c810d3e469831b069d0d660f78d76869f0cd47004345917223942e48902867737bc6a8928f03b22b1c5f7433184ce383a18ac6430cda11ea184ca3f020624f20d3c49b200501f66788743195901ee10b813f0625008e03e817b058a008a038cad7034e012c09a4023804601ec0388301903a2a12150caa709f1059e69586d282ab132467b4111892a10ba061c4951faa2cb203ec15500f701c4011807b184601f424d817f01863c541a240c381863d645d7842f075e18d450283a31405030e0a08f59175e10bc31a82a114d22924548407d98462ebc7ac807d022224a410b85e50185044610b8313140a18e410b85e52296382c4f240c382fe106425c82171dd221540b3831316fa2ce471d8c1680fb01f4088895a80fb2ebc21781191eb213740bf866d218e01f408a845f0f6e1f0478b86f90d560c5c180902f133a10744a280a70b92030a180c99d12b10a8608c84dd218e04542428a528257404430c40c9855230aa03dc02300f63f8c10b8009062a04ac7ac85e501920cec0be82a1139e029c61e8b4924f10a8610b831502fa4a547198ed724f237ac56b810d1a960aa46eb429f821a44a2095c217062a00243418f5902fa0a7c51f8a1b0a22029c4e88639066230fc5be906c80f701ec19d80090dea24e2064ca3b0b92286203dc0231fc64aec10b8009062a274431c8cf5001205cc491893b127a2f0449a4071804601c45448141042e0be4611817f00f63c54832842f0192282c4f586350b9227841ba85e51c2d03260bf902f083a3c54217906518462a5408c8a6b014e449c2e485e880f7308c1ac8c23175e10bc0a08119025601ec5249127152e1bec3e1918e80f73d6453540718046085c00480711402276c4978c23062601ec69e885480f700244ed8c2306b101c60118a8900e249cc038807b085e308c31c8c230256085c1898e1081870f94893407b975e01c6004893f02e601c478780c880e3002449f8fc50012030c5204023804610c403d402380f601c401182a1138a26944e1864320aa1f243e585910ee63eec2178495248647cc4d78d3f12c90a8603d807100460c0421788a913fa0a84546430180f601c4011849502820c045008815102627f4338832920aa1f2439682ff040e0d3c184817b052e47cc8a98e31016a468a1a7ca01065227f482a87c90e5a3c2476d8443020e27fa180c34f06021014545832906bd106e8e08617037510161808643092a05ec92191f31f36044c5a887c70f52294469f899286030c041a7c309092a05ec8f989b486032a34547860f151e2014089817b1f3501ee0388023060201ea150c14105410c060048a3702ae192c8e7830080f7008c0388009146628dc32189ad00f6274c8e787ad198a0d3c2708a171e8628821afc7c716a233143db82b30f4d01ee00489d3146a01ec5198a3715a6182c3d38b510f6d01ee004807b146d01c67f18070869f41543e587730f923b6c0a081b31ed23cf4155905c85432d444104071804601c4150834f00462ebc2178a5b02261f1c548835f14090e8e3368643022a121c3068113109a2da491d435f9f761d9478b905485430a845034359941205fc5058baf13f10a86011807105420d3e24c817f175e0d16325813d23da1992150c02300e2008c0a08baf085e0464095912f100a2a5a038c00900e2275214fc68313ad01c600482f9147605041508009145201c414f433b82fa3c52198c68314550be60048a3c85432d44234429f9f423f4203dc32b00f506c61328c60830f284450c8a230ce210120c1cd7704d609841368c611b2e051e88a8e0e8047008c0a3818312a605c44e0832d06120d3c14989a88307008c0a38155801228c20a3cc2300123f1449c405d88a21d9c7dd4023801201744d689c909c6051c4e2891b02e20cb40678f25135244347c3816b1d86008c4e1414780ba272400489ad02fe2ebc4d88147122e24843628918828f002408889ac825b161c426412b8c26184454b407d8c261e9a02ec05d00fa254c0b8832d13520a4c1aa40cf865a4a8c28084b480474a8c32a80cf085e008c3598114819f12545af923e80fb002451a89d3104a24dc4138a37064e1dbc03d8a271466124c0b78ed702422e8a02ec07d00ba296c0889273022624b4095892a80bb002449189d913b60c9c0b9805d13ae019428889d080fb033c52d8113022249cc096807d12be190c33883270d561f242c88fbb1c6e0eea03ec3270ede01f2096c96312c204ae948807c822305fc19685d51a6611c401140cf893613ec004830f019e24f449f8335064e2e6403d893b24f6192c14e82e90c2a047427c81eb2035033e0048173019201740678a3f0ce20c9c82987c90b223eec2888a2c819f017406480cf0221017627d8b0f0b3201740a3411182e60024193876f0a2228aa067c17300f60c5c7c38f92819305cc24d84fb0012290c33780c31482192c02e8ed7145e49e47828441021a12143f690971425030e0048a4302e6))) (q (q (ReplayFast.packedGroup 6 0x2e846a880471c0e01246209139015238141ae914f0ac20e046018e0909220e541d385490de2075c8b5870f1c1e1ccc2da8ea10b1635dc2b6818b23ce14fa054cd5100660f6c05986e10e161b3a024cdc1000a0354630806d04262d5a023cd511b8200140768c41227200cc02383b70e863822023cd51000a01b40768c41006644e46e08c031c0a00c6367870d0dc63a34007cc6101ba33da002c06d17de00140078563048e419c7078047188200c4703836105021bec702906f1cda12440fa81e7077e35dc1c48279032a16e46cb40398d0207d43608ef10d6a06ac7368395054e1954313804b1c0a384401c8c9c808f158c12390671ca22b946cb80d903ce1114630400f800a01b46a880311c0e011c6208471001e382402483950e0e38142aa86d2801f2fbc0188e07008e3104002806d08e23544356800f1c0a15843b340498aae2f8457c8d771b2e09e47078eb1052a3cda023c031000a01b412680d918c2011c05483bd0092158405f9067012a1ea2054cc611c0e01b47588e0f07621682023c0db00631384002400f805a0a1438d400597de01b40188dc1000a003c620819b1c0e0a041b48e09077a078c1ae906f09223c341df83890152065402385b9169902a61408395005201b405486e10db200021b4c00f033601b46e0810106d2103c8fd8b4c881f22e41b4cbef000a003c620819b1c0e0a046e0806d0ac6062411d87291b2e38141ae906f04ce383c2b9916109ea388a140ce7b1c0a0f6c1cc88da83372fbc6e0800f18820014036819b072a067470481e3229a2d8c23e419d80da1c8c6e0419b97de37040078c41005201b400285631cf638140cd8e092492151c39c86e10152419c1b78e0e8153085c11d80a9011a365a0cdcdc100da00c4281914d086e365c1338e0f1e6e103c0f5847a832b158c0c486790bcd011e45884211165003e6e080051ca2365c0368253008e41240d840059b822fbc6a881d5001e0e540ca8c4122720a040028e050e1a45a40ce917c832b2fbc0078dc100da2ee41ca8d5103aa00b43e38e05033645cc0ca819d8aa638442de8c9d056a37ba0cdc70d0db61dd2007c00f1c0e2374018842511c9036e7038bef06d22372007cbef1b823544016806d01b6310489c800f1c12161c378400f80da036c89c8c4117de37046a881d5005a155c2c381991c0a1c1477d800f0335036e5f78dc11aa2075433280db1c0a318402a819d1c1249243e18217248906766e085e304822d5a036ce0d00da31040ce85968d8f35dc0e7c1cf1bdd0676270819c8cbb07946f7419d80da3104706819d0b2f165c70345d584d631820cec19d0d8e2fba0cec41d00da31047068dc1045217540ce83950e3e38141d68e0903c611f61ec876918c106760368c411c1a067423e45d5988200a47068dc1045235440ea927d0b0f1c343718e8d18c20f660728cf680db38342c380f301b203ac7038c6117de01b472882451622365c704839d04ee35dc0f38e6d1c0a0ef41ec88da80db2fbc6a8806d042e08846cb80951cc202fc70780490ec238122c3c5d51b82161c728865d1b2d0cc60d8917f066237022c3cbef1b8238346a8802d03aa089c43a870d0db6161c3c983950ee91f2e1308d768f8f075492280550c7d1f0e6a8854917de01546e081d5005a38149248d8d248a1b74890873323221eb675f8e0e8bc7155c2f190670b721ea61f28e0e8f4f47ec630479d83b637ba3c9ce0706d21dd66c6863e80db35445f787751c0a1bd45f7802d10ea1c3438786db0e661e4c2ad85651c1238440368dee8f272fbc7b9839500d601543c6c0d918c11dd66a88bef07320f6437a8d0a8ee3099c707876f84ca09846308d7703d245fa002c02900091da60148e8d21e63632383cc4117de15841ca87070ecf354410f8af91b2d1c1e62084711aa200a405486e10e161b6438d8e090ece318475287071aed1d9e6a88c410dea48d2002c6e30db602a4002806a896b365c25a826b04ce35dc3628e0e8ecb1c846cb474d8ac6091c5ad47438de21cfe38686e31d1a12d239cc1e30f1e1b648c8806b1b1a383c02b8c611ea235da394c3950e3e38341b183bd0e471c848a68d968e4309846bb82650af207ac7428c608e3f00d411483df0e5239c405942819882370401a8d51227207540cc92450e1a001414046fb848e11c41b183951c0e0ef436981f51de215448ce8d830c4e384237cc23f18c11bd60ec8dee8da70f6c8ba46d1872e0d9a367cd5103321b260e98dee8d8f03dc67b46c583d22afa35dc57303ee403a1cdcc41005237046a8913903aa155489280b2833b381c01480310a0608a42a683df01661b8437286d90f3606747078437081e31846f781df0bf5066e64e819b1aa10dbe0f182671b2e16e41cd854723221e343c887090db61bc491a8d5118c208ec74f419ba2fa066c153836f24951ab61cb86ac8d6702cc7398ab28d5b0f6c355c54722e91a9e0e68dee88e3023404584711b2d19ce2708e068ccb15847b94369873a0e6470483691c091976132863f98c218a606b8cf68c3303d467b461584e6383a2f4c3dd07b638346018e048bab03a467b45a1880623b22cbc3dd11c9161e0788cf689cb09fc70744e181f633da26cc3311b2d12e60518e0d04be0f7c23e44b581c2318224ec27718c111f673d8e0488f70e84630444183e607d42204471a2de) (ReplayFast.packedGroup 6 0x31043ce8fa8800f383c00180070aba07d40278bef0eaa365c55c929e809f000c707804f03ea0ffc1178d770d4e2592003c0031c1e38340038bef1a3a35dc06f8030800f35447078007188202bc0428d76815f000c14186f8810b354401680031d4a318474686e10e161bd493e40079c1e000c003804f9b2e4a8401bcea506e9001e0018233000e00ae6bb82830501001e001823303de1bd44b240039b8200ac01b8003000e013c2b180410476415c057404f8ede365a015c003177635446e080b31c12075c0158e07000600141ea804e806f000c0038dc11c1e00dc10b8bbb0082158c06d40379b82383c20c8037000608ec45c40378056381c0018dc1000a0f546a880371c12075c027c04f18820fcc036c65f1c0900de6e0803718c201b423c40379b82383c2348037000d00c61418c60805700c40038dc1010a00aa057c1ab18c207a423c4085800600c42b18007008237041338d970476036a018c003000a0fbc89c8c4107d2381401a80070062370201bc1f10b89000e0038dc1000a0f547068037030638240428c410452000c70786c51aee003e135800e8007150c3bb86b30f32000c37180ae810b370401b8007037e0212045c0d518c10216045800701aa0212045cdc1006e001c045802b9c1e1b14015408b9c1a0014003818301da31046e082291c120f543bb87990dc600141ea80e118c2022c05741bf8d8a35dc1308d97033708e475f4183830600dc00381f70aba01040028b9f1742066c1fc83b30aea16920cdcdc1000e00dc0fb855d00560edc7b34195876e1aea0c1cdc1006e001c55582391b2e07dc55c87ca806f38346e0800507aa354411380b31c1200dc620804f80663aa437840379aa23704059804f1c1a089c01b818304ae22e20c1c5bf220a3afa01bcdc11c12075c70382270a9e00141ea8e0f156614242b78797072a0e5c385878f1c0a30542c48def006e4a3417d8c9c816737040368182810b383c703800518c23c4c2d0404f9c1a37046a88227000a0f540278c4104be00cc0428d7700da38240eb86f11f521c342d785b30dc6383c6cb80b101123982042c0331b82089c00381bf0e7e3052036c6ef000d013e0768006805735dc07085d4800f370400283d517de01b4003802b042e021470380b318822d342dc804f1c12078c1ce81851d3e31820c2c029011648d487980aa809f2fbc0028dc100da001c0158217010a381c0598b4d009e35dc05fc26d1c1e415c2ea40b387aa0fcc5728e05037a0e640598e351c1102ce01781bd03d635dc02b806b0daa1b5c388874106ce145c0c24085842e00141ea83e907de38146208b4d005e0214707905718c2022c05586e11cde164c70480bf08f1021600283ef18820fa4702836f1c1211a4027c57903d648ac73e402b800e01b45f78dc1000a0f540158e07009e310401480b30dc21b640428e0903c60e74000408580da37040428764817f15cc2da86b103d63cdc71c85f4810b001c002806d1b822fbc015804f010a08ec82b819a810b37047078419047647ec080404f97de00ac703800507e6094c5728e050732013c1de88ae809f07ac6bb826d017e383a015c00507aa0fa41f78e05188200bc05986e11cde164c704802b1aee09b470782790ec900ae1f48e0503120f542bc81eb1e6a3ad41ca842906ce004c2a887211c22365c2dc861d228d001e0368bef1b8200141ea8e0d010a3104014822901661b84372871d0f1e1b643cd82851b2e065470383f90ad2013c28d8007005638242a181e315a900ae6208229005200141ea80b30dca1e6c37086d9050a365c0158d7700ae0724034402b8b7e15cc0f5922b0429001e7068dc11c1e2acc13687770a32152c6bb8e091c2215e40f582cf231a1d4c2d28def193a0a9c6ee839503be001c0154285845216cc3908f1f1c1106561ea8229032a383c13c8e0903c60a121b0c26b222a3182142d1150bf6318213cc57308de066e63084790ae6157481281eb1c7216920cacab304da1ddc2a6854b1aee38247028e110af207ac02783ad0b4e46343169088810b38340368dc1010a085c5b98ebf17de09e4703800507aa383c0cd8e6d037a06547048543073a46443c88763084e0a0671d8c6084f300141f587ad033738142a68bef000a0f540cd8e0903c6067692485931d8e46420cdcadb032b07ac2344085810a22e205fcebf015309846cb4085817a0012036cbef1b8200141ea8b9f1742354401681d500da0214620913907363814059835d0ac21b8438586f122e645f470485531c2202fc0548e0f0b6a35b42b981951b2e09846bb818b1c923b8c1d291d6832b2e7c82b8b19098d02a613380a91b2d02fe1ae8dc1010a35448d482550152383c2b985db0c0a3cbc6ee40a984e6394c63040859b8235440ea802d07aa0fbc1f98e071c0a15541cc8d0b06ce085c89087490dba36343d3406d800a0f546e08e0d1aa2153c1138bef005a075460a870f0f3617342d685b32206365a023c7cb1b2d001602386190009012670485490f3a45a2023c00500da011c2b18041009202a404281aa8153011c002806d1b8208ec3b88d968093012462080bf1c0e02a47048047000a39ec2f48e05072e236a05fc005008e010403685631b82065483381ab017e383a0cac005008e01b46e0823b0969036e0d580bf83d211a2054c19d008f3704002806d173e)) (q (ReplayFast.packedGroup 6 0x1b641ca8000832b38346e080b1011625946a88257032a21d41ca870d0e8e09b470785730e8a156c70286f71c0e11bc2ea419580ae38346a8802d10ea29bc386418586c2096a06ac0d50ba901a636c80688267000c0048d51044e03b60168e8281cf08e405440b1842e08a41138c4115b63542045c1c71bdd0216020918c80db00c47068c41010a022c6a8806d0157000c00489768117000c004822b12ca0a5c4bb406d9882383414b806d12c902166bb86a70c322fba036c22315be365a029cb5b1556159c330404f896e1e82024c9e511ca286433f8a60807725dc00488a4807328c400488fa806300e401b8d771c1e0364018403981b206146bb402f8aba1d12015c47f2549002e0998480800f423c469400582e6211a001c003000e00ac2da803b0e9a091c2b18bef0bc200e47048005037a07440d58d7700162ad2002c003000e00ac01d82470ac616d42f080391c121d345f7800507aa00bc62084710052014c6bb805700920fa4703839d015643cc0354049800a0f540018007005600ec123874d0ac616d42f080391c1200bc03640398ae600e2017c74d17de0f541f98b1115ca381470481e7088200bc2c98c071aed00ee0038003067635440158007000600141ea803b17de01246cb808b188200cc10f80850dc21c2c71081990a92381470481f907663cda024c02b1a9a000a01dc00300ce00ec6bb80ed0056001c0018005173e2e840c6823522de084c73e8e6718c2310400f809d0092155c2b9905f1ad900ee6a8802d00ce001c0158003000a15f474c83c9016245c40dd81ef1c1237bc3ca8d97009e087c620803b0e8e1c3492d898d056a0aa47088c9d058e3772058c0030056001c2be8e99000a0fbc7a884291882318434380488057001c001802b1c1202c40738194837f173473981c2830b1c9463040e7816200ac32e8e088167365c13d8e00816302c40028003000e38340158e090306039c5f78ac71aee03e41fc85690eaa365c13b80b281cf001400180071c1a00ac70481831882150c01481851aee039c2c78e0681cf06146bb8003000e02c40738c6104ee365c1178dd081cf039c0014185800a000c0038e0d005638240c18c4101620f540f3917f18c206141ce8672816300ac7048007000635440588b7f038a0d3a058c0050006001c706802b1c12060c620803304560f5493e870d0dc602140588d97011217e20c1c1830cba06565f78ac70d8d060e01b8d9703062fbc045cac71aee09dc0454183832a354412283d500a6060a0cec5710e7633bc3c5405380ce15f40f381bb1cda014c70292490b2600bc5ff4195806e365c2d98221032a2fbc5638183830635da0cac54307aa39ac38d402b800e000c0028573005635dc0c1819d037e1b043538194837f0674001833b000d06760028003000e00ac6bb8183188215cc706819d1aa215740fa86c1039e365c0df819597de06541d983f8837f00141ea8057005206fc37081c2839f08bc2df88ac8387023411180b0837f0e5436c9232833b00140018007005635dc0c18c411c1a0f5411580331d5249f20c1c03701db365c11f849c806f16fc2ef402b800e15cc0018005173e2e840f781bb00c63aac2928e910bea19441e4917109f2128469a40078006383c003802b1aee0a0c630916f254100ae01b8e090006001c015874d048e00141ea81e715ca39b4036cc411c0a492423886aa8057001c00180051aa200ac01b8e0900da35dc0768c6122de365c10f8c4107de0fcc01d8e071c0a1d1c1cb87911d4103b60368448807715241ea83ef07e6381c702803b0da101b67078d510056000c0368d97043e036e620827f0f1901b6003879500050126704800507aa2fbc5bf8185073a49241f48e06806f001c00180372542000c00380371aee383c8b78030806f383c7528c610f2a0f92015cd51000e00141ea80371c1215240248d97005635dc0e2806d188202be04290f922d101b61ea83ef07e601b4703402b800e013c5f7802b000607b43ce8964809f00141ea871b0e1a1b8c3a380850b26013a024cd51006e00ac0248006809f38141f98c40809335447048549000a0f541098e7d1882022401980b10dc21c2c3ce8e20806f01246cb92a1000600dc70740498006001c707916f18c2012468e858c8093001c6a8802b000645bc6308e0f17de01240e187951aed01264b2828306b100ae0038e0f000600141ea8217049a08d46208d97010a1b84385827f254231847528048800f383c0018e0d000e00ac0578d970446013a057c217015e2d6c1ff85251aee3a7c01840af9c1a3544115804f81d63102015c007042e383c7068003000a0f545f780af0056365c1118c41162238242a180db0cba013a06dce6d03ce4a7a015c00307fe00aa057ce0d000e35441108d970456085c374404f97de067470240079c1e383400180071c12013c0578bef01b635dc95081f3045e073c4b240db87fe365c13f80b381be3182057c04f1c1e00141ea87770f321b8c3cb8e6f0006164c70280af1aee0a0c9508c61045e38ea057c003000a0f540f383ff1cda365c1228c41011a00a4058404f9c1e00141ea87770f321b8c0018d51009e365c13f8c61010a0364620408580663a4a027c00507aa1ddc3cb870b1aa21c6c5f785af009e35dc0e2927d0506022c620404f9aa21c6c5f78003000a0f540f68eb90bbe) (ReplayFast.packedGroup 6 0xef41b18a31000200ac04580691446108450c83f306da2d3402d89ad078e177451d40699c0e38240018009073a29b4508405f80a6000402f81eb1ca600bc00180090c524a6a02fc00100a637040178003001235dc1368e0f01b626b41308d97047607ea02bc3d900a7370463086150a3e014c630800100d2479470a823b0409014e6308dc10c2a31840178001011e35dc0f5805300d2084c08040539bde35440c58573000216d42ab8dc1000600245d08b9f00d247948128e15081609bc70082db001e1ae46ee83ed055245841d4869300ae0b4c407402f80a600bc00080b11a9a365c04a8ea500be35445bf80d9052e310410f8964812b00040298d4d1b2e318427280b1005e00042da855f012a02ca058c29900a700bc0728bef00a638246e08001017e383c0f180030012099c6cb8037a3f602c410b80371aa102fe05f835081cb370463086151b82318401780010b6a15f413785f3065e3802029c0e51c1e014c6e080011ca61062029ce0f00a63182072c00106a20cbc58640d5800248cc0358c41005a2b946a8402f81aa0394000916f005e365a072c0d51aee370400082611ca6365a06dc21720ae448206acd770a3e3184069c0011a9a1c9202fc1e71d0a14b42b182470bc2079c123912b1d0a158c0d5800d15ca39b402f86ed01c61de465a80d2817f16d404a40b1847647ea055c00911b902a62da8eae812b15f474540578c8a3b8c02b403180621f6a045ca3900db0024480406380b623d2007c4ff0d6e003a02bc67b0c12388a01bc54901d900c6004882480532fd460240018002000c7068009006200dc1ff8dc100ae06f40f48bef00c6066c620822905221c6438b86d90dbe44546308dd1005237047068229246a488c1ca80b080c7383401b800100ae07ac704854300620ffc6e081e917de06f400180091c1e018c1ab827318c2035c62080e504520a447038719073a1e3c8c84063806e000402b8e0f1c1a00c41ff8dc11bde000c0048a3100c631841388e0105b63774036819f13aa0aac1d58163127101b60018009135a08a43148c4080af0004018855f000200dc0188e0f00ae3184742852d245d018e707805787fe014e1398dc0806f00c401b80530b7e440a029c05700a600dc6e08e0f00c6436c1398c6101ae46fa031c0370062370470782730501015e6a88e0d006e37041138031000600244d6825f012a17e401b8003001235447068dc1044e26b412f8e0f04e618fa029cd511c1a00dc6e08227006200042af8e0f00a6015c4b2825f04e6318406b835680af35443648dc080a73544001800912ee37040ea81d700c500de6a880310002014c02b857d006e0a4c70a8ebc806f38340188057006e3104115808a80af0a647068031000600240368e0f000600241198e6701b203cc6308e07082e100c5114053800200c42af8001006235447068e0f0152015c029899b0bda26140558c4104560352055c2331ac6399c07984168153014c055408b8006002487040539aa2022c00040319b2e000c0048e0d000200c402981bd0152079c0f48dc116e62fbc1ab806918c2035c620808d00520a4438b86df015a0f740728e068153014c0188e0d1b2e000c6a882210532095c4e084d706a219a4197891d1c5e272a029c0531b2e00041988dc080a702fc0188d971c1a2e845cf8001015215f40dd80e71c12036c14b805312c9036e10b82231882060c5b340a98002365c01880bf1c1e036c0548053852e014a073c55d008d014e6f78ae91c1207945f78b5b00a6159c94689c681b7383c7068d970446036a05fce0d1b2e00046a88221017e370412b896503aa075c5f786ef1c1102fe6cb8d51006202fc707833b0062365c7068d510442035614b8964817f38341108001011602a61448965048609f4264408b9bde07640ed80628063000c00480010062022c0f38b73135a01a431f825a811700c47068d97000600246a88221135a0a5412b40319b2e00040188dc1011645fc0d8408b806213646e040639c122ae45f7403181160004054857d158e06ec0318def17de000c0048ba1173e25dc01880be815302a46cb40bf83ca3822054ce0f19ee09fc1bc408b800600246cb8e0d1aa208844d6825704ba37bc001800912ee07640758bee80af157c2ce40478af212aa018c55d1d5500066bb80011b82022c00080471b8100be6bb828904ea0552000c02f05320002017c003001235dc706802f1b8200c46208229135a022c12d4031805e37046bb80d500ae00bc6e08d77000207fc0548239017d00be7068003001200040188c4101ce07cc01740e79aee015c7048e0d00022fbc0de819d0ce500be0178d5081630f5425c406996ae370202bc0030012383400081bd016237040738c4100ae1c643eb4057800600240588dc11aee38340738c41045200040de89ad04be07dc5f7802900ae01a2073c0b11b8235dc135863e815302a46e040b180060024706800103ea3544018806d988200be11590e0801f133404e85f8800301b46bb80011c1200bc0078dc0811709ac136814718c100be6e081cb011602c44b2826d1c1e06140e5802e81633704706821716e608a462090b515b1022e5f78e0d0a8604cc6e0400180da35dc6e080030012022c0008bef12ee33442ea4001800637047068001032900be07389648003022c058800904da0a447078719005e)))) (q (q (ReplayFast.packedGroup 6 0x38ec2178e9b057e0b0409a80e700b20d740218f608113001c482808922a21f3453f4089800e002451e8a9302f63ff48038a7e80db182c3dc40678226141a00cc8b91fce2472003c00701220cdc0018038800f024419b831101220cdc033806d0032034c27f8b0f01b645442cc84d50942002419b82a7063605143d886030512001c47a81bd033e41f48ea8b0b0aee120c04b82f50226047c46e80250ef61c9c81d84a301121cac5d5820b06b5036e004889480cf01b4323806701b501b6048801900d90246232809081b712843ec4091800628c451d80db06722d84072865100ce41c40398aad05d20b9c18b829d01210396328806720f9036e00c8a388197120c551409b8c560f02048c66f1272051417e872f1e7e1c0c3424067859a3d4a015c4d502d9006632880910caa00ac004801909fe000c47e88a305e60a3c18c833d0e6e3c241b9806711e5024604d802b0012006400188b7003200ac004800311fa00240cf8339052a02044498109040a2174479402b80321194001809b135a00ac51a406781223ff2015c00311a2050c33784e30caa13fc19c8937064a040c328806712ea0244513860d090e4a44015811d02261edc14e90151cbe3b840968a0e812310ec24a812709f21fb480a813b05820af407a8637160e169c28e4067800624dc19288d1028619bc271819f052a02040848091040a289c37f85850c1a121c0ad846d1099006600c846501a5006619c801909aa484c3be8f091e52182c1b9866f0f0e1cf43bf874f0ef61cac72f800909163e4418c82f30cae3e640338891028a4822033c1270c6e042403387a51141006632a846509fe0ce400c888b0cde05141928ee524260d7c3bd843b092a049c39582fd053a194484d87ec8033484c8038bcd062e194400c86bc80cf194427f843b092a2c9409d87ed0706019c16082d68177129c25288f88137085c2328310811f182c306808e803312dc33580191dc9023e373842e806f38f49094003806e060405d8002806f3f8c187808f006e000c0be925100aa12dc04d926520fe37642a28745059a420a04dc0091471023e3418037001203b449c406b842e0c4201bc06b006e098c001406b9fc600dc187405f8c22190201bc00302fa2bbc023817d2202144402f8f5900d60c14217834512062994480860d11ba23b41b283c5083e19bc01b406b82fa01ac081808a80ff048c03f813a80d705f400184c1112901a6660826119b5017e7ac88e480af19bc95f4055886a4ad2029c2e703e2026a001c003008f4944259817d2202126427d8fe515a64a54956403789be1a241f04003808e3d6401b8baf030218d4001805317ca10ba029c63514a5011e7ac800314cd00de04580039fc6000c01b8047152a2ebc047842e808f00dc17c8002806f140c00180231eb200dc182863503022ebc21783af090e011c336860d062a1cc403287bf062e1c4c1aa8289053229147ec8b85014e08241164047800600dc2818023060a207465e403780063d6401b804702fa144402d40478cda0024221817d00d6440402340378006002401b92bb145900de0018009105e20c47ac844302fa4ad48808047226a015a001cf59000600dc7f188e7120e137c4628909011618d45d788df11ee0d94242861321be111a01bc037184600dc5d78053006e3d6448286350256240a029c905006e05e4288842f01b6240a01bcfe31eb2000c0298101257600dc02f80550d06226a02ac17d2202040c02a405380063f1418740039eb2014c08a830501ca239c45d8635175e137c2e488df11ee0d94001889700d2051406588ba80074034477841f070a000c5d441158116014e7ac80ed022a0c1c18289030c6a2ebc19b8641025623ac45e805311c504ae19b86410c1a121c01b8ecd0f6e1f0478b876d088e0e3c1d1411581da1a0c44a41018d0602fa076d285000a038402b40e798d6336468440e5860e241a06dc3bb099e493408a40d9825e3a5a02ac009111a2224246805481ab241c0048a3e81a728ec0048902817f24f40048898806f136c01b40b38b922512058c67105fd01ae01587c10eda01ac90840a9926a0024448409592620024446408fa49a4a42035c113034d006632a801880d32424194889680bf1a0c445405782e600b2023c103061224c449a89330cda011a02ac66d0c861eac2544053825643da023c12b005500de26f8a5c805b126c09e402b89b61cc2001c9090bda23ba000c02b047e000c015802f05362fbc0298e07005a38241ce802b18c201540018001042e091c6a88b7f0e362b2c06a402d8056000c017829b0002155c6308ba1173e08d46cb80470741000e001823f0055000e015802f17de000c0048c61006e35dc0f78e09005a383c0298e07073a100c50883b11445014e270802a805b00ac01b8d7703de38240f38d5117de00b46f78c6100aa06f400080a900ae365c0298e07073a01ac36b870924b609ec1548e0105b6377202bc2351c29014e015800301e631040178009043e438201bcc6101a600ae0158dc1005e2fbc001800900a600dc01580570b8a35da02bc02b1b8200bc5f78003001207244bb4037805637040178bef0006002401b80539c12078c4bb4037805600042ab851f173e2e84023402b80a606f46e08bef00060024000805f1c1200dc02f80571c0e3704704802f000600245f7839d1422) (q (ReplayFast.packedGroup 6 0x14c26a8091037502e614b8c8e812305ec92180911dae02dc32581670d9a2b4a048c051012205ec14b8355062e073c480409180ea01444824075880a014c0f084ff00060cbc5798aa925461afc0cb857d038a024424a80fd017202f405a84f1029606642be817b00a617d40828b69021a01d2082c57d156a2af40e340fd880a014c5798197038a12540f0832f0d7e2aa42be80910ca205ec029829701fa2da40408fe11c362bec08240fd8afa45fc55e80fc83c7192443941df892a3a0488d918d1305075e887821483ab0b7c27c412785b6049a0e8cd7117d2076468941cfa2da46920e5c1c117cd07266aa8df703b22fca0e3c017026906ee4638e2f111105ce066802282db000c67b4067a01617fc7e8404d809a067202bc99100ba229a028c0cd00a2256c02e843b00a2015c26b87b3092a071454a405780a206ec02e843b1fce2a5c24a81c480a305cc337806700a20334279816d091643f401b92130a0e249c3bd877d0efe044c76d874f21b20f7c1eb83dd00ae118c9218b69124a0e7c485416d80ce06ec0b6417380a201740e3848b200a141c30581130c6e05cc3798e7a838f19bc0a18067037601440668947239a244c48f4067839206ec02e8443179e0df402e8263248605ec52c80671f3506ee02e81bb038e05ec76b8113064a0eaa0e3c1c7019a256a0e3c1c71fce490c0bd8a5700ce3b5a0e3c05d088603341b5895c82e30cbc4c3405180a2071c245805d092a05c47f3843b039205ec8f981c513423d5c50541c982f63ff402e41c7819a256c02e849500a2122c0b8405180a2017424a843b038b13fc554865123e613e20ddcec504c505c679583430a0d014602e805102e22a5c1c58a590912141c79581130ce905c60288fe702d90146066805d02e2257427592b11ace071443f80510375071602e84eb2562359c1c581bb82f601740dd8f9b062e143a0b8cfe702e106ee0bd84930c9647cc93d8f9b021a0b1c30b883482e305c402e80cd03761fbc02841bb80ba0ddc27592b11ace124c21d80cd052e20443258911035a2a9c1508b070ebd05c602e817102c63024503817b102204020b8cfe700ba110c066836b12b505be1638ad281ff38e4216405d80ba408c26b842f0906017407f869d012e1df42c8816f1406401c502416f83c23d546ed8b610c16193c2258b7702f62c6a02ec431085e03fc02e8fe70d3a281a02ec0cd12ba05b4066864300ba24a20b6c0cd12b103fe0bd80fe823b12840bd87bd23e649e43258ed7021a0b9c08e81ba829f39e417d816c819b25ec0d8816f1e42071400489d5105620a40b881430a06071c71881b10012284432a805b2302053c08c8a1901463c8c27780cc838f19540048153000202040e341c592f6071404080530a0600020e2c009036205c432a81c502de3f1a0e3c5a91c12071681f8a108387166441641718362002416e8a3882d744cc66f409182e20cb40b58f25012214e489641b182e20cb40488d391351069e8908b552271067673d866680cf1224033419ba51a37ba02bc4e300ad00de26a803681b3125406c411f8452047a0ccc053162906560298cc680f7014c03d418580a6008a054c42f0151060e31989b682f3014c16a417380a60b620b6c05305a5058e029831282b7014c186415380a60c3a0a8c3f30cc9051e0298c2e8267014c93f412d842e2b82095c0530d45001e0038356824f014c168412380a60b22087c2c1021d047e5fb8758823b19242fe4115832e2c52084c3df0b9d040615389b481972b741f880ca81ff014c67b40cb89de399c3c480ca80a7000c003830700a600e2065c20f041a2b7404e83fd0a4a00345a0837e80a7001c319805300120c2c07f88f5090613440658f9880ff127c03f40ff8632014a059c3230165032e004828d1171014e0038053060e234a029c053000e18cc183830b135a28645148f0312a1014e003863307aa006c27781430196135c18380970ef61df472f8edb02a6028c02984ff0cee052c07f8829054604043548a22820313bc8fa831d071a174207fc00701960c1c49c4053800e014c0658307061626b407f8fe7147903fe080893e8197001c183863312f6032c0b7814309ae40243be8edb02a605440899083000e0c1c0b7830b135a0a6c1fb8844819b05bc20e848f019a0f2407f807910ad040693786431471029619180a481db226c004893e81cf44dc5588b01155d03965588b03226d01965828b2b15e90066614822b1a41001e0018019150e001c001801900ca2a22048c17b0121019600c800300ca00e2047c9370012224a032c0ed0032000c1828953138223ec19480e5150a415403287c9011e3c2407340ed8032000c01c800300320c144e088fb0f8a0c02029cad31fca192c16682c100a641c2073d0f714c102ce1a080a58e6a0ed472f8f17094e12945a74019814a006406940a58032001c54a80a50032240c7f3895a814b00640038a9500320c140b889c904120c9c1fb832d1b310226321832711d2129c66740198112135400c80a50116448c3bd8f1701d9010e06d89388033022418280e5008619b426a8e2f0032256401b8ee5011e02ca072c0e701c903b685b808a81cf0d2456982c124f50296569860b058240c4795927b0f6e117c18b80a481cb198c76b4091865a2e5459f405982f63ff2021c305065a05c4951816b1ffa) (ReplayFast.packedGroup 6 0x264073834d0221043e0878a650025043e0878117905600243f0410f821e045600387dc821f01744314109862e4062073c07501ce0262013c34d004d041603a8162803f14dc00f821101f5040658b825b013103f665c8cb70552329a07dc25d182e0262077c6431ef5026607780031172002404c8cf681df22e400489ad000e2702050c16306ad01fe03f80fe813305fc4d640918ca241d2043c9d305e225d2024c6511fbe3ec48118853003a194483a8677087612545928049070e17bc24a8e5d0a7e13d430f815b0d16350a024c853003a194483a80490012408c49c81430cee024431984ed08761254592838309fe17d451185b50b76045406282e705ca1fb423082e120d2021c350810b0132056c6e28149052a045a024c85308761254592801d0142140c81188d30c66230c33b80ef06321b0c84088951202051481687350dfa397c39584a509a609a489d804911da3d0c45c40ef90a600743289075012218cc276843b092a2c9427f80ef112a0ccc83084c3022a13e40da85f508221ed2077c853003a408c46983190876125459280a10cee234c3198503118647ac48082ef23be37bc301860b02b6134c3458048814319dc81184ed0ca200e43ef80030a1a1a8427a8fb1081a388c2e88a5e813f03343ea404f905200243ef404d901a00243e9401d809a490c21d8495009a408425e801d0a5a13b4027809f0d3e092c1b8409f809e013434a843b092a2e84810404f887612540269021097a007427686810d422aec5eb839502b6085c124823115a22d942d98109177e113c24a80fb0275013600e8653092a18cc21d804d052a06dc040907903060b9c0718201205243ac2b98afd17b9013600e849508760bac329852f0c6613b40ef804d009e408c8dc8c2302f6001c09e8f9b01be10042fb857f173a2a9454e8a73018a254a027c495003a0284077809109da3d2c026865301fa1a84682809f009d03be07780eb026903f62ee829a814318cc21d8495024214bc8d980fc809b0074050804c81fb194c3f691830c2d0286319817b068e0662026d1eb0b5218cc276801d0ca6024424a843b014215f42bd848101fa033c22a8695009903f624a80cf1e95028631984ed03be194c24a843b0076028422a868f01fa12042808e6915922cc45d381db170d03f6050801d20ee03ee07a8f9a814318cc09080fb0076194c31984ed03be14cc298801d0122125421d84810b0606e401284bf09762a8407580df19f6028207dc581019f194c2978400818724340048884813f03e407d904e809b12ec58f80fb01de0fea00ec4950c6613b421d801d0afe15f40db857903be2dd48d6401d809a194c297863305d20b9c8d98f9b0692460c02686530a5e18cc17391b308aa1a5434782a5003a12542768453087614b4048902121d6043c7a583e7013e030c84881de818714b48e4409f89da10ec0c187e500ca3d12026c6530a5e14b404884950c6610ec0268183013e0b9c5d0902121d612047a2839115da14cc298849509da10ec8788ef302a2260c229868d02423d9204fcba10afd013602684ed013e12f4350409f809a14b4882843b092a15fc875863309da115c0ef404d892a10ec31984ed0bba01340ef914d036e027c8758456813f2dec5b2826116b1013602685dd0ca614cc2988091092a13b421d809f204212047a583910242367a04fc24116f62d948c2826717b901362ee8255013e177424a84ed087611544c1804d204212f434f409f812213b43468ba1092a10ec175809f0ca614cc2989021090213347a58391013a3e92048c4ed019d022617682ef114d001e04880c3000e408c48280fd011202448f984a1120103f603a81b101fa221c0039023117a024471784d1020903f604880c38d5e0172048c1b102f60b1406189010186225400380c3204624140a280072486030c6e4848b01fa01d42798671064e190c7f78f3b20aa182c3e487cf0e5a3cfc4618633041210bc181843909a2430c14e86cb012210740bc8195029e0f0c27785d707e903f603a80c3110e001c81188bd01fa140c71784d1116a18cc4d5817b0201030e02e8495000e18cc03a84ed018603f4811850302aa0c5c0a589ab034e0a241a5925882970174276843b00ea140c080834b034e052c4b2415581fa0d44144805d092a001c319807509da030c21d90230a0605540a5891481fb001c81180fd00a601d40bd8071058a05c20cccf9b092a04843de841a82e30a2c0bd807502e2259445e888711760ca40d982f10ed62d4c82e82b1195505c6145817b19d632cc0c982a911562d4c442416799f232cc0c9891481fb01d4029805d000e13b40d491eb02f63e6c08980fd062e0d1c1d592430b5216ac6fb8dc71aaa074c48840fd82f6017424a813d1f36048402984cb01f9001e00380511205047615b8d08819f12540b340078d0201d40b1924302f6033c02e811d0862001c14c85a902e10476340807502c610bc08e86391c22183430988c4830b088c6c2414b805e2e844f3928e819f1254067868100ea052c92191f30b52058c0b8c9011b923822088ccb31a0e08ac60640cf819e1a048a8817100a204420b3c1251ef1052e340805082232254482832b0ff1041608891f281fb2cf417140b984c235c2048c8e52282237203acb47012201d42028003030a23ea048c0511206101403a80510172))) (q (q (ReplayFast.packedGroup 6 0x69404c40d1842e058a065c21702b502d614a8098813702d404c40638bba026200fc8f5001228a2002c005008e00e2002c005007205f401c84e9003e393c0458103013624e451e88d300c64034321818724de02f605e809880c7022c08184e91c9e24e451e88d3201a190c06580630872137427b8187028619c4228926f08661f2404c86cb0bba22fa065d00d09d2393c0bb8186813700247e28894800b007c01c80d301160014021ca3d00122412002c17d0206026c28a804301a2001418b80e1026e3b5204dc51100c5007e00f8039800e00e2009c0130135031e009845a8143004c724409f802620fa03ec013256d01ee009812a80e3004c2ca405d80262e8a02cc0132151015e009867a805f004c771402d80263d3a014c0130ba10096009853e8043004c012401998e242741108018803f06040b64007800e05ec00f829900ea026403d8356800f05ec00f829900ea028400f817b05320d5c15384311846007c040829916d201d40148099192a008424a849f085e2bec00381b705b6083401687a31faa2a148db8bd1013d00b610291a723ae347c40f82ad191100868f9801f8042308c00f402180ea00842f28f59003f007c003898e804301d40b181a1004203cc07592b5005d00860108299003e00b401788a51eb20a6400f80750132266493a8980805b03e414c801f114a017495a898e8043016414c817b005a03ac6dd81350196015c24a802080af05ec07581350196044c03a829900e2007c217829f027a128431c805721ce28145ae8968805b05ec03a8099053201c403e4021803e071400380231145007e03a801f004205ec2508135037a11d408f8bc50e9500860918b95003e031c0de817b00ea047c0d5855d1c1205ec091801f1c8e289401680208247007c0de817b00ea01c408f40cb80ea3d645d78b7c8043032c02e8122803f008407580c7037a05ec03a8099003e01f44a4807515bd048e4048a84803f00843a6817b018e0d4c07580750f12007a063c17b00ea06f40298071018e047e0de80c9153e04160e4810503b607745f641059f9a3512063c01300ea05ec01081bd00a601c40088347013201e40638105027e408c0b340cb837a3724480402182f60d5c0de817b00ea02640918c95020a04fc0108695058a490c2d4851d05b61f9a010c1bd00ea048c010810509de047c73385c1154e032a08fc0750132041409f8193037a048c567411d891e28c2088c10502a503f607e8b96821f2e5c5a182a9170503f65a182b717bd039e675811d196503260e88aeb039a072a00fc34700ea007c04c409f8c22367472c8a4e8123024404f82ab023e31e204fcb3718410246599821d04460aac615404d8e2a0244155804c812336ac61a821b1b1101365998c7a8043008403a8099027e058a010c091009a0084029807502c62d241528e650c0e1a6c2768b7d0575024601080e6804f01d40138098809b008403a8099009a0244013c027100d0246010804d00a601d40488347050e2df40908b670532106a048c075013232245a28ace809b013403a805301220a6444e4091992a01360268075004202641a381630d2e1a3c06480fd01222b7403a809916da027c63b409180ea02641a380c91cce08f4561809115c503f603a8e67164e2ca457140c981fa08f408781110456032461641119b560aa46da410f844a2c7207ecb21055d027e155862081232c9c50e8ac0809b01d40108163009a13b42e0869a809b05d403a805315f60832010c0750bca05ec04c813f0d2a01343f380750bca05ec0268695013243fc09f80530041013602984ad255e465a010d1b30575004608780210386043c0108011013e008408787eb009a20bc008880d0faa39143cf88230efa3b6c088860b012203f2088d1f708a903f6010810f0fd6004441986430faa1e7c3bf87730ef6397c4068e451046122c0c4818b031e196c32c82f10b0a4a8c3f983172136080429d87bb025e0a0c07e404d821e0084406801101223eb4419403199ae32cc10f8c0c8043043c0268021001216643f14021812200248f187e8802300c4087804d02fa14440018189004200440c78129022231ca018c10f0061045612b8ef30131044629e852b0c7a3c3c31d410f821e044403a8099027e06340c4818f0fce1a5408a8289068e19f40968d3b1b1608846f1412d831a062417b41158222043c03a8099027e06240c787e70d2a06340968dad19120aa410c8d2e82230414087c07502ba0262053c0a7125201444fd8003118600244ea8fc509ce001403a8099140a279471d85e50b92269c6c940a7821e230c0a0807501320444503805113f6308c0bf83bb0a2a2ebc2738a05099e10744f989e50b9219b421c80a7080e29944f64111821e01444fd863513be2ebc4f981810a26279403a8099022a280c02889fb1186029c0888a65140a0f8c4f6411580a227ec461800910922752028c10f022a014446141179b6e363c10e8df8822b001c088c1111182044400489d32046008a088cc23021f275400488c28053080c8dd81fa803f0d2c0144013803e045c0098c230229007e08b80071036004c08b9023184621a4321807524de0262009c1170026001c03a80990a6e14a42f39143003e21943ee883d0b92029c621401f821e0d740018497003d004e03a810f00260d7429b852909d6178447f40e780ea) (ReplayFast.packedGroup 6 0x354415482b51bba05bc64e408f9aa22e7c5d08def0012023c01186510126384415b896713a64a3c24d84f8812737bc5cf8ba10ca20b1c3f68ddd09360aa404389fc811f00240668cf7025e2fbc0ec89792196243203bc5a90ad501c607a813a801f001c16e800e80c704644b9400f95a6032c007405f858625fa022c0030176023a010c009000624dc54c893a803b01f402f804a802f025405288c8801b01f400e8125058e043c00680210262005c21d90eb1d65005e03a801d024a005c010812f001a156430580530c7600b40318412804301f400e80710249003603e801d02220494163810f0d1e1a5c01f8053016a008400686990125008600e80b500a6004402291ab0041011600e80170222042c03e8125058e01dc05a810f0d1e1a5c2ac803f00a618ec887843f099a01142e180f2808b02d40978045017a035c1e980ff234d01de03e8071858e03c200bc01700e204ac03b808103f501de0388125002e04ac0f88077093e469a03bc1f12129005e0298011003a031c00b8aad003a0494163855900a618ec30082e680e301c403e801d02220494163811f00a6043c3478697007e004403b80af15f6075a057c43b0126008203bc053003a0044063801680e3049401f80f300e215e40f78eb280e3000c029807d00ea044400e8125058e0284340803f00ee02bc09b807105e204fa057cd451bf2363c61d854f011a16cc09a8df50b7a0bec1d983d5019202ba050d06102e501de01f80f300fa00740888125058e043c34b81f9058e156402980111ade033c17382e316f2389c30080a101c6058403b863b0b760f44010413780fa000c0388090824b0074088807d0fce014c01f91b30c0e1a6c276829f15f614d410a80f300c714bc29380b50b4500860928020803b01f415d80630ab2014c73f86050c761a5c00e8b6f092a04ec84d8c8a809723540258a2a8127024c0a980f2826b00d42a683df1ced035602888d6809b014406a404b801201f4001813f029224ea021cab100860a24114821b1c1a368403e804d1c3e04d40258d69028d04d61148e0d00a60a240268e1f00fa086c6d081370a4e48a46f182ad1bf1010e5588289026a3104029807d009a311402181370a4e48a461b82ad1875010e03e804b1ad2010a0a9c09d1ca90536317861f003a00920a4cbb7146502460488974828f378c1598ca28287172470640efa08e03ba08ad007179901ce1e28421063e0314039815f0ea211ac3c0402fa1023f4c0f185ef005d02be10f80ae819f014c06740fba2060452013c02701f504f65d786828253001c34140d1900e03ca04fc011013d0246066889e809b03440488155001a014c0b1807d02921a540a192270099024609e85c70252014c0b1807d0292159c0a18090827f23540668a32827b05540068cd50252014c0b1814900fa04fc114813c827f052c03e413d986e0aac5fe413598520874621412982521a54068412982aa00346a7805302c61c52059c69b1f8213b40b340518d020142039ce5f0ef61c043ae919908ba2732016c07d00ba02cc0048efd12e5003e250802d00a601d404281530c36189434b868f026a3f9432584a100a6003c094813a801f00fc0298075016e01cc2e18aad05d235bc19a800f1cd104d67f2864b00a63b5c094d1b3002e2ab41734085859e021409d40b781ea03a4079402d805a02da078c16b19d500b601f805300ea128405a864b212200b421d81470d322bec025816f01e625f42fc921c805b01d425090911fca167c17d864b007e03c42cf864b0942014c008815302de186c312869712fa11842d8802c81e3000c24084b1097613f40588bc701e22cea031c28700f9017644280a5113d00fe088813d026a01d4031813f007e0124002403f80fa1a5415d80530fce46cc297864d1ea605340cb810d01fa004457d8129007e104c0ab901d07a61a4402e810a82af475c102803a829b0aec09880e68037002400d8a268177029446840b38006243c05289748163000c08e80a500722504211894a814b05d419b81530162012403e80b30636002447a80a5011502ce058833702a601240ba800921022b4c2508fe50c16188c0f18b770276044c3d788f481630024482833702ae0cd40ba8145063602cc2338b530e5a0a747d380b1029a46845d684af090102260a2831b25321cd405d86fc80e30024044402d89fe166c8758071005a0f3c1c94175800600e2090c68102a502961778f1c80430484010407d80a6029a028c07502a5010e61b8bfd05663112002c00700a2234c021807d12723f9c002407d80a2234c066800480a3010c027800506420144052800900fa225471784cf09a24ac447a40a58012010c1908005120202940048043000a0c840288175120102967b5890280a300140288009008602948f18900814b010c002817700120cfc05282dd112905de028800905da22942508ad32122182c0898f110f5e240c8f588f482eb18cc47a84d12085026623b809880eb01d404c4171833a02620b6c1a30131059e10b8b7c82c7085c573415d9e8602620add0ef0131055610b878282a3338c04c414f842e465a0a5c2171b59052610b8bd08287085c731413f8ba6026209ec251013104de10b81ae826b092c04c412d849e0262095c2490131048e11b8098823f08c404c4103833e0262079c259013103ae2ec809881c3)) (q (ReplayFast.packedGroup 6 0x11cc017803d0066013433b804900f6001c89780a6805f00e48d8877d1e123b6c3bd872b0282013c002802f009a141c744926b020e019c089860b053a05e40534045800a002c01f8053008900a6002800b005200fc02285eb00a703040628f6f008500a62f58029007200d424480050016002444a850b0ef6397c85d80c1018a3dbc4764029807200d42448005001610740148f130182011400488952176397c3bd8097240a007c024804c808b00e401a8489000a002c020803f0dd646c200dc8e500120112003c0070035007e003801e809f001c0274051800e0472026c00701a5012e003903e808b001c50c4043800e288a020c00711a500fe0038938803b13b4312801c807b001c04540159712002e27f8001002a19445f1884b098201840054035815600d201dc4a1005d0086292863101d603840b6802106f602d403b4035800e2842019c1150f3d00c6003803a805b001c0474029800e047400488dd11da108c01c4027801223b2011c00722f6288c28283b9018a05643bd400380060402010c00301f50076001869e8033000c02b80291f7d00060018000802f000c0b8843c802b000c5cf40118006381a007c0030285003667b80038006014c26280048007003c001800d00e204440088075004e01f444582ef1f2e0124076401180a60034038807500fa000c0138045091602a444580ef01da078417781091e39003603880750006011400c807d014a03540068641003a025c3d7877b0efa044c72f85912176031409d88cd093e05740318016801b01c403a80a50006009c03e80d5008a122c02488d91fde1ecc5a8858509a61dec465922d02ba444c058400380e201d403e805300060024008800d004624dc0a0912f144e0124088400d80220034004807100ea01f402980510f3e1df42c88fbb005a24d405f84ed0042044c00a402d802201f43cf877d0b223eec006805b0222122c82d811300a613b400ad09b03bd0046038800900ea000c025893b146601347f38049148100360088071001900460088071007e006400a8df917da363c6a281050b66153c43a870f00a21e6c2e54011801201c403a801900fa014c001800d020a00b400889790226021a016c0b50409009e44b80a511a9006600c802d025e01c4013803d00fa014c04d809f021a03c2016c027003201f4074915e804f006400a8053025a04cc8728117003204b402990e50266058c013807d057200cc016805300324394099812d02c6001c03e8c870062052a019c07d003204b402990e50266058c01382b9055a001c6518de3006301ac0868843016500b603e8019025a014c872813302c6009c15c82ad000e005410e8c7d1b1601ac02f92210009006600c801500a630a40188133008230cc1308c1d03d24634622802d00b900c600c8c3b00fa306c15a8bfd005b04bc6064027802a369470f821d1b990066013802d0146005400c8065043e03d46594019804e006401680a3002a00fc07980df18c609fc70e8ac704ee35e2013c019005a028c00a8da1007e019407a8030803300b405180150b8e034400c80df01f2009c6908c531b36153c3ab83dd0a421b943cd8ab31b462b1c6b081c11b1d009e01680150146171c068801901f202dc01383dd19fd009e046802d002a028c2e380d101be009c01986e50f3600d409086a4806b312c13f82771ab62b1c6894033805a005405185c7003202dc0568033196500b6007809500d216cc01a808d0082014c04881ad0a823a040518133008601d4016808480d3028c0998041008600d409780530122463401f807d1c3e024c6514035812a04cc02980a30082010c01f80911d0206b42a080691a0e33f42d9803507be06fa034c095026601040298091035a02642918abd00d1026604880a302660104021807500fa014c09780110109025600a8053008202448c68da50266028c03e8cd7025e31f4049c2b901090246099801503d202446c28d6104d6314c06e8cd6812304cc0f480911ad609dc62b80dd19b5010e029814f0085024613081e904ca313c06e8cc0805b0104029918d005a04bc048803507be39d42e6409180fa386415c8ca0810b00540298db71b1e086c01f80f3008202140d6852304c22af46b8408583d202e202ec07d166a2ff2021c0150086372c0c28c32802b001404880850bf2005402e80931569017604a8053022202142fc85c30cee13fc04e8b4101221314049805c812b01c40488123023e147202ec00f00e201d403e80c300ba02940a08979225e25ca049c0710246047c08d4091801e01c4091800c811f00e406688d2810b044433b91d880e3001c0654063919623544b886408023023c007808f00c600b424a8085050e004422986970221004624a813b1f3600442b2844d1cfe1a540a6901500e203a407b80d901ca0f2c04c402d811e018c24a807d005a064415d406380fa0024025809305e2018a016c009011e01f40018113005a1f9c07e80930876021c4bc80e7025e0754064408780120bc4043848b0122416c486409380fa000c004804b05e2021c3c28972805b023c03e80091d020b2c0888d0100be012c0508de105e20ab4016408f801237bc04980a7011e025470882b9193a0b2c704819b12f207945f7812f19ed025604282cf092a396c0fe408f812637bc0538d51056a023c64e4093814e12846f78ad3010a) (ReplayFast.packedGroup 5 0xf001a00e40008005000e3b3c01e848b0006006c2698677009e40243bd87871cbe1d6c39e86bf0bd600440058f07228a40b4024846b0182029c83582a30012016403f9299004100460b48004800f003c001801b001a00e42698001009e001400880a7000e01cc301800905de00ec01e4007801a001a008c005002205a40054011801e0c5c001801b001a00e4269814501121bf418b800f0006006c006803909a60004002863315e2007c01e8487012e3ee43be80310b22020405a8103024e056a007c00500023dc400680390082000c00d800109a600b40058005001e00f43cf877d0b223b6c3bd8e5f0916050433b804f062e14ec06091d90092007c4a88fbb0046029c2f785f1054601fc0108024801f001433b801d1d9e128400c801e801b3f8c000c0050002002c00a92530002001e0058005000e0052000c04d009e00140078017002600f4000804108b205f401c848b240a1dec3288ed10e561af414e866b028a0c6c17e4001800a013c0078017002600f40268003003605043378027003e04f401c8001001a2bfc01b80f707ba0042009c64722ee004c7a940278cde18342438129005600e200bc00f002e013200cc041008e00e40a08317090600bc0114017800a005c0208019007a011c323915100723d4c036801e8033005c001801b00324ad45328055027a10740048035003e0e140379295009500660208317006600e200bc317002e00f422c817d0072484c3bd8e5f0e5605141e640178006006c00280470c8e454401c8f53003e182c3d7883b0226405401a400f809a000c00d8005014e006400b90fb007a011c250800e802f000c00c80a7009a006c00280410282019c00f8495004e00f4023800f8b6e0034000800f01d2020c07a8079002d009e307813d200a00e200cc00503c20422001cf590005002e06d803e8013009c02140038006001e0418000800700e40028035001612240038009112a006401e8029003e012402692130ef61cac0014029800a002c0038009112a006401e8039006a122404b877b0efe1e1c72f872b0ee61cf418d8f0700063894236804d014e00a40188dc902c900a694c8150803300e401a8489005200643bd40298072001404b9205003e04e40264019800a002c0038009112a00e401a8489009e1cac2508003009a19dc7e990850c36188c327801880070c6c0a287b10cde0a2478082ff0b8e087410380bd0005001e0228041007200d42448005001600fc8d8877b0eb600a4003804300a21022003c041000a17bc2f883c9085600e48d8877b1cbe05041ea804f000a0c9485d80c1082a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26616 : (runProg 6 (evenMask 217) (s26616,get4 s26616 0) p26616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h56 h64 h72 h76 h78 h87 h91 h92 h93 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s26616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4353 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1039 u92 92),Z5646,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2000,(R Z6919 u16 16),Z2000,Z2000⟩,⟨(R u113 Z2921 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z4731,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u23 Z1166 23),Z5860,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z7228 u92 92),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3158⟩,⟨⟨(R u72 Z402 72),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z6194 u92 92),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3464⟩,⟨⟨(R u72 Z823 72),(R (R Z5393 u56 56) u120 120),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1782,Z6520,Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z7574,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,Z5769,Z1102,Z1102⟩,⟨Z2051,Z6960,Z2051,Z2051⟩,Z2979⟩,⟨⟨Z244,(R Z5079 u78 78),Z244,Z244⟩,⟨(R u91 Z1283 91),Z5972,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z7277 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u76 Z489 76),Z5221,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u23 Z1581 23),Z6294,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2505 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3560⟩,⟨⟨Z922,Z5417,Z922,Z922⟩,⟨Z1859,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1859,Z1859⟩,⟨(R Z2675 u120 120),(R (R Z7629 u64 64) u128 128),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4642,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,Z5787,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2999⟩,⟨⟨Z300,(R Z5122 u78 78),Z300,Z300⟩,⟨Z1340,Z6042,Z1340,Z1340⟩,⟨(R u109 Z2322 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u45 Z622 45),(R (R Z5281 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6346 u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2522,(R Z7449 u92 92),Z2522,Z2522⟩,Z3633⟩,⟨⟨Z991,(R (R Z5499 u56 56) u120 120),Z991,Z991⟩,⟨Z1889,Z6656,Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4694 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1149 23),(R (R Z5828 u56 56) u120 120),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2214 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u72 Z386 72),(R Z5163 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1404 91),Z6126,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u45 Z2338 45),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3375⟩,⟨⟨Z753,Z5311,Z753,Z753⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6440,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3691⟩,⟨⟨Z1007,Z5624,Z1007,Z1007⟩,⟨Z1964,(R Z6715 u16 16),Z1964,Z1964⟩,⟨(R Z2782 u120 120),(R (R Z7726 u64 64) u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R (R Z4176 u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4366,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z5651,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z2021,(R Z6927 u16 16),Z2021,Z2021⟩,⟨Z2942,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z194,(R Z5060 u78 78),Z194,Z194⟩,⟨Z1201,(R (R Z5865 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u43 Z2247 43),(R Z7238 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u1 Z420 1),(R Z5191 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1560,Z6222,Z1560,Z1560⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5403,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6542 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u56 56),Z7584,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4574 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R (R Z5775 u56 56) u120 120),Z1111,Z1111⟩,⟨Z2076,(R (R Z6970 u64 64) u128 128),Z2076,Z2076⟩,Z2986⟩,⟨⟨(R Z268 u8 8),(R Z5086 u78 78),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1309,(R Z5990 u92 92),Z1309,Z1309⟩,⟨(R u45 Z2309 45),(R Z7294 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z5243 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1588 29),Z6304,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2509 113),Z7428,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3586⟩,⟨⟨Z931,Z5440,Z931,Z931⟩,⟨Z1869,Z6616,Z1869,Z1869⟩,⟨(R Z2679 u120 120),(R Z7634 u30 30),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4648,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1135,(R (R Z5798 u56 56) u120 120),Z1135,Z1135⟩,⟨Z2177,(R Z7073 u30 30),Z2177,Z2177⟩,(R u107 Z3033 107)⟩,⟨⟨(R u72 Z331 72),(R Z5148 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1350,Z6056,Z1350,Z1350⟩,⟨(R u109 Z2326 109),(R (R Z7323 u16 16) u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3321⟩,⟨⟨(R u109 Z659 109),Z5291,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1654,(R Z6362 u92 92),Z1654,Z1654⟩,⟨(R u49 Z2526 49),(R Z7455 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3641⟩,⟨⟨Z995,(R (R Z5504 u56 56) u120 120),Z995,Z995⟩,⟨(R u109 Z1918 109),Z6674,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,Z7683,Z2754,Z2754⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4708,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u23 Z1153 23),(R (R Z5833 u56 56) u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2222 43),(R (R Z7179 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u72 Z390 72),(R Z5170 u78 78),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R u91 (R Z1411 u75 75) 91) u92 92),(R Z6136 u30 30),(R (R u91 (R Z1411 u75 75) 91) u92 92),(R (R u91 (R Z1411 u75 75) 91) u92 92)⟩,⟨(R u109 Z2358 109),(R (R Z7360 u16 16) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3415⟩,⟨⟨(R Z773 u75 75),Z5347,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1755,(R Z6456 u92 92),Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7507,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩,⟨⟨Z1018,Z5630,Z1018,Z1018⟩,⟨Z1981,(R (R Z6805 u64 64) u128 128),Z1981,Z1981⟩,⟨(R Z2786 u120 120),(R (R Z7736 u30 30) u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4444,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1091 u87 87),(R (R Z5757 u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2041,Z6934,Z2041,Z2041⟩,⟨Z2962,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z221 65),(R Z5067 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5869 u56 56) u120 120),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u107 Z2270 107),(R (R Z7247 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3193⟩,⟨⟨(R Z455 u75 75),(R (R Z5204 u56 56) u120 120),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z6244 u16 16),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2484 u128 128),Z7406,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3498⟩,⟨⟨Z883,Z5409,Z883,Z883⟩,⟨(R u107 Z1830 107),(R Z6554 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2654 u56 56),(R Z7597 u30 30),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4584,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1123,(R (R Z5779 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u72 Z2088 72),Z6978,(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2990⟩,⟨⟨Z272,(R Z5094 u78 78),Z272,Z272⟩,⟨Z1316,Z6010,Z1316,Z1316⟩,⟨(R u109 Z2313 109),(R Z7303 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3237⟩,⟨⟨(R u76 Z604 76),Z5268,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1608,Z6320,Z1608,Z1608⟩,⟨(R u113 Z2513 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3596⟩,⟨⟨Z936,(R (R Z5477 u56 56) u120 120),Z936,Z936⟩,⟨Z1877,Z6634,Z1877,Z1877⟩,⟨(R u49 Z2686 49),(R Z7646 u92 92),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3863⟩⟩,⟨⟨⟨Z87,Z4666,Z87,Z87⟩,⟨Z1139,Z5809,Z1139,Z1139⟩,⟨Z2202,(R Z7098 u30 30),Z2202,Z2202⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z344,(R Z5152 u78 78),Z344,Z344⟩,⟨(R Z1354 u92 92),(R (R Z6100 u64 64) u128 128),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2330 45),(R Z7327 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3326⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5301,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1673 u92 92) u128 128),Z6372,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2530 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3656⟩,⟨⟨Z999,Z5611,Z999,Z999⟩,⟨(R u109 Z1936 109),Z6692,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2768,(R Z7695 u92 92),Z2768,Z2768⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4712 u56 56) u120 120),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u23 Z1157 23),(R (R Z5839 u56 56) u120 120),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2227 107),(R Z7192 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u72 Z394 72),(R Z5176 u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1428,Z6148,Z1428,Z1428⟩,⟨(R Z2381 u78 78),(R (R Z7366 u16 16) u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3451⟩,⟨⟨(R u76 Z809 76),Z5373,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1771,Z6468,Z1771,Z1771⟩,⟨(R u49 Z2579 49),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3733⟩,⟨⟨Z1025,Z5638,Z1025,Z1025⟩,⟨Z1987,(R (R Z6862 u64 64) u128 128),Z1987,Z1987⟩,⟨Z2830,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2830,Z2830⟩,(R (R Z4240 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4455 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R (R Z5764 u56 56) u120 120),Z1096,Z1096⟩,⟨Z2047,Z6942,Z2047,Z2047⟩,⟨Z2972,(R (R Z7832 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z231 65),(R Z5071 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u72 Z1244 72),Z5956,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2274 107),(R Z7257 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3204⟩,⟨⟨Z478,Z5216,Z478,Z478⟩,⟨(R u29 (R u23 Z1574 23) 29),(R Z6284 u16 16),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u49 Z2492 49),(R Z7413 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3547⟩,⟨⟨Z906,(R (R Z5413 u56 56) u120 120),Z906,Z906⟩,⟨Z1850,(R Z6570 u30 30),Z1850,Z1850⟩,⟨Z2668,(R (R Z7611 u64 64) u128 128),Z2668,Z2668⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,(R (R Z5783 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6997 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2995⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1323,Z6020,Z1323,Z1323⟩,⟨(R u109 Z2317 109),(R (R Z7310 u16 16) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3255⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u92 92),(R (R Z5273 u56 56) u120 120),(R (R u76 (R Z614 u75 75) 76) u92 92),(R (R u76 (R Z614 u75 75) 76) u92 92)⟩,⟨Z1630,Z6334,Z1630,Z1630⟩,⟨(R u113 Z2517 113),Z7442,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩,⟨⟨(R u91 Z982 91),Z5494,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1884,Z6646,Z1884,Z1884⟩,⟨(R u113 Z2714 113),(R Z7652 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4675,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1144,Z5815,Z1144,Z1144⟩,⟨Z2206,(R Z7119 u30 30),Z2206,Z2206⟩,(R Z3073 u64 64)⟩,⟨⟨(R u72 Z382 72),(R Z5156 u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1359 u92 92),Z6112,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2334 45),(R Z7339 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩,⟨⟨(R Z746 u16 16),(R (R Z5307 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6400 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3677⟩,⟨⟨Z1003,Z5615,Z1003,Z1003⟩,⟨Z1955,Z6702,Z1955,Z1955⟩,⟨Z2778,(R Z7702 u30 30),Z2778,Z2778⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4726,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u23 Z1161 23),Z5856,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2233 107),Z7215,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u72 Z398 72),(R Z5181 u78 78),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R (R u29 Z1487 29) u30 30),Z6160,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3456⟩,⟨⟨Z813,Z5379,Z813,Z813⟩,⟨Z1778,Z6484,Z1778,Z1778⟩,⟨(R u113 Z2605 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩,⟨⟨Z1034,Z5642,Z1034,Z1034⟩,⟨Z1992,Z6905,Z1992,Z1992⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(R (R Z4298 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4355 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1040 u92 92),(R (R Z5647 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2006,(R Z6920 u16 16),Z2006,Z2006⟩,⟨(R u113 Z2924 113),(R Z7776 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z4732,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u23 Z1167 23),Z5862,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2243 43),(R Z7229 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u72 Z403 72),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u29 Z1492 29),Z6206,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨Z2435,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2435,Z2435⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5396,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R (R Z6532 u64 64) u128 128),Z1784,Z1784⟩,⟨Z2626,Z7576,Z2626,Z2626⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z5770 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2054,(R Z6961 u92 92),Z2054,Z2054⟩,Z2983⟩,⟨⟨Z247,(R Z5083 u78 78),Z247,Z247⟩,⟨(R u91 Z1284 91),Z5976,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u45 Z2299 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3209⟩,⟨⟨(R u76 Z499 76),Z5237,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1582,Z6296,Z1582,Z1582⟩,⟨(R u113 Z2506 113),Z7423,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3561⟩,⟨⟨Z926,Z5437,Z926,Z926⟩,⟨Z1861,Z6604,Z1861,Z1861⟩,⟨(R Z2676 u120 120),(R (R Z7631 u64 64) u128 128),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1132,Z5788,Z1132,Z1132⟩,⟨Z2155,(R (R Z7033 u64 64) u128 128),Z2155,Z2155⟩,(R u43 Z3005 43)⟩,⟨⟨(R u23 Z314 23),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1341,Z6044,Z1341,Z1341⟩,⟨(R u109 Z2323 109),(R Z7320 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3263⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5282,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6348 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7451 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3635⟩,⟨⟨Z992,Z5500,Z992,Z992⟩,⟨Z1890,Z6664,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4696 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1150 23),Z5829,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u43 Z2216 43),(R (R Z7169 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u72 Z387 72),(R Z5164 u78 78),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R (R u91 (R Z1407 u75 75) 91) u92 92),(R Z6130 u92 92),(R (R u91 (R Z1407 u75 75) 91) u92 92),(R (R u91 (R Z1407 u75 75) 91) u92 92)⟩,⟨(R u45 Z2339 45),(R (R Z7354 u16 16) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3378⟩,⟨⟨Z758,Z5312,Z758,Z758⟩,⟨Z1731,(R (R Z6446 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z7502 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3694⟩,⟨⟨Z1008,Z5627,Z1008,Z1008⟩,⟨Z1965,(R Z6766 u16 16),Z1965,Z1965⟩,⟨(R Z2783 u120 120),(R (R Z7729 u64 64) u128 128),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4368,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),Z5652,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z2025,(R Z6928 u16 16),Z2025,Z2025⟩,⟨Z2946,(R Z7792 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z195 1),(R Z5063 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1202 23),Z5866,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u43 Z2248 43),(R Z7239 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u65 Z437 65),Z5195,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1563,Z6226,Z1563,Z1563⟩,⟨(R (R Z2460 u16 16) u64 64),Z7399,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5404 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z6546 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2651 u56 56),(R (R Z7587 u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4576 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5776,Z1114,Z1114⟩,⟨(R u72 Z2079 72),Z6971,(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2987⟩,⟨⟨(R Z269 u8 8),(R Z5087 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1310,(R Z5992 u92 92),Z1310,Z1310⟩,⟨(R u45 Z2310 45),(R (R Z7297 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u43 Z525 43),Z5244,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u23 Z1592 23),Z6306,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2510 113),Z7429,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3589⟩,⟨⟨Z932,Z5442,Z932,Z932⟩,⟨Z1870,Z6620,Z1870,Z1870⟩,⟨(R Z2680 u120 120),Z7639,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1136,Z5802,Z1136,Z1136⟩,⟨Z2178,(R (R Z7081 u64 64) u128 128),Z2178,Z2178⟩,(R u107 (R u91 Z3035 91) 107)⟩,⟨⟨(R u72 Z333 72),(R Z5149 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1351,Z6070,Z1351,Z1351⟩,⟨(R u109 Z2327 109),(R Z7324 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3323⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5294 u56 56) u120 120),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1659,(R Z6364 u92 92),Z1659,Z1659⟩,⟨(R u49 Z2527 49),(R Z7457 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3652⟩,⟨⟨Z996,(R (R Z5505 u56 56) u120 120),Z996,Z996⟩,⟨(R u109 Z1924 109),Z6682,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2756 u56 56),(R (R Z7684 u64 64) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3883⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4709 u56 56) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1154 23),(R (R Z5834 u56 56) u120 120),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2223 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3105⟩,⟨⟨(R u72 Z391 72),(R Z5171 u78 78),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 (R Z1412 u75 75) 91),Z6140,(R u91 (R Z1412 u75 75) 91),(R u91 (R Z1412 u75 75) 91)⟩,⟨(R u109 Z2360 109),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3417⟩,⟨⟨(R Z775 u75 75),(R (R Z5348 u56 56) u120 120),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1756,(R Z6460 u30 30),Z1756,Z1756⟩,⟨Z2574,(R (R Z7511 u64 64) u128 128),Z2574,Z2574⟩,Z3712⟩,⟨⟨Z1019,Z5631,Z1019,Z1019⟩,⟨Z1982,(R (R Z6828 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2787,(R (R Z7737 u30 30) u92 92),Z2787,Z2787⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4450,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1093 u93 93),Z5760,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2043,Z6935,Z2043,Z2043⟩,⟨Z2965,(R (R Z7817 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),(R Z5068 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1238,(R (R Z5870 u56 56) u120 120),Z1238,Z1238⟩,⟨(R u107 Z2271 107),(R Z7253 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3201⟩,⟨⟨Z459,Z5206,Z459,Z459⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z6248 u16 16),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2485 u128 128),(R (R Z7410 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3531⟩,⟨⟨Z894,Z5410,Z894,Z894⟩,⟨Z1833,(R Z6556 u92 92),Z1833,Z1833⟩,⟨Z2662,(R Z7601 u30 30),Z2662,Z2662⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4586,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,Z5780,Z1124,Z1124⟩,⟨(R u72 Z2090 72),(R (R Z6981 u64 64) u128 128),(R u72 Z2090 72),(R u72 Z2090 72)⟩,Z2991⟩,⟨⟨(R Z273 u8 8),(R Z5095 u78 78),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1317,Z6012,Z1317,Z1317⟩,⟨(R u109 Z2314 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3248⟩,⟨⟨(R u76 Z609 76),Z5269,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u91 Z1617 91),Z6322,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2514 113),(R Z7434 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3613⟩,⟨⟨(R Z960 u27 27),Z5482,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1879,Z6636,Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z7647 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3866⟩⟩,⟨⟨⟨Z88,Z4668,Z88,Z88⟩,⟨Z1140,(R (R Z5811 u56 56) u120 120),Z1140,Z1140⟩,⟨Z2203,(R (R Z7106 u64 64) u128 128),Z2203,Z2203⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1355 u92 92),Z6102,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2331 45),(R Z7328 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3328⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5303 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1674 u92 92) u128 128),Z6388,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3665⟩,⟨⟨Z1000,Z5612,Z1000,Z1000⟩,⟨Z1939,Z6694,Z1939,Z1939⟩,⟨Z2769,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2769,Z2769⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R (R Z4716 u56 56) u120 120),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u23 Z1158 23),(R (R Z5843 u56 56) u120 120),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2228 107),(R Z7193 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u72 Z395 72),(R Z5178 u78 78),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1431,Z6152,Z1431,Z1431⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7367 u16 16) u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3452⟩,⟨⟨(R u76 Z810 76),Z5376,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1772,Z6472,Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R Z7531 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩,⟨⟨Z1027,(R (R Z5639 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1988,(R (R Z6877 u64 64) u128 128),Z1988,Z1988⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7748 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4456 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,Z5765,Z1098,Z1098⟩,⟨Z2048,(R (R Z6945 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2973,Z7844,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z232 65),(R Z5072 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5958,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7263 u30 30),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z480 u12 12),Z5217,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1575 29),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2495 49),(R Z7414 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3553⟩,⟨⟨Z907,(R (R Z5414 u56 56) u120 120),Z907,Z907⟩,⟨Z1853,(R Z6590 u30 30),Z1853,Z1853⟩,⟨Z2669,(R (R Z7622 u64 64) u128 128),Z2669,Z2669⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4624,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R (R Z5784 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2996⟩,⟨⟨(R u72 Z286 72),(R Z5099 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1327,Z6022,Z1327,Z1327⟩,⟨(R u109 Z2319 109),(R (R Z7311 u16 16) u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z5274,(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6336,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2518 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3618⟩,⟨⟨(R Z985 u87 87),(R (R Z5495 u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1885,(R (R Z6649 u64 64) u128 128),Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R Z7656 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4678 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1145,(R (R Z5819 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u43 Z2210 43),(R (R Z7128 u30 30) u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u72 Z383 72),(R Z5157 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1397 91),Z6116,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u45 Z2335 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3357⟩,⟨⟨(R Z747 u16 16),(R (R Z5308 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6404,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩,⟨⟨Z1004,Z5616,Z1004,Z1004⟩,⟨Z1956,(R (R Z6706 u64 64) u128 128),Z1956,Z1956⟩,⟨Z2779,(R Z7703 u30 30),Z2779,Z2779⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4727,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1162 23),(R (R Z5857 u56 56) u120 120),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2235 107),Z7223,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u72 Z399 72),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z6166 u64 64) u128 128),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7379 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3458⟩,⟨⟨(R u76 (R u72 Z820 72) 76),Z5380,(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1779,(R (R Z6492 u64 64) u128 128),Z1779,Z1779⟩,⟨(R u113 Z2613 113),Z7567,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩,⟨⟨(R Z1036 u92 92),(R (R Z5643 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1993,Z6913,Z1993,Z1993⟩,⟨(R Z2839 u87 87),(R (R (R Z7768 u64 64) u92 92) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z4305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4356 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1041 u92 92),(R (R Z5648 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2017,(R (R Z6923 u16 16) u30 30),Z2017,Z2017⟩,⟨(R u113 Z2928 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z186 72),(R Z5057 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u23 Z1168 23),(R (R Z5863 u56 56) u120 120),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2244 43),Z7234,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u72 Z405 72),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1556,Z6214,Z1556,Z1556⟩,⟨(R Z2457 u16 16),(R Z7393 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5399 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R (R Z6534 u30 30) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R (R Z7577 u64 64) u128 128),Z2628,Z2628⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,Z5772,Z1107,Z1107⟩,⟨Z2060,(R Z6962 u30 30),Z2060,Z2060⟩,Z2984⟩,⟨⟨Z255,(R (R (R Z5084 u56 56) u78 78) u120 120),Z255,Z255⟩,⟨(R Z1305 u93 93),Z5980,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 Z2300 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u76 Z500 76),Z5238,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z6300,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u113 Z2507 113),(R Z7424 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3581⟩,⟨⟨Z927,Z5438,Z927,Z927⟩,⟨Z1866,Z6608,Z1866,Z1866⟩,⟨(R Z2677 u120 120),(R (R Z7632 u64 64) u128 128),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4646,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1133,(R (R Z5792 u56 56) u120 120),Z1133,Z1133⟩,⟨Z2175,(R (R Z7036 u64 64) u128 128),Z2175,Z2175⟩,(R u107 Z3028 107)⟩,⟨⟨(R u23 Z320 23),(R Z5124 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1342,Z6048,Z1342,Z1342⟩,⟨(R u109 Z2324 109),(R Z7321 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5288 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6352,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3637⟩,⟨⟨Z993,Z5502,Z993,Z993⟩,⟨(R u45 Z1892 45),(R (R Z6670 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,Z7680,Z2731,Z2731⟩,Z3880⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4704,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u23 Z1151 23),Z5831,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2218 43),(R Z7175 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u72 Z388 72),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R u91 (R Z1409 u75 75) 91) u92 92),(R Z6132 u92 92),(R (R u91 (R Z1409 u75 75) 91) u92 92),(R (R u91 (R Z1409 u75 75) 91) u92 92)⟩,⟨(R u109 Z2356 109),(R (R Z7357 u16 16) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3380⟩,⟨⟨Z764,(R (R Z5323 u56 56) u120 120),Z764,Z764⟩,⟨Z1742,(R (R Z6448 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R Z7503 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3707⟩,⟨⟨Z1009,(R (R Z5628 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1967,(R Z6775 u16 16),Z1967,Z1967⟩,⟨(R Z2784 u120 120),(R (R Z7732 u64 64) u128 128),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4430,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5755,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2028,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2028,Z2028⟩,⟨Z2958,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z200 1),(R Z5064 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1203 23),Z5867,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2250 43),Z7244,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3189⟩,⟨⟨(R u65 Z440 65),Z5198,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z6230 u64 64) u128 128),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R Z2482 u128 128),(R Z7401 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5406,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R Z6550 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,(R Z7593 u92 92),Z2652,Z2652⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4578,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1119 u30 30),Z5777,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u72 Z2082 72),(R Z6972 u92 92),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2988⟩,⟨⟨(R Z270 u8 8),(R Z5089 u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1311,(R Z5996 u30 30),Z1311,Z1311⟩,⟨(R u45 Z2311 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u43 Z530 43),Z5245,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1604 91),(R Z6310 u92 92),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u113 Z2511 113),Z7430,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩,⟨⟨Z933,(R (R Z5469 u56 56) u120 120),Z933,Z933⟩,⟨Z1875,(R (R Z6628 u64 64) u128 128),Z1875,Z1875⟩,⟨Z2681,(R (R Z7642 u64 64) u128 128),Z2681,Z2681⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,(R (R Z5803 u56 56) u120 120),Z1137,Z1137⟩,⟨Z2198,(R Z7086 u30 30),Z2198,Z2198⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u72 Z335 72),(R Z5150 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1352,Z6072,Z1352,Z1352⟩,⟨(R u109 Z2328 109),(R Z7325 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3324⟩,⟨⟨Z676,(R (R Z5299 u56 56) u120 120),Z676,Z676⟩,⟨Z1665,(R Z6366 u30 30),Z1665,Z1665⟩,⟨(R u49 Z2528 49),(R Z7458 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3653⟩,⟨⟨Z997,Z5608,Z997,Z997⟩,⟨(R u109 Z1925 109),(R (R Z6686 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2757 u56 56),(R (R Z7687 u64 64) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3884⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4710 u56 56) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u23 Z1155 23),Z5836,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2224 43),Z7190,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u72 Z392 72),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1424,Z6142,Z1424,Z1424⟩,⟨(R u109 Z2361 109),(R (R Z7362 u16 16) u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3418⟩,⟨⟨(R Z776 u75 75),Z5350,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1768,Z6464,Z1768,Z1768⟩,⟨Z2575,(R Z7525 u92 92),Z2575,Z2575⟩,Z3713⟩,⟨⟨Z1021,(R (R Z5634 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1983,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1983,Z1983⟩,⟨(R u23 Z2807 23),(R (R Z7738 u30 30) u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5762,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2044,(R Z6936 u92 92),Z2044,Z2044⟩,⟨Z2970,Z7818,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u72 Z1239 72),(R (R Z5871 u56 56) u120 120),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7255 u92 92),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3202⟩,⟨⟨Z466,Z5207,Z466,Z466⟩,⟨(R Z1571 u78 78),(R Z6264 u16 16),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R Z2486 u128 128),Z7411,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3540⟩,⟨⟨Z904,Z5411,Z904,Z904⟩,⟨Z1837,(R Z6562 u92 92),Z1837,Z1837⟩,⟨Z2663,(R Z7602 u30 30),Z2663,Z2663⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,Z5781,Z1125,Z1125⟩,⟨(R u72 Z2093 72),Z6988,(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2993⟩,⟨⟨(R u72 Z276 72),(R Z5096 u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1321,Z6016,Z1321,Z1321⟩,⟨(R u109 Z2315 109),(R Z7307 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3250⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z5271,(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,⟨(R (R Z1622 u87 87) u93 93),Z6330,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),(R Z7435 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩,⟨⟨(R u91 Z970 91),Z5485,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1880,Z6642,Z1880,Z1880⟩,⟨(R u113 Z2708 113),(R Z7648 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4672,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,(R (R Z5812 u56 56) u120 120),Z1142,Z1142⟩,⟨Z2204,(R Z7109 u30 30),Z2204,Z2204⟩,Z3052⟩,⟨⟨(R u72 Z380 72),(R Z5154 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1356 u92 92),(R Z6108 u16 16),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2332 45),(R Z7330 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3351⟩,⟨⟨(R Z696 u30 30),Z5304,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1676 u92 92) u128 128),Z6394,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3671⟩,⟨⟨Z1001,(R (R Z5613 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1943,(R (R Z6698 u64 64) u128 128),Z1943,Z1943⟩,⟨Z2770,(R Z7697 u30 30),Z2770,Z2770⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4720 u56 56) u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u23 Z1159 23),(R (R Z5847 u56 56) u120 120),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2229 107),Z7200,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u72 Z396 72),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R (R Z1437 u12 12) u27 27),Z6154,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7368 u16 16) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3454⟩,⟨⟨(R u72 Z811 72),Z5377,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1774,Z6476,Z1774,Z1774⟩,⟨(R u113 Z2603 113),(R Z7536 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3739⟩,⟨⟨Z1028,Z5640,Z1028,Z1028⟩,⟨Z1990,(R (R Z6883 u64 64) u128 128),Z1990,Z1990⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R (R Z7753 u64 64) u92 92) u128 128),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4458,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,Z5767,Z1099,Z1099⟩,⟨Z2049,(R (R Z6958 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2976,(R (R Z7850 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z237 65),(R Z5075 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,Z5960,Z1254,Z1254⟩,⟨(R u107 Z2276 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z483 u12 12),(R (R Z5218 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1576 29),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2496 49),Z7419,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3557⟩,⟨⟨Z908,Z5415,Z908,Z908⟩,⟨Z1856,(R Z6592 u30 30),Z1856,Z1856⟩,⟨Z2670,Z7625,Z2670,Z2670⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R Z5785 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7005 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2997⟩,⟨⟨(R u72 Z289 72),(R Z5101 u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1338,Z6032,Z1338,Z1338⟩,⟨(R u109 Z2320 109),(R Z7315 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z5275,(R (R u76 (R Z616 u75 75) 76) u92 92),(R (R u76 (R Z616 u75 75) 76) u92 92)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6338,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2519 113),(R Z7447 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3619⟩,⟨⟨Z989,Z5496,Z989,Z989⟩,⟨Z1886,(R (R Z6650 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R Z7657 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4680 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,(R (R Z5824 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u43 Z2212 43),(R Z7137 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u72 Z384 72),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u91 Z1399 91),Z6120,(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u45 Z2336 45),(R (R Z7344 u16 16) u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3359⟩,⟨⟨(R Z748 u16 16),(R (R Z5309 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6420,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3684⟩,⟨⟨Z1005,Z5620,Z1005,Z1005⟩,⟨Z1959,(R (R Z6708 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2780,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2780,Z2780⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4728,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u23 Z1163 23),(R (R Z5858 u56 56) u120 120),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2236 107),(R (R Z7226 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u72 Z400 72),(R Z5185 u78 78),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z6168 u64 64) u128 128),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3460⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z5381,(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1780,Z6506,Z1780,Z1780⟩,⟨(R u113 Z2614 113),(R Z7568 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩,⟨⟨(R Z1037 u92 92),Z5644,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1994,(R (R Z6916 u64 64) u128 128),Z1994,Z1994⟩,⟨(R u49 Z2902 49),(R Z7773 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4359,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1042,(R (R Z5649 u56 56) u120 120),Z1042,Z1042⟩,⟨Z2018,(R Z6925 u16 16),Z2018,Z2018⟩,⟨(R u113 Z2937 113),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z187 76),(R Z5058 u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u23 Z1169 23),(R (R Z5864 u56 56) u120 120),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u43 Z2245 43),(R (R Z7237 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z5190 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1558,Z6218,Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5401,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6540 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,(R Z7579 u30 30),Z2648,Z2648⟩,Z3764⟩⟩,⟨⟨⟨Z35,Z4572,Z35,Z35⟩,⟨Z1108,Z5774,Z1108,Z1108⟩,⟨(R (R Z2072 u8 8) u56 56),Z6967,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,Z2985⟩,⟨⟨Z267,(R Z5085 u78 78),Z267,Z267⟩,⟨Z1307,Z5984,Z1307,Z1307⟩,⟨(R u45 Z2301 45),(R Z7293 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3211⟩,⟨⟨(R u76 Z501 76),Z5239,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6302,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2508 113),(R Z7425 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3583⟩,⟨⟨Z930,(R (R Z5439 u56 56) u120 120),Z930,Z930⟩,⟨Z1867,Z6612,Z1867,Z1867⟩,⟨Z2678,(R Z7633 u92 92),Z2678,Z2678⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1134,Z5795,Z1134,Z1134⟩,⟨Z2176,(R Z7055 u16 16),Z2176,Z2176⟩,(R u107 Z3031 107)⟩,⟨⟨(R u72 Z328 72),(R Z5126 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1343,Z6052,Z1343,Z1343⟩,⟨(R u109 Z2325 109),(R (R Z7322 u16 16) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3319⟩,⟨⟨(R u109 Z657 109),Z5289,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1653,Z6356,Z1653,Z1653⟩,⟨(R u49 Z2525 49),(R Z7453 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3639⟩,⟨⟨Z994,(R (R Z5503 u56 56) u120 120),Z994,Z994⟩,⟨Z1913,(R (R Z6672 u64 64) u128 128),Z1913,Z1913⟩,⟨Z2734,(R (R Z7681 u64 64) u128 128),Z2734,Z2734⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z4706,Z141,Z141⟩,⟨(R u23 Z1152 23),(R (R Z5832 u56 56) u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2221 43),(R (R Z7178 u16 16) u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u72 Z389 72),(R Z5169 u78 78),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R u91 (R Z1410 u75 75) 91) u92 92),(R Z6134 u30 30),(R (R u91 (R Z1410 u75 75) 91) u92 92),(R (R u91 (R Z1410 u75 75) 91) u92 92)⟩,⟨(R u109 Z2357 109),(R (R Z7358 u16 16) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3412⟩,⟨⟨(R Z772 u75 75),Z5342,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1754,Z6452,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7506,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3708⟩,⟨⟨Z1016,Z5629,Z1016,Z1016⟩,⟨Z1976,(R (R Z6792 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2785,(R (R Z7733 u30 30) u92 92),Z2785,Z2785⟩,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5756,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2032,Z6933,Z2032,Z2032⟩,⟨Z2959,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z201 1),(R Z5065 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1206 23),Z5868,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2269 107),Z7246,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3191⟩,⟨⟨(R u65 Z449 65),Z5203,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z6240 u16 16),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2483,Z7405,Z2483,Z2483⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5408 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R Z6552 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2653 u56 56),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4582,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1122,Z5778,Z1122,Z1122⟩,⟨(R u72 Z2084 72),(R Z6973 u30 30),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2989⟩,⟨⟨(R Z271 u8 8),(R Z5093 u78 78),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1315,Z6000,Z1315,Z1315⟩,⟨(R u45 Z2312 45),(R Z7302 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u76 Z602 76),Z5246,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u91 Z1605 91),(R Z6312 u92 92),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u113 Z2512 113),Z7432,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3595⟩,⟨⟨Z934,Z5476,Z934,Z934⟩,⟨Z1876,Z6632,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R (R Z7643 u30 30) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4664,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,(R (R Z5807 u56 56) u120 120),Z1138,Z1138⟩,⟨Z2201,(R (R Z7094 u64 64) u128 128),Z2201,Z2201⟩,(R u107 Z3042 107)⟩,⟨⟨Z341,(R Z5151 u78 78),Z341,Z341⟩,⟨Z1353,Z6092,Z1353,Z1353⟩,⟨Z2329,(R Z7326 u16 16),Z2329,Z2329⟩,Z3325⟩,⟨⟨(R Z693 u16 16),Z5300,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1672 u92 92),(R Z6368 u30 30),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2529 49),(R Z7459 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3654⟩,⟨⟨Z998,Z5609,Z998,Z998⟩,⟨(R u109 Z1930 109),Z6690,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2759,(R Z7693 u92 92),Z2759,Z2759⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4711 u56 56) u120 120),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u23 Z1156 23),Z5837,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u107 Z2226 107),Z7191,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u72 Z393 72),(R Z5175 u78 78),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1426,Z6144,Z1426,Z1426⟩,⟨(R u109 Z2363 109),(R (R Z7365 u16 16) u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3420⟩,⟨⟨(R u76 (R u72 Z808 72) 76),Z5351,(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨Z1770,Z6466,Z1770,Z1770⟩,⟨(R u49 Z2576 49),(R Z7526 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3715⟩,⟨⟨Z1022,Z5636,Z1022,Z1022⟩,⟨Z1985,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1985,Z1985⟩,⟨Z2827,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2827,Z2827⟩,(R (R Z4238 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4453 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5763,Z1095,Z1095⟩,⟨Z2046,(R Z6937 u30 30),Z2046,Z2046⟩,⟨Z2971,(R (R Z7829 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z227 65),(R Z5070 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u72 Z1241 72),Z5872,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u107 Z2273 107),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3203⟩,⟨⟨Z477,Z5209,Z477,Z477⟩,⟨Z1572,(R Z6280 u16 16),Z1572,Z1572⟩,⟨(R u49 Z2490 49),Z7412,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3546⟩,⟨⟨Z905,(R (R Z5412 u56 56) u120 120),Z905,Z905⟩,⟨Z1849,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1849,Z1849⟩,⟨Z2664,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2664,Z2664⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4608 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1126,Z5782,Z1126,Z1126⟩,⟨(R Z2096 u120 120),(R (R Z6991 u64 64) u128 128),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2994⟩,⟨⟨(R u72 Z277 72),(R Z5097 u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1322,Z6018,Z1322,Z1322⟩,⟨(R u109 Z2316 109),(R Z7309 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3252⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z5272,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨Z1625,Z6332,Z1625,Z1625⟩,⟨(R u113 Z2516 113),Z7440,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3615⟩,⟨⟨(R u91 Z971 91),Z5487,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1882,Z6644,Z1882,Z1882⟩,⟨(R u113 Z2712 113),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4673,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,(R (R Z5813 u56 56) u120 120),Z1143,Z1143⟩,⟨Z2205,(R (R Z7117 u64 64) u128 128),Z2205,Z2205⟩,Z3067⟩,⟨⟨(R u72 Z381 72),(R Z5155 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1357 u92 92),Z6110,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2333 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3352⟩,⟨⟨Z724,Z5305,Z724,Z724⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z6398 u64 64) u128 128),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),Z7484,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩,⟨⟨Z1002,Z5614,Z1002,Z1002⟩,⟨Z1953,(R (R Z6700 u64 64) u128 128),Z1953,Z1953⟩,⟨Z2777,(R Z7701 u30 30),Z2777,Z2777⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨Z177,Z4725,Z177,Z177⟩,⟨(R u23 Z1160 23),(R (R Z5853 u56 56) u120 120),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2232 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u72 Z397 72),(R Z5180 u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u29 Z1477 29),Z6158,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3455⟩,⟨⟨(R u72 Z812 72),(R (R Z5378 u56 56) u120 120),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1775,Z6480,Z1775,Z1775⟩,⟨(R u113 Z2604 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3741⟩,⟨⟨Z1031,Z5641,Z1031,Z1031⟩,⟨Z1991,Z6904,Z1991,Z1991⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4466,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,Z5768,Z1101,Z1101⟩,⟨Z2050,Z6959,Z2050,Z2050⟩,⟨Z2978,(R (R Z7851 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z239 65),(R Z5078 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1278 u27 27),Z5962,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7271 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u76 Z488 76),Z5219,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u23 Z1580 23),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2499 49),Z7421,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3559⟩,⟨⟨Z920,Z5416,Z920,Z920⟩,⟨Z1858,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1858,Z1858⟩,⟨Z2674,Z7628,Z2674,Z2674⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4636 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,Z5786,Z1130,Z1130⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7007 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2998⟩,⟨⟨(R Z298 u78 78),(R Z5117 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1339,(R Z6040 u16 16),Z1339,Z1339⟩,⟨(R u109 Z2321 109),(R Z7316 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z618,Z5276,Z618,Z618⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6340,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7448 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩,⟨⟨Z990,Z5498,Z990,Z990⟩,⟨Z1888,(R (R Z6652 u64 64) u128 128),Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R Z7658 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1147,Z5827,Z1147,Z1147⟩,⟨(R u43 Z2213 43),(R Z7142 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u72 Z385 72),(R Z5162 u78 78),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u91 Z1401 91),Z6124,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2337 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3373⟩,⟨⟨(R Z749 u16 16),Z5310,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6436,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7492 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3688⟩,⟨⟨Z1006,(R (R Z5621 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1962,(R (R Z6712 u64 64) u128 128),Z1962,Z1962⟩,⟨(R Z2781 u120 120),(R (R Z7711 u64 64) u128 128),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R (R Z4174 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4730,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u23 Z1164 23),(R (R Z5859 u56 56) u120 120),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2238 107),Z7227,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u72 Z401 72),(R Z5186 u78 78),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R (R u29 Z1490 29) u30 30),Z6174,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3462⟩,⟨⟨(R u76 Z822 76),(R (R Z5386 u56 56) u120 120),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1781,Z6518,Z1781,Z1781⟩,⟨(R u113 Z2616 113),(R Z7569 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3760⟩,⟨⟨Z1038,Z5645,Z1038,Z1038⟩,⟨Z1995,(R Z6918 u16 16),Z1995,Z1995⟩,⟨(R u49 Z2911 49),(R Z7774 u30 30),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z4350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26616 ok26616)
