import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s41724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 1153051258388316202) (lf 57349)) (node (lf 119309428007049) (lf 954868679756480547) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575601) (lf 9371864810638310735902) (lf 12953575601) (lf 12953575601)) (node (lf 1728715) (lf 720657313635139596) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869320014209030) (lf 3440961) (lf 8781695128555888640080) (lf 79791760605869320014209030)) (node (lf 88253503491431971867082756) (lf 7526983229984559317008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485861384) (lf 9371954890327439704108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 738678309348737038) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961593097067773902854) (lf 3277173) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819243179) (lf 864774695634141208) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929432590) (lf 1071933684510777356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 1062939682751217700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013756563) (lf 109962102112284) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 1008900880973791260) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 140752455188542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 6494001601647080685604) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3457297) (lf 8707746005082144538672) (lf 1335435)) (node (lf 1279072873654468628) (lf 1144024267454660680) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630403) (lf 900818886352863272) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 1044923083876270092) (lf 1843421) (lf 1843421))) (node (node (lf 2885787659) (lf 3244363) (lf 2885787659) (lf 2885787659)) (node (lf 1368199) (lf 7084360451406527102992) (lf 1368199) (lf 1368199)) (node (lf 7969930299079227113608) (lf 8265069185507607035956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 765699907515662356) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600770206283894702214) (lf 3441023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040583335) (lf 7600869289869380583448) (lf 16040583335) (lf 16040583335)) (node (lf 44535523155985) (lf 122606956314666) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960527) (lf 936842191719497770) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108257235091) (lf 878307491057238046) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819308711) (lf 954873077803057180) (lf 12819308711) (lf 12819308711)) (node (lf 1827033) (lf 720657313366704136) (lf 1827033) (lf 1827033)) (node (lf 1040507) (lf 1153018272636338212) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 1098979476094484530) (lf 9463472261)) (node (lf 8191075032088930599054) (lf 1144030864524427348) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 954875276826345512) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 9002776796880513089548) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42332338626571) (lf 3539285) (lf 42332338626571) (lf 42332338626571)) (node (lf 15772000427) (lf 7600977371862391160848) (lf 15772000427) (lf 15772000427)) (node (lf 8634004080183119200394) (lf 9371873836529263165504) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 6494019607249497178132) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 1008895936393117712) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416572945) (lf 9371864807339775852568) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510223377) (lf 950357388916310052) (lf 6510223377) (lf 6510223377)) (node (lf 7449944113) (lf 1044932980823097394) (lf 7449944113) (lf 7449944113))) (node (node (lf 2080563219) (lf 116561319460904) (lf 2080563219) (lf 2080563219)) (node (lf 4228276267) (lf 900806791724859422) (lf 4228276267) (lf 4228276267)) (node (lf 5973385289) (lf 8560027915313891016712) (lf 5973385289) (lf 5973385289)) (node (lf 2007261) (lf 1153051257985663012) (lf 2007261) (lf 2007261)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 1098992670636671056) (lf 13355786375)) (node (lf 1008894837821472912) (lf 711647907975233552) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503794375) (lf 8265006130714777223212) (lf 15503794375) (lf 15503794375)) (node (lf 106994141370981130044981282) (lf 1098979473544347660) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743109) (lf 3162467) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234469) (lf 927825091356753944) (lf 11611234469) (lf 11611234469)) (node (lf 130306155323589) (lf 9371873843126332932172) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638233288) (lf 9002947938064399990804) (lf 15638233288) (lf 15638233288))) (node (node (lf 97317584773257) (lf 954870333587488792) (lf 97317584773257) (lf 97317584773257)) (node (lf 1089970077883973778) (lf 1144001175226662940) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 696403) (lf 1044951123436044330) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 1062957274937262148) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261056275853262856) (lf 878307492533633076) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1581247) (lf 7822230222052832739358) (lf 1581247) (lf 1581247)) (node (lf 761931) (lf 1062950676256882696) (lf 761931) (lf 761931)) (node (lf 17249067233) (lf 9002803834970951778346) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 90119) (lf 3293449) (lf 8707664940288851722288) (lf 90119)) (node (lf 7969822186296669536392) (lf 1008911876090232867) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526449) (lf 8265096195010743402526) (lf 12953526449) (lf 12953526449)) (node (lf 1663131) (lf 828743704692031500) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370119) (lf 3547567) (lf 1153052360450097232) (lf 110511187370119)) (node (lf 88255274414894044026257412) (lf 9371657637358869921808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035271) (lf 7822284277342989189172) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258181) (lf 936836692953399310) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365063) (lf 3408249) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879637135) (lf 1143997876691861528) (lf 11879637135) (lf 11879637135)) (node (lf 131405532717255) (lf 950352989393338382) (lf 131405532717255) (lf 131405532717255)) (node (lf 7315497005) (lf 765703206855852070) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190509587) (lf 113260637044764) (lf 46731190509587) (lf 46731190509587)) (node (lf 16443187381) (lf 927840484519739420) (lf 16443187381) (lf 16443187381)) (node (lf 9003002017000365523092) (lf 140753327874156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 1153012775078117412) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 8781587024572645507120) (lf 7158066364012550996100)) (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1008905279020367912) (lf 55531042054213) (lf 55531042054213)) (node (lf 794719) (lf 140748226920460) (lf 794719) (lf 794719))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 22542605918217) (lf 8264952072126085890064) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 9371954894725486215220) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 1044923084413141012) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 878285499884830736) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176731369638) (lf 7527136356769936703512) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6510223439) (lf 116012436684880) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485263) (lf 1098971778305130538) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136316053) (lf 1008895937332641822) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819259559) (lf 954875276826345500) (lf 12819259559) (lf 12819259559)) (node (lf 1728711) (lf 1153002877594271752) (lf 1728711) (lf 1728711)) (node (lf 2056427) (lf 882806693040783396) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 1153035865762168882) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 684626310076760080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 1008919572671741992) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709622460577) (lf 8560081960708442816524) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 42333143965709) (lf 3359067) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 8265069165716397735952) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 7600977402648716738632) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 828759098391920660) (lf 1908841) (lf 1908841))) (node (node (lf 88520417992841) (lf 89620398440472) (lf 88520417992841) (lf 88520417992841)) (node (lf 11215908654132547092496) (lf 8265096191712208519192) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085573321) (lf 1004417077119418404) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315529777) (lf 114361558630480) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268893319) (lf 918828887084204067) (lf 10268893319) (lf 10268893319)) (node (lf 1414197357364723738) (lf 6641602572536254922782) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 794713) (lf 7674593206973476683784) (lf 794713) (lf 794713)) (node (lf 14093884496544902529118) (lf 1153018272770555942) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1122313) (lf 3178801) (lf 1099008063799459948) (lf 1122313)) (node (lf 1008911880453030032) (lf 864770297587531792) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503777927) (lf 7822320301741961707564) (lf 15503777927) (lf 15503777927)) (node (lf 1876163) (lf 8707745985290935238668) (lf 1876163) (lf 1876163))) (node (node (lf 774698310208405636) (lf 3342691) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125901) (lf 711652306692849688) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 8265096221399022469198) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 1153051256911921172) (lf 7315742763) (lf 7315742763))) (node (node (lf 6493974569610265067656) (lf 1144003925751349272) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987412501) (lf 109955994943516) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 140751649718314) (lf 1728659) (lf 1728659)) (node (lf 7852679221) (lf 1071971071261786192) (lf 7852679221) (lf 7852679221))) (node (node (lf 88520954929289) (lf 1008905283517022260) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117023) (lf 7527136360068471586846) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007699) (lf 7674728314962298044424) (lf 1007699) (lf 1007699)) (node (lf 141304291655872) (lf 1153019372550635562) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 936849889374634032) (lf 1204357)) (node (lf 2080612379) (lf 1144019866924613667) (lf 2080612379) (lf 2080612379)) (node (lf 17248559281) (lf 864785690750451752) (lf 17248559281) (lf 17248559281)) (node (lf 6510321749) (lf 738678309214519308) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187435657) (lf 3260741) (lf 1153051262549065832) (lf 110511187435657)) (node (lf 1026915284114751620) (lf 927820693310341136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 7600959377255090946100) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 1153018271159943182) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124972175) (lf 3506553) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040468623) (lf 7527046284777389129752) (lf 16040468623) (lf 16040468623)) (node (lf 8191291231262545068174) (lf 1004392886789505044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 1062940782262845478) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46732801155093) (lf 123156241842204) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154597) (lf 900825483422728220) (lf 16443154597) (lf 16443154597)) (node (lf 680007) (lf 720652915320127496) (lf 680007) (lf 680007)) (node (lf 2023655) (lf 8707628904894762926116) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 9003056039848619868208) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 1144026468625399884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 927847081589604392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 8707601870102859120652) (lf 1843423) (lf 1843423))) (node (node (lf 10403045515) (lf 3440975) (lf 10403045515) (lf 10403045515)) (node (lf 57727112241161) (lf 7600923328666862616592) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181295691) (lf 8265042170506912530496) (lf 7181295691) (lf 7181295691)) (node (lf 7449944167) (lf 140748226986004) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361882121) (lf 774698303698001936) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176328683662) (lf 9371810764144247308312) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436448841) (lf 129757338665068) (lf 5436448841) (lf 5436448841)) (node (lf 17114718439) (lf 855780696961564720) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087250813074) (lf 94568939094056) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974287270038) (lf 1008919572671741980) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 2023647) (lf 101165808287752) (lf 2023647) (lf 2023647)) (node (lf 2105595) (lf 140749837729828) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 1062953978012991550) (lf 13221666949)) (node (lf 106113677910161) (lf 6641512492847125954576) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172895966150788) (lf 1144037459110920232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 828760197366693900) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 9371954874934276915216) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 7822347338732888768584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 860201) (lf 828760197903564820) (lf 860201) (lf 860201))) (node (node (lf 114909770817679) (lf 810731500307120152) (lf 114909770817679) (lf 114909770817679)) (node (lf 105564995944592) (lf 774706000279355420) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724066449) (lf 950352991003951142) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577299093589848621104) (lf 134152767930484) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10671546503) (lf 1008900885470511148) (lf 10671546503) (lf 10671546503)) (node (lf 1581229) (lf 7600833264370896437278) (lf 1581229) (lf 1581229)) (node (lf 729113) (lf 7674638242969750470664) (lf 729113) (lf 729113)) (node (lf 115457101795695841518534718) (lf 1153035864956862502) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40134925950981) (lf 3391797) (lf 1153051259730493502) (lf 40134925950981)) (node (lf 417827) (lf 954842291477118992) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 7822338316140471222316) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 1153035863212032012) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3342701) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15906250925) (lf 7379409281792660979736) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898132620) (lf 122606285029384) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 765702107344224292) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252850312) (lf 107212987154460) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363716796102272647188) (lf 123151745089564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 102762974726248130400632900) (lf 140752455073840) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724904574675183108148) (lf 1099005863165591656) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715631349909) (lf 900825483422728227) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114325151) (lf 9371810767442782191646) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825608356753915930) (lf 9002947931467330224136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3219847) (lf 8707718980185845383210) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 140749837828144) (lf 1204359)) (node (lf 10671579275) (lf 918844288233209928) (lf 10671579275) (lf 10671579275)) (node (lf 9445602264933327044768) (lf 954857684640038952) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6241820701) (lf 101165808320524) (lf 6241820701) (lf 6241820701))) (node (node (lf 900803497552822404) (lf 3408201) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1324114368224616482) (lf 7084324422609508073488) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107668971721) (lf 7822338320538517733428) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 1153049057485979662) (lf 15906709733) (lf 15906709733))) (node (node (lf 13892706443) (lf 3416479) (lf 13892706443) (lf 13892706443)) (node (lf 12819193999) (lf 9371720692151699734552) (lf 12819193999) (lf 12819193999)) (node (lf 1712209) (lf 116009483894820) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 801734202898137130) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980840614172431630340) (lf 139646432993308) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819308723) (lf 1008911876090232860) (lf 12819308723) (lf 12819308723)) (node (lf 581655) (lf 1152998479547695112) (lf 581655) (lf 581655)) (node (lf 1693418338862825560) (lf 7010555471708161441828) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 1153051258790969392) (lf 4630618117)) (node (lf 105014166282395) (lf 1008922871206674467) (lf 105014166282395) (lf 105014166282395)) (node (lf 125907840344261) (lf 918844280247222312) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 6494019602851450667020) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3375445) (lf 13624500363) (lf 13624500363)) (node (lf 57727649128457) (lf 7527172381168909221904) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772262603) (lf 8265060184905422045248) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 8707601874500905631764) (lf 16577798375) (lf 16577798375))) (node (node (lf 82209907429028706310520840) (lf 900827137522073616) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 3288703017) (lf 8265042148516679974936) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 17181696160) (lf 5436448785) (lf 5436448785)) (node (lf 7449976937) (lf 1071953479075741744) (lf 7449976937) (lf 7449976937))) (node (node (lf 1237015) (lf 107215269134376) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 1144037459110920220) (lf 12953526453) (lf 12953526453)) (node (lf 2023575) (lf 140748226887688) (lf 2023575) (lf 2023575)) (node (lf 2105589) (lf 8560226089090658467876) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 1098986073566904388) (lf 2617319431)) (node (lf 123705863905425) (lf 7600743184681767469072) (lf 123705863905425) (lf 123705863905425)) (node (lf 4899528711) (lf 7379562415175108132908) (lf 4899528711) (lf 4899528711)) (node (lf 843877) (lf 882806691430170636) (lf 843877) (lf 843877))) (node (node (lf 81000834017453136398098436) (lf 3473761) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926672416781) (lf 810731499300290584) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114897932) (lf 9371900862525073948744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638249700) (lf 140749837598740) (lf 15638249700) (lf 15638249700))) (node (node (lf 114908697043081) (lf 878307490654584856) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289920812058490978322) (lf 918821190502694940) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 941365585509941392) (lf 950357389318963242) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852679219) (lf 1062953976402378814) (lf 7852679219) (lf 7852679219))) (node (node (lf 1261021641035644936) (lf 1144021519279570988) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362592287) (lf 7084360459103108497438) (lf 4362592287) (lf 4362592287)) (node (lf 15101272265) (lf 8707664918298619166728) (lf 15101272265) (lf 15101272265)) (node (lf 9445881521099733975230) (lf 828759099868315690) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926082057) (lf 3506491) (lf 1153049061109858372) (lf 40134926082057)) (node (lf 1466531) (lf 6346391609265000529936) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 8265069181109560524844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 1153051256375050252) (lf 1925283) (lf 1925283))) (node (node (lf 43432789811215) (lf 3457393) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739076749) (lf 8264852997332330070040) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139599) (lf 140751649439752) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943819) (lf 855774099891798052) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 105557411520540) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 900814488306286620) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 140752455090226) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547829) (lf 140753327358060) (lf 16443547829) (lf 16443547829))) (node (node (lf 119309428007061) (lf 918839888039215168) (lf 119309428007061) (lf 119309428007061)) (node (lf 175926223028272) (lf 8265042151815214858270) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056413) (lf 1153051256106614792) (lf 2056413) (lf 2056413)) (node (lf 3318163) (lf 1153035865225297962) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 1153052357899960362) (lf 90117)) (node (lf 6789122479188201341064) (lf 954868685058244672) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575585) (lf 7822347315643144585246) (lf 12953575585) (lf 12953575585)) (node (lf 2056403) (lf 6051198665889813790732) (lf 2056403) (lf 2056403))) (node (node (lf 79791760605869320014209028) (lf 3473729) (lf 1153049061915164752) (lf 79791760605869320014209028)) (node (lf 88255274414894044227608610) (lf 7600770206279531741200) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 114912455614661) (lf 7379562419573154644020) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 765699907113009166) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365067) (lf 3309941) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879669903) (lf 900803493189976088) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644899552838074382) (lf 140746884276236) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 1071946882005975076) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 109964249595932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 1144008871808172060) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 140752455237700) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974963) (lf 828753601907441700) (lf 974963) (lf 974963)))) (node (node (node (lf 1597579) (lf 3522833) (lf 1153029268558086192) (lf 1597579)) (node (lf 1279072873654468620) (lf 1144024269602144328) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663171) (lf 918833285130780712) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 1062937482385784844) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033271307) (lf 3342667) (lf 5033271307) (lf 5033271307)) (node (lf 1892519) (lf 7379508356586416799760) (lf 1892519) (lf 1892519)) (node (lf 8560226109437932765320) (lf 9371873829932193398836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 792721505279934484) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 16040386703) (lf 8264952076524132401176) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 116010289201200) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735143) (lf 1044928582776586282) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283283) (lf 918841536971112478) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819308695) (lf 1008916274136809500) (lf 12819308695) (lf 12819308695)) (node (lf 1777863) (lf 828743704423596040) (lf 1777863) (lf 1777863)) (node (lf 1007731) (lf 828760198977306660) (lf 1007731) (lf 1007731)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 140749837844530) (lf 10000343173)) (node (lf 8191210140627843104918) (lf 1144030866671910996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 1008918473160097832) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 1153014972490792972) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 24740957888523) (lf 3359063) (lf 24740957888523) (lf 24740957888523)) (node (lf 129204227498123) (lf 8265060158517142978576) (lf 129204227498123) (lf 129204227498123)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 828755799856988180) (lf 16577781927) (lf 16577781927))) (node (node (lf 88520417992845) (lf 1008913528579162128) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362477609) (lf 7822347312344609701912) (lf 4362477609) (lf 4362477609)) (node (lf 114912858317001) (lf 116010826104868) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449747505) (lf 140749435043890) (lf 7449747505) (lf 7449747505))) (node (node (lf 2080563207) (lf 123158389325864) (lf 2080563207) (lf 2080563207)) (node (lf 1414164371210584090) (lf 954849988058611742) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 729173) (lf 8707601867903835865096) (lf 729173) (lf 729173)) (node (lf 1941725) (lf 1153055656032239652) (lf 1941725) (lf 1941725)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 140751448506448) (lf 11208351879)) (node (lf 1008911880453079192) (lf 79167521783824) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512007) (lf 9371810775139363586092) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 140749837533196) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787525) (lf 3195235) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 954846689523630104) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 9003056024455457079316) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817673) (lf 1008895936929988632) (lf 114909770817673) (lf 114909770817673)) (node (lf 1482805) (lf 94560953106460) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 1062965521945559082) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 140750643003460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261056275853246472) (lf 900827139937992756) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575583) (lf 8264952079822667284510) (lf 12953575583) (lf 12953575583)) (node (lf 1007709) (lf 140749837500424) (lf 1007709) (lf 1007709)) (node (lf 17249067201) (lf 1153018273038991402) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 1153019372953288752) (lf 77978150488493595035746308)) (node (lf 7969822190145161576584) (lf 1008911880586788928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526433) (lf 9371900839435329765406) (lf 12953526433) (lf 12953526433)) (node (lf 2056347) (lf 8707529812508821061644) (lf 2056347) (lf 2056347))) (node (node (lf 84122371432581) (lf 3178821) (lf 1153055658985029712) (lf 84122371432581)) (node (lf 125906229436549) (lf 774698303698042896) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 8265006135112823734324) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258149) (lf 1044923084010487822) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956871) (lf 3424633) (lf 9731956871) (lf 9731956871)) (node (lf 16040468647) (lf 6641602569237720039448) (lf 16040468647) (lf 16040468647)) (node (lf 131405532717199) (lf 116009215361044) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429720636300764741676) (lf 792724804620124198) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 15944596496389) (lf 113262784528412) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973625493) (lf 954862082686615580) (lf 101716973625493) (lf 101716973625493)) (node (lf 729159) (lf 140753461166163) (lf 729159) (lf 729159)) (node (lf 2023667) (lf 6494019616045590200356) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1089541) (lf 3408153) (lf 1153035865627951152) (lf 1089541)) (node (lf 34636696838159) (lf 1144026463994478627) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734143692805) (lf 1144013269854748712) (lf 46734143692805) (lf 46734143692805)) (node (lf 778319) (lf 6272631652368769122316) (lf 778319) (lf 778319))) (node (node (lf 10403029131) (lf 3490125) (lf 10403029131) (lf 10403029131)) (node (lf 57727112241189) (lf 9371756716550672252944) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 1062937482922655764) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 89619861569552) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071953479747289230) (lf 7600923333064909127704) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412305) (lf 127557510103144) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718443) (lf 140748898172970) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136283269) (lf 1008913529518686238) (lf 117110136283269) (lf 117110136283269)) (node (lf 12013854871) (lf 1008918473160097820) (lf 12013854871) (lf 12013854871)) (node (lf 2023635) (lf 738678308946083848) (lf 2023635) (lf 2023635)) (node (lf 17114816755) (lf 1044936279626416164) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 1153049059901898802) (lf 11074117765)) (node (lf 88521357598865) (lf 5829855753602429288464) (lf 88521357598865) (lf 88521357598865)) (node (lf 7822338331541218279556) (lf 1144027563506122792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441441) (lf 8707655913298387664908) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 42334217707533) (lf 3391835) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131661) (lf 9371873810140984098832) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 7822338331533634011208) (lf 44535388872717) (lf 44535388872717)) (node (lf 860263) (lf 8707655917696434176020) (lf 860263) (lf 860263))) (node (node (lf 97316511015049) (lf 107212584484888) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460909) (lf 9371900836136794882072) (lf 12953460909) (lf 12953460909)) (node (lf 114912858284177) (lf 1098994318561935396) (lf 114912858284177) (lf 114912858284177)) (node (lf 7047094321) (lf 127555698163816) (lf 7047094321) (lf 7047094321))) (node (node (lf 1253527) (lf 927836086473162787) (lf 1253527) (lf 1253527)) (node (lf 1414197356559417370) (lf 7084324430306089467934) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 6510288921) (lf 8560036922513145774088) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544902398014) (lf 1044936279760633894) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13745036271623) (lf 3162419) (lf 140753327554668) (lf 13745036271623)) (node (lf 303139) (lf 900799095143366672) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 8265042159511796252716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 1153029266142167052) (lf 1876131) (lf 1876131))) (node (node (lf 918813498284261508) (lf 3178861) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686309) (lf 6346391613663047041048) (lf 11879686309) (lf 11879686309)) (node (lf 8707854109071898132676) (lf 9371900865823608832078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 1153052356423565332) (lf 7449960491) (lf 7449960491))) (node (node (lf 7674566190327676371080) (lf 1143997876692082712) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987297813) (lf 112155286634524) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 140752455024682) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 140751448309840) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715631349911) (lf 1008913530995081268) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564831) (lf 7600923336363444011038) (lf 1564831) (lf 1564831)) (node (lf 1007691) (lf 8560226073697495678984) (lf 1007691) (lf 1007691)) (node (lf 3162371) (lf 1062950678538584106) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1044936280431722544) (lf 1335429)) (node (lf 237595) (lf 1144019869408149568) (lf 237595) (lf 237595)) (node (lf 17248559265) (lf 900814488306286632) (lf 17248559265) (lf 17248559265)) (node (lf 6510321741) (lf 747685508469276684) (lf 6510321741) (lf 6510321741))) (node (node (lf 684626317392527492) (lf 3293509) (lf 1153052362060709992) (lf 684626317392527492)) (node (lf 1026919682161262724) (lf 954842291477217296) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455598217) (lf 7822320306140008218676) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 1153019370671587342) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892722831) (lf 3539321) (lf 13892722831) (lf 13892722831)) (node (lf 12819194023) (lf 7600833261072361553944) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297806) (lf 950352989795991572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906676941) (lf 1071947981517602854) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004465157) (lf 123158389325852) (lf 29139004465157) (lf 29139004465157)) (node (lf 16443154581) (lf 918839882200645660) (lf 16443154581) (lf 16443154581)) (node (lf 679959) (lf 6051162634893771505672) (lf 679959) (lf 679959)) (node (lf 1693418338862825560) (lf 9002776810074652622884) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 4630585349) (lf 3522841) (lf 1153049059767681072) (lf 4630585349)) (node (lf 10551960982613777367054) (lf 954876383787122766) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 954868679756480552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 9002749775282748817420) (lf 1827023) (lf 1827023))) (node (node (lf 11476787339) (lf 3457359) (lf 11476787339) (lf 11476787339)) (node (lf 26940786647049) (lf 7822284257551779889168) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214667) (lf 9371846814931498893376) (lf 5302214667) (lf 5302214667)) (node (lf 7047274535) (lf 6272631656766815633428) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398541) (lf 810737552788455440) (lf 44533509398541) (lf 44533509398541)) (node (lf 1450033) (lf 7527172385566955733016) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 134155385176180) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040911055) (lf 936845490254381104) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822230218758660702340) (lf 94562496643112) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107986675349635222) (lf 1144027563506122780) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1826967) (lf 936836692550746120) (lf 1826967) (lf 1826967)) (node (lf 2056437) (lf 8707718976887310499876) (lf 2056437) (lf 2056437)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 140750240546878) (lf 13221798021)) (node (lf 123705863954577) (lf 7084234350616960499728) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 7084360466799689891884) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191840) (lf 8707664920497642422284) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 711652306021744664) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 8265069196502723313736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 1153019371074240532) (lf 7047028777) (lf 7047028777))) (node (node (lf 114910844559503) (lf 864774695634100248) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 810734797835190300) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 140751649685542) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260282928) (lf 17181376672) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1302679) (lf 1008900880973979692) (lf 1302679) (lf 1302679)) (node (lf 1482925) (lf 7822194193255813709854) (lf 1482925) (lf 1482925)) (node (lf 15101272277) (lf 8560081958509419560968) (lf 15101272277) (lf 15101272277)) (node (lf 141304358985967) (lf 1153049059096592422) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 22541666230281) (lf 3522869) (lf 1153052359242137662) (lf 22541666230281)) (node (lf 1351843) (lf 1008885487810871312) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 8265060173910305767468) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 8707908114877520871436) (lf 1892515) (lf 1892515))) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 7526983234382605828120) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 950352988990685192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 792723705108496420) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638256168252833928) (lf 10939072540) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387172460461588500) (lf 139646432772124) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 102762089264516544363790356) (lf 116010826219570) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 140753058922600) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307817394325) (lf 900825489529700416) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581121) (lf 7527172388865490616350) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 1153035862943596552) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 1153025969620500522) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 8560145030894435418160) (lf 1335431)) (node (lf 86871821664394) (lf 927851487487967304) (lf 86871821664394) (lf 86871821664394)) (node (lf 565315) (lf 1008900880973791272) (lf 565315) (lf 565315)) (node (lf 6241755165) (lf 855771899526365196) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803498022609030) (lf 3424585) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10847144904496058220550) (lf 7379472327789397770256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035209) (lf 8265060178308352278580) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 1153051256509267982) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 3359103) (lf 10671480967) (lf 10671480967)) (node (lf 16040583339) (lf 7084360455804573614104) (lf 16040583339) (lf 16040583339)) (node (lf 44535523156041) (lf 122606553661476) (lf 44535523156041) (lf 44535523156041)) (node (lf 1067481769849749676) (lf 101166479573034) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840616371454885892) (lf 139651063988252) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416606375) (lf 1144019866924613660) (lf 12416606375) (lf 12416606375)) (node (lf 974871) (lf 720654014831771656) (lf 974871) (lf 974871)) (node (lf 206716105719896) (lf 8560081973902582349860) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 1153052358302613552) (lf 2483200005)) (node (lf 105014166282383) (lf 1008922875703066708) (lf 105014166282383) (lf 105014166282383)) (node (lf 112713432342661) (lf 954873077803057192) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 828755799320117260) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 7822320286348798918672) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 9371864829330008408128) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 9002749779680795328532) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605750796) (lf 918841536031588368) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416605713) (lf 9371846792941266337816) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223433) (lf 950352990869733412) (lf 6510223433) (lf 6510223433)) (node (lf 7449976913) (lf 1098975076840013872) (lf 7449976913) (lf 7449976913))) (node (node (lf 1677910035) (lf 109964249595944) (lf 1677910035) (lf 1677910035)) (node (lf 12416622745) (lf 774706000279437342) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002143725928598) (lf 6125057697579801018376) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2105581) (lf 1153035864822644772) (lf 2105581) (lf 2105581)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 140750643200068) (lf 2617368583)) (node (lf 123708011454617) (lf 7822104113566684741648) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912860231) (lf 7527136367765052981292) (lf 6912860231) (lf 6912860231)) (node (lf 876645) (lf 936849886958714892) (lf 876645) (lf 876645))) (node (node (lf 95117487743115) (lf 3490145) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 864774695634042904) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 9371954905720602493000) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108541542600) (lf 1153025968144105492) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97317584773261) (lf 900827138058944536) (lf 97317584773261) (lf 97317584773261)) (node (lf 12148170899) (lf 927828389891653660) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322190992) (lf 116010826154026) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577896691) (lf 140750240350270) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573011789929414664) (lf 864790088797028387) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523358271) (lf 7379508364282998194206) (lf 8523358271) (lf 8523358271)) (node (lf 15101272217) (lf 1153019370268934152) (lf 15101272217) (lf 15101272217)) (node (lf 9445881521099197104318) (lf 7010555475006696325162) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 9003074065242245660740) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 6641539514444890226704) (lf 1351717) (lf 1351717)) (node (lf 99135164195684672269221896) (lf 9371873825534146887724) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 1153052355886694412) (lf 1990851) (lf 1990851))) (node (node (lf 43432789794827) (lf 3482023) (lf 43432789794827) (lf 43432789794827)) (node (lf 15906218125) (lf 9371657641756916432920) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644900102929465414) (lf 140752454746120) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 882795697656070180) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 105564055535644) (lf 10403094675) (lf 10403094675)) (node (lf 12148170917) (lf 918828887084204060) (lf 12148170917) (lf 12148170917)) (node (lf 121510330671253) (lf 134154580066420) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 1099009161700474990) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715631349897) (lf 918841539252813888) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 9371846796239801221150) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810587) (lf 1153055654153191432) (lf 1810587) (lf 1810587)) (node (lf 3326211) (lf 9003056036550084984874) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 1153055656434892842) (lf 155653)) (node (lf 7969714099905612644488) (lf 954868679756505152) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17248559295) (lf 8265069173412979130398) (lf 17248559295) (lf 17248559295)) (node (lf 1728667) (lf 6272559594774731063308) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432583) (lf 3506497) (lf 8781713142954398154832) (lf 84122371432583)) (node (lf 88255274378863047984037892) (lf 7822131135164449013776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 7527136372163099492404) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 792721504877281294) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956875) (lf 3252619) (lf 9731956875) (lf 9731956875)) (node (lf 16040468651) (lf 954846689523728408) (lf 16040468651) (lf 16040468651)) (node (lf 131405666967751) (lf 140751649472524) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742797) (lf 1098968479770247204) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220629) (lf 112161125400604) (lf 1220629) (lf 1220629)) (node (lf 12416622757) (lf 864790088797028380) (lf 12416622757) (lf 12416622757)) (node (lf 9003002018649834406036) (lf 1098994321514725456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040503) (lf 7674593222366639472676) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335443) (lf 3277077) (lf 8560226095687728234544) (lf 1335443)) (node (lf 10478164980977407000588) (lf 954875282128011340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 927840484519739432) (lf 1613893) (lf 1613893)) (node (lf 1810645) (lf 1071944681640542220) (lf 1810645) (lf 1810645))) (node (node (lf 2885804043) (lf 3391821) (lf 2885804043) (lf 2885804043)) (node (lf 15503515783) (lf 7600869285471334072336) (lf 15503515783) (lf 15503515783)) (node (lf 8560262138234951729288) (lf 8265096207105371308084) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 101165808386068) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040583311) (lf 9371756720948718764056) (lf 16040583311) (lf 16040583311)) (node (lf 5436465225) (lf 122607358967856) (lf 5436465225) (lf 5436465225)) (node (lf 7449927759) (lf 1062942981286101034) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516071190661) (lf 927848736225869854) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416508055) (lf 1144024264971190300) (lf 12416508055) (lf 12416508055)) (node (lf 2023641) (lf 7674512142180183867400) (lf 2023641) (lf 2023641)) (node (lf 2089211) (lf 1153019372147982372) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 1153025970157371442) (lf 11074084997)) (node (lf 8191210140627843104910) (lf 1144037461594194016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311429) (lf 1144026463994478632) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345474209) (lf 828759097855049740) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 15944059559941) (lf 3424599) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053936882281627786) (lf 9371864802941729341456) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 9371900858127027437632) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 8707628896098669903892) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015053) (lf 1144003925214478352) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288670225) (lf 8265069170114444247064) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573325) (lf 122607895871524) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315726417) (lf 104465953980478) (lf 7315726417) (lf 7315726417))) (node (node (lf 10268893331) (lf 864785697394393132) (lf 10268893331) (lf 10268893331)) (node (lf 1414197357364789290) (lf 1008893184392364062) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 5973385241) (lf 1153011673687425032) (lf 5973385241) (lf 5973385241)) (node (lf 1153058959936815324) (lf 828759099599880230) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 1062977067757174888) (lf 13355835527)) (node (lf 1008911880453079184) (lf 774698303697944592) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503843527) (lf 7527172396562072010796) (lf 15503843527) (lf 15503843527)) (node (lf 1925349) (lf 1153025967607234572) (lf 1925349) (lf 1925349))) (node (node (lf 112711552868493) (lf 3228003) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234445) (lf 1008889885857382424) (lf 11611234445) (lf 11611234445)) (node (lf 121509793800333) (lf 9371900864724097204300) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 1153049057888632852) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559497) (lf 1008913529116033048) (lf 114910844559497) (lf 114910844559497)) (node (lf 29140480991253) (lf 98959536488476) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 1071972721200316458) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 1044949473497514064) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929301) (lf 927840490224205876) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114341567) (lf 9371756724247253647390) (lf 17114341567) (lf 17114341567)) (node (lf 761883) (lf 7674701293364533772296) (lf 761883) (lf 761883)) (node (lf 141304358772929) (lf 828760199379959850) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 855785096081817648) (lf 1106053)) (node (lf 7969822190145161560200) (lf 1008911876090257472) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17248559289) (lf 9371954882630858309662) (lf 17248559289) (lf 17248559289)) (node (lf 9224371956932425629850) (lf 9002677717688710758412) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499205) (lf 3195205) (lf 8781713156148537688168) (lf 110510650499205)) (node (lf 810742502000967812) (lf 810727101253877776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595147913) (lf 9371810779537410097204) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852630117) (lf 140748226936846) (lf 7852630117) (lf 7852630117))) (node (node (lf 113809185431687) (lf 3449251) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819243151) (lf 7084324427007554584600) (lf 12819243151) (lf 12819243151)) (node (lf 131405532684431) (lf 122606285127700) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726093) (lf 101166211137574) (lf 15906726093) (lf 15906726093))) (node (node (lf 29139004497941) (lf 116559171977244) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 1008905279020367900) (lf 134702591025301) (lf 134702591025301)) (node (lf 974937) (lf 140753461993582) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 828755800930730020) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 3424537) (lf 8707908134668730171440) (lf 872488965)) (node (lf 10551960965571011592206) (lf 1144026466477916236) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 900825483422728232) (lf 55531042086981) (lf 55531042086981)) (node (lf 1040479) (lf 6493992581253686394892) (lf 1040479) (lf 1040479))) (node (node (lf 11476770955) (lf 3359055) (lf 11476770955) (lf 11476770955)) (node (lf 26940786663433) (lf 7379562399781945344016) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 7600959383852160712768) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 1071944682177413140) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898505) (lf 107212047613968) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176731369614) (lf 7822284261949826400280) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5436465169) (lf 127558315409512) (lf 5436465169) (lf 5436465169)) (node (lf 16040943823) (lf 801737501433020464) (lf 16040943823) (lf 16040943823))) (node (node (lf 810731505810817156) (lf 1144021518340046878) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855785096216887446) (lf 1144026463994478620) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1728663) (lf 765699906710355976) (lf 1728663) (lf 1728663)) (node (lf 17114816747) (lf 1062950678135930916) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 1153051258925187122) (lf 13221601413)) (node (lf 106113677910169) (lf 684626310882066448) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412634141899923931268) (lf 1008922871206674472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345375905) (lf 9002803818478277361676) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 24740957888517) (lf 3490139) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416811) (lf 8265096187314162008080) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162573) (lf 8265060189303468556360) (lf 59928820162573) (lf 59928820162573)) (node (lf 860261) (lf 9002803822876323872788) (lf 860261) (lf 860261))) (node (node (lf 114908697059465) (lf 107212584583192) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686289) (lf 9371954879332323426328) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573265) (lf 140751649669156) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657385143260479568) (lf 129754721419372) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10671546515) (lf 927848737165393964) (lf 10671546515) (lf 10671546515)) (node (lf 12953493677) (lf 7379472335485979164702) (lf 12953493677) (lf 12953493677)) (node (lf 729161) (lf 1153012773199069192) (lf 729161) (lf 729161)) (node (lf 14093884496544365527102) (lf 140749837746214) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 40134925950983) (lf 3195187) (lf 140753461772398) (lf 40134925950983)) (node (lf 319523) (lf 918813493921284112) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 9371846803936382615596) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 8707800028486463782924) (lf 1925351) (lf 1925351))) (node (node (lf 7527046280383705464964) (lf 3244397) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 6641539518842936737816) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 9371954912317672259668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7181262891) (lf 1153055654958497812) (lf 7181262891) (lf 7181262891))) (node (node (lf 7674638247921714299016) (lf 1144021517937393688) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1387172460461703204) (lf 113254932480028) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51132995510293) (lf 116010826203184) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 1062977066146562152) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094462601) (lf 1144013269854748707) (lf 101715094462601) (lf 101715094462601)) (node (lf 2089151) (lf 7822284265248361283614) (lf 2089151) (lf 2089151)) (node (lf 614427) (lf 8707800026287440527368) (lf 614427) (lf 614427)) (node (lf 3187075) (lf 1098979475557613610) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1062950678941237296) (lf 1597573)) (node (lf 253979) (lf 1144019866924638272) (lf 253979) (lf 253979)) (node (lf 106115288670369) (lf 918828887084204072) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321693) (lf 765699906978791436) (lf 6510321693) (lf 6510321693))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 1153052362329145452) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 1008885487810969616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906181) (lf 8265042163909842763828) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 140749837549582) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 3187075) (lf 10671480971) (lf 10671480971)) (node (lf 11476983951) (lf 7822194189957278826520) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125265038) (lf 140751649538068) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676909) (lf 140748629737510) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509573) (lf 139646432731164) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 927847081589604380) (lf 134702322458773) (lf 134702322458773)) (node (lf 778263) (lf 7674476113383164837896) (lf 778263) (lf 778263)) (node (lf 206716105818216) (lf 1153014974101405732) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 8781713125362212110384) (lf 1409392645)) (node (lf 88521357615255) (lf 1008919579315667022) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681115943859833552900) (lf 1008911876090232872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 1153011673955860492) (lf 2089183) (lf 2089183))) (node (node (lf 13624270987) (lf 3490127) (lf 13624270987) (lf 13624270987)) (node (lf 57727649128485) (lf 8265006115321614434320) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 7600977398250670227520) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 6493992585651732906004) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398537) (lf 864780748316999696) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605737) (lf 7600959361861928157208) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223437) (lf 17181179987) (lf 6510223437) (lf 6510223437)) (node (lf 17114718415) (lf 1044931881311469616) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087049461892) (lf 107213926793256) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974287171734) (lf 1008922871206674460) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2023623) (lf 1044923083607834632) (lf 2023623) (lf 2023623)) (node (lf 2056429) (lf 1153025969217847332) (lf 2056429) (lf 2056429)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 1044942878038360132) (lf 7231862348606289805445)) (node (lf 123708011454623) (lf 7379382255796850196496) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 8264952087519248678956) (lf 5302198343) (lf 5302198343)) (node (lf 9445746397716005126304) (lf 1153019370537369612) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 81000834017453136398098442) (lf 3408225) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 83565568294936) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 9371873840927309676616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047028777) (lf 1062950677062189076) (lf 7047028777) (lf 7047028777))) (node (node (lf 88520417976457) (lf 864780748853870616) (lf 88520417976457) (lf 88520417976457)) (node (lf 3557187603) (lf 864777994168942620) (lf 3557187603) (lf 3557187603)) (node (lf 123709085524113) (lf 140752454991910) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657385142991847472) (lf 936853186835775550) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1237127) (lf 1008913530458210348) (lf 1237127) (lf 1237127)) (node (lf 12886376620) (lf 8264916051025648255006) (lf 12886376620) (lf 12886376620)) (node (lf 14564368585) (lf 1153018270757289992) (lf 14564368585) (lf 14564368585)) (node (lf 141304358887615) (lf 1153051258119880742) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 8560226106682844512324) (lf 40133852274697)) (node (lf 1368227) (lf 1143993478645252112) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 9371864818334892130348) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 1153049057351761932) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 11611185293) (lf 7600770210677578252312) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898083468) (lf 950373879711924232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 801730904363253796) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 13086556188) (lf 1204243) (lf 1204243)) (node (lf 12416622771) (lf 810742494416699420) (lf 12416622771) (lf 12416622771)) (node (lf 102762974726248130400632852) (lf 950373882530496562) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662517) (lf 1071986464424575084) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094446217) (lf 900825483422752832) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028272) (lf 7600959365160463040542) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810643) (lf 1153049057083326472) (lf 1810643) (lf 1810643)) (node (lf 3252619) (lf 8707746001783609655338) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 8707718983484380266544) (lf 1597575)) (node (lf 1279038238836817932) (lf 954873085252239432) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 614467) (lf 1144008871808172072) (lf 614467) (lf 614467)) (node (lf 15101305045) (lf 882793497290637324) (lf 15101305045) (lf 15101305045))) (node (node (lf 900803498022609028) (lf 3457353) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 10847144904496058220550) (lf 8264916043329066860560) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906121) (lf 9371864822732938641460) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 1153052356020912142) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 3383707) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040419471) (lf 7379508360984463310872) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412365) (lf 122606687879206) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 855777398426681386) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237060) (lf 774706000279396382) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416606359) (lf 918844280247222300) (lf 12416606359) (lf 12416606359)) (node (lf 103367511432038938879508502) (lf 7674485120582419595272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 206715971502168) (lf 8707655926492527198244) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 1153055656837546032) (lf 4630683653)) (node (lf 87421577519247) (lf 1008922871206674499) (lf 87421577519247) (lf 87421577519247)) (node (lf 125908377215173) (lf 1008916274136809512) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 7231889365801174908940) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 10994736873683535806474) (lf 8265042144118633463824) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772278987) (lf 7822347334334842257472) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 1153011674492731412) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605750792) (lf 954852740864573456) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 7822338305145354944536) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 950356289404665892) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449976881) (lf 140749300826160) (lf 7449976881) (lf 7449976881))) (node (node (lf 2080579607) (lf 112163272884264) (lf 2080579607) (lf 2080579607)) (node (lf 12953526425) (lf 810734797835272222) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 1153049058962374692) (lf 2105565) (lf 2105565)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 1044949475108126800) (lf 9597689991)) (node (lf 123708011454609) (lf 8264825971336519286800) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302181895) (lf 7600923344060025405484) (lf 5302181895) (lf 5302181895)) (node (lf 827459) (lf 1044936278015803404) (lf 827459) (lf 827459))) (node (node (lf 112709673787531) (lf 3514795) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068532859376786243596) (lf 900803493189877784) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 112713566560397) (lf 7822347340931912024140) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108541542600) (lf 8707745989688981749780) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114909770817677) (lf 918841536568459288) (lf 114909770817677) (lf 114909770817677)) (node (lf 16308936883) (lf 954849988058529820) (lf 16308936883) (lf 16308936883)) (node (lf 1008921229322158224) (lf 950367284923760682) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443662515) (lf 936856485370658884) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056275853262868) (lf 864790095440904244) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823350956063) (lf 7527082316872943042590) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564270233) (lf 936849886690279432) (lf 14564270233) (lf 14564270233)) (node (lf 9445881518900173848766) (lf 7231916403891613597738) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 1153051260133146692) (lf 79791760605864921497911300)) (node (lf 29140078370853) (lf 7084261372214724771856) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527523827993837576) (lf 8265096202707324796972) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990819) (lf 1153055654421626892) (lf 1990819) (lf 1990819))) (node (node (lf 43432789794823) (lf 3506545) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707655931444491223180) (lf 774702701744554008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100948774286038799349235726) (lf 1004380791624548364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250155) (lf 936838893184614436) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 105557613084700) (lf 12013707411) (lf 12013707411)) (node (lf 12148170901) (lf 927836086473162780) (lf 12148170901) (lf 12148170901)) (node (lf 134705007206549) (lf 17181597880) (lf 134705007206549) (lf 134705007206549)) (node (lf 134705544077493) (lf 140753461575790) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119307817394313) (lf 927847087293972544) (lf 119307817394313) (lf 119307817394313)) (node (lf 21475369008) (lf 7822338308443889827870) (lf 21475369008) (lf 21475369008)) (node (lf 1827019) (lf 720654015100207116) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 1153049059365027882) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3211529) (lf 828760199782613040) (lf 548869)) (node (lf 7969822190145161576596) (lf 954870336271843392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691323553) (lf 9371873817837565493278) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056395) (lf 6493920523659648335884) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499207) (lf 3522881) (lf 1153051260938453072) (lf 110510650499207)) (node (lf 88255274414891845003001860) (lf 8264852992934283558928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 110514274869385) (lf 7600923348458071916596) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852597349) (lf 101165808336910) (lf 7852597349) (lf 7852597349))) (node (node (lf 113809185431691) (lf 3375481) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819243175) (lf 1008889885857480728) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967695) (lf 140752454778892) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693645) (lf 140748495519780) (lf 7315693645) (lf 7315693645))) (node (node (lf 29139004465171) (lf 112163272884252) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416622741) (lf 900818886352863260) (lf 12416622741) (lf 12416622741)) (node (lf 9002984002601856041108) (lf 140753059438696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974951) (lf 8560036937906308562980) (lf 974951) (lf 974951)))) (node (node (node (lf 1597587) (lf 3293461) (lf 8707800048277673082928) (lf 1597587)) (node (lf 1279072873654419468) (lf 954875284275494988) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 46734412161093) (lf 954862082686615592) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810637) (lf 1098966279404814348) (lf 1810637) (lf 1810637))) (node (node (lf 5033287691) (lf 3440973) (lf 5033287691) (lf 5033287691)) (node (lf 26940786663461) (lf 7822230214356251344912) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 9371900851529957670964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 936836693356052500) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 3539327) (lf 26939175854093) (lf 26939175854093)) (node (lf 855780697633505422) (lf 7379562404179991855128) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523123217) (lf 116011228725310) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523735119) (lf 1071950180540858410) (lf 8523735119) (lf 8523735119))) (node (node (lf 117108257235077) (lf 954870333990141982) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577405095) (lf 927853678659469340) (lf 16577405095) (lf 16577405095)) (node (lf 1777815) (lf 8707529810309797806088) (lf 1777815) (lf 1777815)) (node (lf 2056435) (lf 855785095276511268) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 8707746006181656166450) (lf 13221568645)) (node (lf 8191210140627843072142) (lf 1144037463741677664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377182341) (lf 954876376337989672) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345441489) (lf 7231916387398939181068) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 24740957921293) (lf 3490135) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 7822347307946563190800) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 9371954901322555981888) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266164902) (lf 1153014973027663892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059469) (lf 1144021517400522768) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477585) (lf 9371873814539030609944) (lf 4362477585) (lf 4362477585)) (node (lf 114912858316945) (lf 950373881590972452) (lf 114912858316945) (lf 114912858316945)) (node (lf 7315726385) (lf 107764488863812) (lf 7315726385) (lf 7315726385))) (node (node (lf 10671562903) (lf 900814488306286627) (lf 10671562903) (lf 10671562903)) (node (lf 1414197357364789274) (lf 1144001175226744862) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 6510288969) (lf 6494001586253917896712) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 8560081975002093977638) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7305658333200028598407) (lf 3457325) (lf 140753059119208) (lf 7305658333200028598407)) (node (lf 8265006124671624741008) (lf 810727101253779472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893165191) (lf 7600959372857044434988) (lf 13893165191) (lf 13893165191)) (node (lf 1990885) (lf 7674728317161321299980) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835717) (lf 3309923) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906218155) (lf 1143997876691763224) (lf 15906218155) (lf 15906218155)) (node (lf 130305886822541) (lf 9371954907919625748556) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 9003074038853966594068) (lf 7315742795) (lf 7315742795))) (node (node (lf 114910844690577) (lf 1143997876691820568) (lf 114910844690577) (lf 114910844690577)) (node (lf 64324987412517) (lf 105557411561500) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 1098994318964588586) (lf 1990867) (lf 1990867)) (node (lf 7852679253) (lf 1062963872007028816) (lf 7852679253) (lf 7852679253))) (node (node (lf 101715094462613) (lf 927848737702264884) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 7379562407478526738462) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 1153025967338799112) (lf 680011) (lf 680011)) (node (lf 17248821441) (lf 8707664936990316838954) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 882806693846089776) (lf 1138821)) (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 12953460897) (lf 810742494416699432) (lf 12953460897) (lf 12953460897)) (node (lf 1810525) (lf 1153002877862707212) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 3227973) (lf 9003074085033454960744) (lf 110511187370117)) (node (lf 1026919682631049378) (lf 864770297587630096) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 119311039013061) (lf 7527172400960118521908) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693637) (lf 1153011674090078222) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671497359) (lf 3473785) (lf 10671497359) (lf 10671497359)) (node (lf 16040583345) (lf 7379472332187444281368) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297862) (lf 950349691261059092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726061) (lf 1044926383753330726) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190542357) (lf 116561319460892) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148056213) (lf 1144013269854748700) (lf 12148056213) (lf 12148056213)) (node (lf 729111) (lf 140753462091886) (lf 729111) (lf 729111)) (node (lf 2089207) (lf 7010528450110397169700) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1409359877) (lf 3473689) (lf 8781695110963702595632) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 1144026463994478659) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943860034904130) (lf 918839882200645672) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778271) (lf 828752500785184780) (lf 778271) (lf 778271))) (node (node (lf 13624254603) (lf 3408207) (lf 13624254603) (lf 13624254603)) (node (lf 57727649128487) (lf 7527136352371890192400) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996939) (lf 7822320312737077985344) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 1098966279941685268) (lf 1892455) (lf 1892455))) (node (node (lf 26939175837705) (lf 734173610343907344) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176731336846) (lf 8265006119719660945432) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750395977) (lf 129756533358700) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 101166882226224) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954846693886673028) (lf 94560953106467) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974287270054) (lf 954876376337989660) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1827015) (lf 792721504474628104) (lf 1827015) (lf 1827015)) (node (lf 17249034477) (lf 1098979475154960420) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 1153055656971763762) (lf 11074183301)) (node (lf 123705863954585) (lf 6346364587667236257808) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 1144030862041055272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191888) (lf 1153018271025725452) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 42334217805837) (lf 3539291) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 9371900831738748370960) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 9371864833728054919240) (lf 59928551661581) (lf 59928551661581)) (node (lf 860233) (lf 1153018271562596372) (lf 860233) (lf 860233))) (node (node (lf 97317584773263) (lf 810731499300347928) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953460881) (lf 86864103194652) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556937) (lf 140752454975524) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657385143260479536) (lf 130854233047150) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1237139) (lf 1008900880973791267) (lf 1237139) (lf 1237139)) (node (lf 1581237) (lf 7527046288075924013086) (lf 1581237) (lf 1581237)) (node (lf 5973286937) (lf 7674611221371986198536) (lf 5973286937) (lf 5973286937)) (node (lf 14093884494345342271550) (lf 8560226090190170095654) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13745036271621) (lf 3309875) (lf 140753864425588) (lf 13745036271621)) (node (lf 352291) (lf 927820693310242832) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 7600977387255553949740) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 8781587004781436207116) (lf 1990887) (lf 1990887))) (node (node (lf 918828891648401546) (lf 3309933) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686285) (lf 7084261376612771282968) (lf 11879686285) (lf 11879686285)) (node (lf 8707800064226900869260) (lf 1004379691844468744) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 747687708834709540) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638256168252850316) (lf 89620801110044) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1387172460461703188) (lf 116553870016540) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 64327135043605) (lf 140751649767472) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 1071984265401319528) (lf 7852433461) (lf 7852433461))) (node (node (lf 88520954912905) (lf 1144021519816441908) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 8265006123018195828766) (lf 17114325151) (lf 17114325151)) (node (lf 1007643) (lf 8781587002582412951560) (lf 1007643) (lf 1007643)) (node (lf 3195139) (lf 140749837778986) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 1098979475960266800) (lf 1138823)) (node (lf 10671579283) (lf 1144021520621748288) (lf 10671579283) (lf 10671579283)) (node (lf 141300197695665) (lf 927836086473162792) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820749) (lf 792721504743063564) (lf 6241820749) (lf 6241820749))) (node (node (lf 900799099506311300) (lf 3375433) (lf 1153055660864077932) (lf 900799099506311300)) (node (lf 1324080283297005574) (lf 1143993478645350416) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128106595131529) (lf 9371846808334429126708) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 1153035863346249742) (lf 6778560549) (lf 6778560549))) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040419495) (lf 8264916047727113371672) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092016033906830) (lf 140752454844436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 792727003643379754) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801187861) (lf 139648916504604) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 954868679756480540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 974919) (lf 8707493781512778776584) (lf 974919) (lf 974919)) (node (lf 206716105818200) (lf 828759099465662500) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 9003074054247129382960) (lf 2483134469)) (node (lf 88521357615247) (lf 1144027568137027662) (lf 88521357615247) (lf 88521357615247)) (node (lf 117111747322053) (lf 1144019866924613672) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 8707610877302113878028) (lf 1826975) (lf 1826975))) (node (node (lf 11476885643) (lf 3539279) (lf 11476885643) (lf 11476885643)) (node (lf 57727112224777) (lf 9371810759746200797200) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 7822338327135587500096) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 828752501322055700) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035244958226898321416) (lf 878307490117713936) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 26941055115281) (lf 7822320290746845429784) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395921) (lf 17181597856) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983758) (lf 1062946279820984368) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 954862087250813060) (lf 105564055535656) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107989973884518550) (lf 1144030862041055260) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1630359) (lf 1062937482117349384) (lf 1630359) (lf 1630359)) (node (lf 17248985325) (lf 1153029267752779812) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 1062957276547874884) (lf 1006706695)) (node (lf 106113677861009) (lf 7526956208386795044880) (lf 106113677861009) (lf 106113677861009)) (node (lf 6912811079) (lf 9371756731943835041836) (lf 6912811079) (lf 6912811079)) (node (lf 9445746397715736690848) (lf 855785093665898508) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 81000834017453136196747268) (lf 3440993) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416805) (lf 774702701744455704) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 8265096218100487585864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542600) (lf 1098979474081218580) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316510998665) (lf 864774695835664408) (lf 97316510998665) (lf 97316510998665)) (node (lf 7717953587) (lf 900806791724777500) (lf 7717953587) (lf 7717953587)) (node (lf 1008921229322191048) (lf 950356289807319082) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657384043480219696) (lf 1044939577892864062) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1253401) (lf 1144008871808172067) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9371720695450234617886) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 7674647250169005228040) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 1153055656166457382) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 1153035866970128452) (lf 40134926016521)) (node (lf 1400995) (lf 711647908646338576) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 7822347323339725979692) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 9003074034455920082956) (lf 1925315) (lf 1925315))) (node (node (lf 43431850270731) (lf 3441009) (lf 43431850270731) (lf 43431850270731)) (node (lf 15906218149) (lf 7822131139562495524888) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 1004417075240370184) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 101166076919844) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 98966985670684) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 864785690750451740) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 140751649783858) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547861) (lf 1099008062188847212) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307280490633) (lf 900827140743299136) (lf 119307280490633) (lf 119307280490633)) (node (lf 21475369022) (lf 7822320294045380313118) (lf 21475369022) (lf 21475369022)) (node (lf 1810635) (lf 9003074032256896827400) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 1153029268155433002) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3440913) (lf 1153025970023153712) (lf 1204363)) (node (lf 10478164980977407000588) (lf 1008916280780783688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 864790088797028392) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 936836692819181580) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3539273) (lf 1006739467) (lf 1006739467)) (node (lf 1324114368157466630) (lf 9371720687753653223440) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8560262142083443769540) (lf 7822347327737772490804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 738678309751390228) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892837519) (lf 3408255) (lf 13892837519) (lf 13892837519)) (node (lf 12819161231) (lf 7527082313574408159256) (lf 12819161231) (lf 12819161231)) (node (lf 5436465229) (lf 116009886548010) (lf 5436465229) (lf 5436465229)) (node (lf 8523735147) (lf 882798996190953514) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516071190675) (lf 864780749256523806) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577405107) (lf 927851479636181020) (lf 16577405107) (lf 16577405107)) (node (lf 1777875) (lf 1152999579059339272) (lf 1777875) (lf 1777875)) (node (lf 2056315) (lf 9002803831672416895012) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 1062950679075455026) (lf 4630814725)) (node (lf 105014032031887) (lf 1008922877850550356) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111478853765) (lf 1144024264971190312) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 8707628891700623392780) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 15944059559947) (lf 3473749) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234443) (lf 9371846788543219826704) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 8265069192104676802624) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 1153012774004375572) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605734408) (lf 954870333050617872) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 8265060162915189489688) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 1004399484933111844) (lf 5436416017) (lf 5436416017)) (node (lf 7449944145) (lf 101167016443954) (lf 7449944145) (lf 7449944145))) (node (node (lf 1677910023) (lf 113262784528424) (lf 1677910023) (lf 1677910023)) (node (lf 105565532881048) (lf 864777994169024542) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 7674584199774221926408) (lf 6510288981) (lf 6510288981)) (node (lf 2007277) (lf 9003074047650059616292) (lf 2007277) (lf 2007277)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 1062963873617641552) (lf 11208302727)) (node (lf 864779649745617040) (lf 9371630615761105649680) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13893181639) (lf 7822284272944942678060) (lf 13893181639) (lf 13893181639)) (node (lf 876647) (lf 1062950676525318156) (lf 876647) (lf 876647))) (node (node (lf 112711552835723) (lf 3539297) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686315) (lf 918817891967795224) (lf 11879686315) (lf 11879686315)) (node (lf 130305886871693) (lf 8265069198701746569292) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638249672) (lf 1153029266679037972) (lf 15638249672) (lf 15638249672))) (node (node (lf 114910844559501) (lf 927848735823216664) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308920467) (lf 1008893184392282140) (lf 16308920467) (lf 16308920467)) (node (lf 1008921229187940496) (lf 950373881993625642) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 1044942876427747396) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 864790088998453300) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341855) (lf 7600869293167915466782) (lf 8523341855) (lf 8523341855)) (node (lf 1008925627771322520) (lf 1044936277747367944) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9408965512754617893054) (lf 8707655929791062081578) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 8707908152260916215888) (lf 79791760605869319544422404)) (node (lf 55528357437477) (lf 7379409277394614468624) (lf 55528357437477) (lf 55528357437477)) (node (lf 99135754527527676485877768) (lf 9371900847131911159852) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1597603) (lf 1153002877996924942) (lf 1597603) (lf 1597603))) (node (node (lf 9961376916589078724614) (lf 3539313) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879669927) (lf 810731499300388888) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465358) (lf 950352989259120652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 1044925284241702948) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 107215269134364) (lf 12013723795) (lf 12013723795)) (node (lf 16443154611) (lf 954857684640038940) (lf 16443154611) (lf 16443154611)) (node (lf 134704470204565) (lf 17181696184) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 140753864228980) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119309428072601) (lf 927848738507571264) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953575609) (lf 8265060166213724373022) (lf 12953575609) (lf 12953575609)) (node (lf 2056415) (lf 1152999579327774732) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 9003074050948594499626) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p41724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196e135885710b2245448b884d10c20a0c32d9160870705f41c186b0a2c3029415e515f904a23cc428515d8c3a16128aac4f51099224e46888928fdb4494426448589be13a430641e7a2aa0dd40f386831b7e09ac1cc840907aa0bbc16f82f11b2a373c6f686e901421fb4242515b83e20efa8acc17d009206b28abc4dd0c1945560f3837522930b1c888c40907a91fc6374870a8ebf118c014468d8142035a0f3c6831b7e37440f382a70d1915ee20d856f0865079e1cd8dd104f21a0c6df826b19ea33dc3f88915109a0dd48889149050a00ac01f803b006e37a46d28d95083e05f40d681b503f2079c0f8857b229e199c3b0875f015e16ec014846300ca113426e860d04360e64123514f82fa453613c8360a2931a0c6df8695229237c2888c2790d0636fc16382d505920b5c6ca8dcf1bda02b488851498d0636fc348913d8f7e37b2228c6a10d0636fc015803f007600dc6f48da51b2a107c2bf84508fe337243f88dd090bf37bc35a86eb22791fc642f88570d0636fc13587f1052e197c35a800900b637bc6ce914d057a45228a6c6831b7e0b248a4c31d1b9d45163418dbf058e0b241628dce8fe31a0c6df826b073637241538298890b02843418dbf006e3794135884d090a0af432d86e90782426c6f68dd705e237441538ddd0d1b0e6c6e44485909a1a0c6df803704d645146e4848505120a0434882a7229a37b2242d1451b9221843f8885911d6213415d86831b7e00dc05e8cf519ee0d8c8a78ded05fa1ba4348909b055637746f58409229237c41b3836b0d1a375c6d28de90d3a0efc1ce839f03f212142dd86bb0db945266e486831b7e213401b869121360aac6f58ddd06c633d467b869b077e072c8aa8dd7076e0d943c8878b1b4a45243bf857f1bd145560e5869b0eba0e7c3bf85d70b76454e35d86d8a29f1a0c6df826b229e426c32c8298a29f1a0c8a78dbea2a317542dd514f854e45361788dd0a28b37941e091451bad452e34c86d8a293106c3418dbf006e23ac44586e9099e1a342188df108da42aa8a3c0510afe06d28a2c39b1bb9450e34d86d8a283014486d513f881a37ca89ec26f10ae217c14d80090579203e48b880ea2771cb434051398dd637ba89bc7eb00150d260938348a26b1fbc0055133920a23b2898c0f1225f1f0c3da80aea25b107c228c4e708a144ae20d86930ade10d2882c273009e0e3c14a46f38baa1612341c6831ba209cc37982c7220a0a44007804b1b2a0b2c16c8dcf222237b2435c91510d520ce0f08803900620ca894c60709e1066e3b8819b12071fe44815127883e114288cc41b086a1dc4448890191e62402379c6f3070a3772379c6831ba21bcc88c512184e6012c17a828ca23344646f891231bd21a4c20d8273051e0a4c17082f505ee00ac0278dcf1b2a37b46d2826f01421ba4267856f057a10d488ec85f122a222a88cc6a904e6446417b9120a20b1a9488e48f184e644123f6c7ed10be0af23fec7fd11e1449648a8856a23b37b4341911d1ba1448e13980530d560a4a346c68d099e1c2a88ec69f2239448634186a91bda37443a390a11bd6447e35b86d8a20719843fe88e88a1b1084032850d0d7e11aa379c69f0d4a440c6f546f18de21bcc306511d8e8e37aa152c68100520a9434080290f2207541da511b90b2245c430511987220a3a88bc4f51019445620f80530d561132889c41f00a61aac22751118dea0b12341c2eb0d063772413c26d05311fe63fc882689eb245442f44ef89ea17dc27748ef8e16035c477881391a2204a886c8110feb241444746b18eba0d82341c273221637a48868683070a0a3a341c04f1b4a012c6ca802b08361a0c34f86a50d5237ac6f68df1099e15bc21a888b111e1fb43fa885711da1ac46e786e905a61c2a358c30506060bfc6f78d9d1b921ac402d910f84da0a7a886c273070a0a32885c27300a61aac1485109920a213a883c6ff01720b12882c6a90eba0d840088294a2071d1c6f648e58fea239433051018c3a174c32850ff84de016c14d50fd923a210287dc69d0dad43e635187c48953016425450f78172183287ac7850f3643ce1fd90f19216243444048018d9e1b445e047ff921e24443ff8801113a20c423f859903bd43be48790ed91f62272875c6310bb2155432850e98d9e2bc2370c6cf17b51b7e37086630dbd439e31885630ba616ea6e0c2af054e3702872c6310a8a12dc28844958c6642f2242c495090a16ea871d0e30e961d2483250e3a0261d1480a50e18dee1cda86fd0ad0492437610c802889531acc14e44a38952168c25150db883e15fc35384508def1be437b860ca1b312f430686f70a2d435e2ee8208a1ab177410550d391aa434648c88baa19f087c866c8bd121a20e2865c83712322352864c4ad09a5431e39390c5924a13ec45ac8011169430e12d8b54a183166c2ca87caa17f18cc22f84b70a86144285ec45f0a2942ee22f86310a92144285cc6310a9e187c32750b7896e13aa85ac841123a20a2859c62f042a1e8411890b18f96212446e8924841b08342d38202a15f02dc16250ad839a085c12450ab8d361b5a386c70d0e261a02854c70f0e2a1a02853c19103bd429631485bf0c2218fa851c243042e06b2850cdef1bda1cf46e8509f8c5215042e58642a13b172c31d40af815602bc306509b84d60a1284cc04901d5) (q (ReplayFast.packedGroup 6 0x22c0428028a3f71dbc3cb51c1877a47028fcc5dd040d21de48c8876a3ef1cac8f951f5a272241a461c91d118616728f9c7890f1a1a028f8d13f07f547be2eb8584a3d724348f551ed8dbe1b3c7a551eb91ae18fa443c889110d47a649188b391f622ca8f3c7a50fb1479603a81e0a3c706341e78c0ea3c301d46f151df868e0ff28eec18f03b9476e0648e22a3b3172430a863ea3af1f9c8e951d58fc2474e3108652a3a306a42c251cf8b9a4736367879a9b2b0f7c10a8d948c77171c29d863aa397044485f51c98b2e11fa8e3c3eb048547160c68220a3871a7c14751c1840e082c02191bf8c6e0f8c8df805d048d46fe31b83e322d6197410b8028a37b044c85f51bb8c2a42828dcc10f04d145d643e8885123a237442088db22ea08ba8aec56322b946de85081bd11be08bc425c889109546d630f85530ca146ce30a85cb214207748d8c8d7235f243441651ad90fa221448e88dd1082236c11785e50c7d213e427822ea18f115425690c68fdf1fbc48d51ab8c6a0fa4121860b0fb145b68b68840a353172c3148215234f460411751a58f5a1eac34051a3809206b400f80f0a343159c3d58762a33f0444288519b8ac6466a8cec4530b75466e3118584a333158c2c25197886e16028cac4ab09e5464e05e8222a32303d411180bd02d1463e2c2818503b946362b18580a317237446d42998dde0a628c4c2130441461e0ee91858442460e42e882a8d8708440de86c3045d460685a81dc813b06f46eb409b8136003404e517f8c6a0fc43ec517d908224748bdc87d07f145e635b91778d321b6a8bac58f0c7d45ce1f686c4a2e31cac3988680a2df0fb43ec4cf78ac233da8b3c62d22cd45b648e88d29b2b18b46ca516b8c6e0f8c8b4c1d30485459e31f88d3123a3656420891b1b29456e10c8103048136962e285611b494526852914587ee44fe46d88dd110944f64699139923a246a898c125043d440646990a4a1b70a8c1db50a18b9618fa6f8c7cb1bdb246c48e8de990fa0fda6f2c3eb0761377622f84a69baf18bc1ec8215045d37462408dcf9176372648c8898917b243445e4dbf8ac216fc2ba90d3214936962ba81dd1b3b22ec48c882a9b2b08bc2cd87ca99ef15d445e890d19eb20e411048e98d6e1f5a436c1cb040d212646e884890bf432c110485d923220da42dc79710af236c46e8910909f0fdc40bc8410fdf247443e46c583961e3c1d846c38442210448e88348d0718c4880465d8432090a142c03f0509196e31184370b0511462e881e086c31b1436185ba86ab1e3c3ec43218cea19e40c0836085d309dc174431f809203c214dc91105072374418427f870e456a003c2a3228500160038de503ce375c1e08dcf04fe0c5c18a8005050605b46e886831b7e365416a8d9d024e377414d90a08627442440b429b9bca079c6eb83c11b9e09dc67b86f505ce42bc1d2824914f20f6489f8a9885331a6438d4283800e37940f38dd70782373c13f831704ee001489c427f800e37940f38dd70782373c13b80051ba21a0c6df826b1b920a9c13f8d9d063a37bc35a829910ae245442682831b2a0ba46f6869105ae0a6a141c6831b7e0a9c0f38dd704d60b5401b8283050a0d9c348913d1be109fe0028dd10d0636fc6e482a703ce375c0038de50782373c13580f500b60cbc14b86fb10ae216448a8917109a1fbc13f828306aa0a7c6ca8037013e0a1432e800a853f09dc05682e5058909fe13b86831b7e0b548a280ad1b2900160038de503ce375c3418dbf04d609fc6f883670d2a1d641e08dcf06060bfc1828d9d1b9237bc02d86b5053e215c42c8915122e21344368359000a05dc1448da51bba0e1c8a4427f8f7237ca079c14501d1001e3418dbf0626373c07982d11bda0b246e88007060e37241878def0d6a1bac1868d9d00b60b3c6ca827f058e079c6eb826b0f7e37c43ac831f0cc223a443d885d053d0c7e67a8cf7083637a4273804d22610c4e00386831b7e0c041898dd1054e3722079c0070d0636fc1358451120a218c0798dd1054e3724190831f0cb511463418dbf04d6216c2288307061a0c3c6e48d9d1bde016c35a829e88a3001c3418dbf1ba20a9c6ee83a11b91001e0f38dd70d0636fc13580071b920c1c1898321063e37446e78def1b3a0b2432c8863120a213c86d429b83ce375c3418dbf05060d9c6f8826b050a114485040078d0636fc13591671b9e001c6f686910dd20b4414d890510c60af40018009050a1fb414b429b84d6213c42d828500020a5a003c1e71bae1a0c6df800722d2459c6e786831b7e0a0c14d884d1b3a2454192885e800f459c6e781e71bae1a0c6df826b05923744186830f1b3a37bc37586b521fe215c42c8915122e2134471916b0f7e37c434a8759050e001c330516b83ce375c3418dbf22d30d9c3df8df0a2cf1a0c6df827706020c6c6e88def0d6a209c42b8915109a459c16a82d71b2a0ba46f6516783ce375c3418dbf21b70a0c1b38df10f7e4282141c6831b7e09ac1408283005600fc01d80370d221a546f48da51b2a37b46f884e721b544e685082e98dea02b417482c490c302dc30640f3861e44e43418dbf04d60c3443040ef81de003c07951658d32458e35e86d890c345846ce438384f20e0a32dcdef1b3a1966375916083cf079c6ee429b80b609ac32d829b0cb2197c141915522c1) (ReplayFast.packedGroup 6 0x26c2933c25921d549962138478a4c7065c11052618c4e189462d842718bd33de0cb8cf6a4bf1d948f747f7801623443fb51b78c2a084431791b6981f1dec607525d837a07728f7c5630c4a47ba92dc6d10f39496603981e0a4af2a7c0648c74a4ab235448c88370445494e9048204a48f1b54629cd2b0f3a1e6c7a587650b2e11e421283bb18a6491c62f85d70b0149460de8c1ca49f072c2dd524d81221774925c1cb0409492605e821ea48f15840cb876f0ae9491642e881ca48711fc920d0ed105d48fe485890d218948f608990baa4771e6c3939239a436243a91bc6df1ee5208e4448822a46b208447d888307f948ce48e88aca4631bdc35b8736a45f010407441e3a45e1d520ecc1e30b1e0762917d13911e948b62f785e3044148ae1b48220a4530774913d1af110148962b085c3032e1dbc30c8574a32f158c8cb52238192148409d465b8ac6196a910c6d50b9a01dc22a852708fd487e1a183fca43b18a48a291d8a4371d5490cc8fb11f1485e31387c4a3e318a48ec91d186862d8a57ec62915f9469e21e8580a18b22041fe4c1d83ba07840c2818d031e01e46298c5f18b21bce2b186250ef61bca608c5c523b9303e2b1862523a12eee368879a96c7236c46e888507f92bf68f891d8888b047c62e4203888a080c6088b6304aa2eec108862f04b62bf40de85d108060f3c8628c0f183a06341ef91a69823304422286310b2a30743c787e10f4a45ba90ac18f0441213e317884ea4270eec36252118ac6474240bc3d9037a0fdc40b8dd6a3c7460c0ee50b18f4237c61ef8d958c5a42c2307c5d10c1d165631687a10b29306e8ff8796983318b46f84445840611142018c19218a307260ccb63088a080c60d85c90c521854109863f11a6235448e89191b2a20dc5dd8221049a478c57e4c178356068c0144c1580ea304e367847e9517084c8e249b58b6e16d41d849b18192087a2c2c4b70c19111660d862918222d8c8ec88d7121a226c46a8919106e18549088c1d0f1e18d42e487a507aa084c8c48223030a0fb43ef87d90f721eec3de914507b22eec39a8c170a52111457e818f0b0a30642cf85d50b12304c21284550d9e11e2222c7310e56074c05e878f0c6a080c4d889b50776092c36283b515160d74150832301921a0486f8249182a111430484f2a423306c3148c1116c64764907c8db11ba22141ed83f6a41b1dcc340485b8b9242943b7885a8c1f077414d879684072d8c109860f0c62080c8eb83cf0b7a174c6078c19075f065c30c876f19ed0eb61d685b9075d183e3078b62a39347243c950b1a16208ba862c78f2189183e1018c1b0b9218a430a863f11a624743078bbb1b2a30748f3c78f07ca43128c3c1cb0bae081a862c6350fc6479a6cac7a11b29183e10182130b9218a430a863f11aa246441b860f15fa478c110460f8406074c1de83cf0442303c0c28197040e175c60c4585830a063c0c68c19181e158c3bd85848b2b1e141ed8df0840730449078afd040618c45b18595177618bc10881bd136630642e991d50c1e307454583dd068e36868be822e936706f410885d10c32063c8c3460f8c5e18c43078c110ca2475460e83dd218916569078afd04062d8c2ca8a8b136617642e98c130136306403a818f1b6236848c8c387077d26ce9068c108b2b080c608920f15fa17445b191910ba6306430c818f231220dc48c887f1056247c0ee85951365483e9088bbb0c5e080c318860f0bb6194460891d5183a0f7490790c58f0a146487585530a9a304c60a8c1708aa12b439390c50f9d484610185db18224644907ca8b241b18c48ea8c1d241718b43c283db0f420d1c8e3c7cb0fdf1fbc1fc51919822080c307863121d6304c36f86cf23aa30741ed83eb1ead080e5b18c11183618a48ec88d311b6247446e8841123622141018afd136602745dd49b38c6e074c8c8420396c6306c60891c71776080c54589af8c5247643f5c8db11ba22148ef4203824608440e586291822476446b890d1136236c46e888511aa246441b88d3123a210430a85c9135e26cc9058221044602f401a920d0406081c03480910bae304c60c818907b2375c11883f90b32070c07a809f0666002c0b787eb0a32245423d880d084e034a906c62923b2235448c88370422185411081cb11b6237444289b507760fdc60783d707ba065c60e8c190c6a1e3c3d287df0ac6175c39a8731040a16ec048808508d5482e31491d911aa246441b86152413061411051c796c6304431b81cb0c52476446d88dd110a234c48e891b23234644123810f23be2a2a8c8c3d707de30743c287a10f95183e3108b631822183c60d862923b2235446d88d7123223744868837110a20b48c88a8b238e2bf4904845107fa0fdc09783d7044645a41088bbaa38f46445b18c1b0c52476446a8919106e072c8e38bbb04222a2c5b1860f0c4e3054902c0c9044546465b18c1b0c5230448ec88d7121a20b446d88dd110a235448c883711a62474420860f240a2bf4904845100d20ff41fb833307ae45a45dd8211232208b28b4c5fb0be645a2904c1b9037a471c5dd520596c6481460d52078f1e1f7a902c1cb238e2eec108860f136a189c3128c151832480c0c28197181e0eec103820d0bba022c609844b084e3d1a901c62910be4762900c09121a9471e2fd85f3238d47fe8688908a3fb))) (q (ReplayFast.packedGroup 6 0x2204486890b10fa2474420874f84060d0c3d286350da217443cd879d0f02166c3b287d71bae1c743a787030f8a0d543108bd4a4af220c47d88f91102243448587a50c6a2c5c36886210fc2193c28c875724ae1c0c2c687c50eca1e52950c62f037a08ba94ec619031e4622944c35504bd495e31a88811106243447d890b11f21e6c3aa87810e3a1f5a923c52324d5481629d8754a38709cc8e14c6d888a084c62e92470f4a31b43f0916e9b2b1b4493e4c6d84060d0c3d286350da20ff444188fb11f231b41eb83d917aa071c3c787df0e3a1cd43aa8c790a5a2a74125928898db0ff4440890d121621f448e8841240a2f54636835107de36548065205a53a375a636c7a5038e092c63680911b2a4352636c2030da218d436f8c6b0b9a1e6c3c083ef0fbe406c188824698bb11141018c5d18d947768d781e098db31b48f88e490bb248128e3c7850c5a1e841ed91c698db47c472486210b2a2c641a186d10ba20ff4440890d121620b43cd879d0b361d948ee81dd18fe06148cc4c5d888a080c9288c6d0bb6177462e4c6d888a084c928820318da165464083430da21884933835124ae093c5eb929f87b2213c94ec58f24f9495e310863118b2495c3284c6d84061b7c62e859518da0d0c36885cd07fa21f4440891d121a2104485879b0b36375c5eb824f1b2a3d2a8e3c343238d4a6e36a879aa4e71ea43d38680a4c3151c2755251888a491e8f882029137243444d483f911220fa902c5d30b2a2c646368c7f00f2474e30c818f232b07648c19188953701e454d4c5d98ba31aa8b3d27b03c1431e0e3824b01220812724c595190136561dd83d498c7146c6394c61870e0f5262ecc810daa17343c287a107b6316e3cd890712372474316891b0f95316631891d2983b1854607c62907b6451431f4bcb90ae1e6a586d1af03b12a6630a87a104260f7c4e2d1671177163c456c58d1b29111610188ad161a174445d8c610da2111463187a50fc22712222c6310c5a1e843c2879b120e247448d87cb0f920f5c1ef871d0e4e2f2c62e81d3023e111412482530c12392428949c5a4a20d545e548bb961a18a42e886d12376236c46b88dd121a2444416879b0b363072456c2130406431c5e5862f240a22b463086d10fc2318c3d083df0f0a1f2c48d891d120e36542c7879a915b431c5e58213040618e430a920718c618d436881cb0f1e22b41328a9906a215041a28f331e6a348c36f84890bba16ea456c213218e2f2c30a920718c6080c2e4862f0c7e236c46e89110da21e3c0e588fd11a6247445687a50c6a271462e852918be1d543a6870307da1f7c39888bb18b217740488c0f24e613ec25584ad18b615442758005221610e415986d91f71303e2fa86270b76316c22984ad09f522ee10990c7179618549038c63138a317429482030da21724317863f11b6237447e87a51222317c3a6870311ae243444d88d5123222ec469891d115a11b422a92990dbe13ec2129261095612b46078c5b18a605742754c5f8f1e18d438e83ed0fbd314e3a684fb0e064652607d2470405271610990c7179618549038c630f1e072c31a89c50bba024422f854b094e16ec250869d0c021b64397850e938b084c8638bcb0c2a481c63182030b924814317863f11b6237448886d111ae243444d88d5123222ec4e28c590dbe14ec94c842524c2314c6078c5f084e316c2a384b70f7613aa607c78f039618d42b185d70b0616042dd8c0f03e2068435883ed1369314e9308c52a5331b4494bc47924e7165c3cd5205a18e2f2c1098203252e318431886210da2176c329864f04b2146454c83451c92317407c927318b242e462d861b2446207448c8837240949ce03b92729c93080c54c834506a215242a286df18b603bc0648e48a52f2f2c1098615240e318c94ac7a522df18d43c7916ea40f17243d083df22cd431e8638c63240e31843f0928ea40f431c63187a50c6e080c31486150b921b449438a990a820d1431f88db11ba23f43aa871d07de481a943c1c704964a1a8cfc63708be152c8cf52878c6e0fbc94351eb8c6e47aa949c7a506a94a3636a8077084e1202934c5d7181d0d5631b83ef06a947ae1f88242a18f071c31b82030f0a47ac94986210da2176c12786510a32431c54c8345088a246c48e88f50eaa1c9c62e854918b2173403b9268888b1e8431686370f961f241eb8727088a091a863c24f0c6e176c32885190f4218b4933928d0a9a154c62c87cb18ba431c62d52938f8e1fa285ec63721794a460718028a17b047c85e45738ac215ca8f5c78504064a3c63085c90da21e6c30a862d23d6242a947c6370c42176c1278652a51b071c125928b8c6e4a261eb9287821e091a21ec581232e10f438d5285831a48a691483fca507063430c92818ede369293fc619031e36926d0c62f1b41495e326854f01de495c70b527d8c5e0fec43e8881123a2434420890b045e49ee2cd879aa4f3217443f527791ea1d5293ac6d1206549ce910813d24e3226c486881ea4db109c83c5251961a084411486d10ba24944415882f1062246447d88dd106e2274488926d0fc21e6c3c28c62a4db2c342e886d10c4249b42e98c5f24df186490a526d961a18c4329864f04be14642aa854d18b2317403c926b88aa11fa934c897103611fc09e813f08a6115407a80c918ba439462d49b18c36) (q (ReplayFast.packedGroup 6 0x13f2981c0470895472636791c8a187075486153018226144a940d197086e4a0297fc11302e14bf60de821104594bee8698570a5f31ed430652f78c2a18fc10888d321fa08b297ad0b504591346213857309a222fe45488bea5b318443b792d8a5e715cc86888d50c79227630b8427113a15ca978c5d3234122d627d874d116a23f262ec47918ba1342975d2eb0fbd304e22a8c12a5df073401452ed8c12145a975c71d0a014ba605d8028a5cf1b3c7b252e58ef616220c1c35b03054b8e353844ca5c302f407a816aa5bf47fc2b852dd896e143a96dc5ed09f94b6631e90d30ae94b5e0e68182a5ab442484d5243a4860782969c85d23114b463d287daa2eb186c0c78c11084e45d2465c7f711954b063f092c0a59f1e3c3ec52cd8d3a1132965c73909f54b262ea9198a58f46bc46285d124f630426cecd9d03b54aee95d8792a58b1b3c2405297918a4a5c95a84250eca1622956d2ad03c14b0e02986ab05294ab68d792aca5831e3c95fc7a50fb14af642b8642a577165c23c52b58d9e1e72956c8d70c854a5e44d88c50d9e4a5a946c7a50fad49d62568c5f09f5481e25684faa3b3185495a51bfa31a46640d5844ca367014422647f38fe6034a8d6c4b70a2145d66ce8572a2c313ec2f68220a26f1c9c27d51358d3a11223f9c7f310212dde2228b76a267010c0238582a233075403085baa1bf041c01450d98c3a193a861c1cf0051314e3158c52a16718ac95650a38bae44ca21ec563087933de30c8cf69b83074c8df4dbf8c5246ca48ec62923591b0e31786c2923318a48ba49178d2644623ffc5cf0ffd245631b90de921b18dc851490b842a481a482c5c1251923ee1a1927491e718446df48e78c664362471c3df21650a1634b828491c318a48ec48dd84da458213fc40b04fd23461568dc089530ac42544889849e430a118c62f04610a5e13682968c8718a4321435984e20d6215ec26f057910c620d84308867106c219442f883610ba21ac41b08690a26135828889fb18ac27e45758ac215d22b8c5610ae1190631486408f9718b43e5422d8c5e08b2119c62f04651f3631687cc8f9318b43e447d18c5a1f42281c62b0a051406315850089f718ac27d44ff8c5613fa143c26b050d0a06135828090e7222443948c791ba231a450c8dd114120f646e883c8fe724143f948c9922e2322467c9172269223648b888c915323ec454486791f6219a410c8fb10411676486859c918b243448548a39232228a452c919114921c648c887090f724744624875923a21d23fdc87b0ff5225643d88949033234440c480991a22022412c8f31049198648a8660919b245489b466191c21982465c8e70cc1232647186608be3233c2f848c7919a17c2462c8c90be1228e46585f08b3b23142ce48a1918e167225ac8a109691fee45184b480171fec00547f38fe6002a95cc7851be31e8410a8df0a56f1acc14ec26d053918ee314863a845f18bc11752b58b9618f6314863ca3af007c8a651978baa188c8cb51d5838e090a3e7c62d0f9d23a631288e88f1b18d43c651b58c6246d2863c5dd218d197631b865ca34318d48ea512b8c62475a478c03d2255196613786588d6309e43584381870223c214ac27305290a4e13982928893107c224444f883e113a3b1c5670ec542be13b90ae830715a40c1428f84e60a3a148c27305210a36139828c8cab18c432a46538c62194a328c6310ca1193e318864e8b13158c2c445838ac6160a2c3c5630b0d130621184c08897107c225444d883e1132288c6330a21195e318865688d7108423542c584ee0b12289c6330a25143e319850e8a2b18cc28a45178c66145a3efc6350fbd1f5e31a87d68fb718d43ed42478c6e091a120c6370481090e31b8242848b18dc12247d98c6a1f623eec6350fb9373e2ec8dce8f131e248d0510784ee441a85cc5d9217142b631b90aca5670714102528d8a664a32958c1d307d6092631b8248a55f11842dd52ad845a17b427e52ab88be152c25351b1803206ca84ec5cb0c5207848d8909ca55312dc27851a9837a46a2953c2a30d8d4a960208092a5470fbc8b452818f6e13ba8d3c66f0db123a62b18777234d1e363c688e8a377064494045818daa16028adc63308be16ea899c207041606848fe50a18c6e456a6e7c6310c3e153c3284dc9868a1d52447d133111d22ae46e88aa98bb372445248db8422088244ecdcf08f120b631490a111b6235c46e890d122220b48b348318c5246ea2c0c56300f2174462e859b0b2e0784417883111f6237444e891108fa1e7421287650b01494647d8597113a11fa8c7c103021200a28b3c5d100f21b548b351538946128434d91528c7f18a431f4c6da30a076262ec5630ba21b5447c879b0b32243c48888fb11ba2274418847d03b210940c2858291f3174403c86d51083078441bc29b0f351d3e30f854509d511169288c6d18ba1114101918f0b7a0d0c95186d107fa21f443f88811106247448c890d11f6210441b890b105a23e494e879b0e9e166c3f0845118fa01e42ea8c6aa547080c1a185a50f4a18d458b87e10bb21b443ec87d70dbe495e1879032a31f11141018c5d18da49441a183fd10fe220448c890d106e242c4169257253a4a8c3f08c7d0da217442b186250f361e742cd8765231d4a8e222820318da3174928834307fa495c44188fb11f2) (ReplayFast.packedGroup 6 0xa529fdc76f0c2e4dc29efc4270ae54ebe3cb934d90ae18f298dc5d1118a46bc3cd859b03b93a1643989129bfb17643294d9b9bfa366c0978e84a627150432051318c2a434e2e493b691b7185446d50b18c2a4fec4704d9d8192398a5e8c21304452a7610983ae9537434c91241b780e607620d8c1b7002206c24ebc8c110e60dba4e9c0731535273e99286809397063c6df49c9823e42fa498c07318d902fe30c93fb2149028e9898b770146095405f8bd323ce31fc4e38b148ff7003c04a40bf96ee028c12a93131262170c3c287fb15d602fc3d083df0f964ebc49040bf8ede02fa3fdc93104ba09543c285c30fce188430c818f138e29e43fd857521a224243c986cf179a176485c864f179e15240648bd10e4e4d323fdc76f0ff5271e3c28211037a42c2498d1e704aa097458c8a9f17ae24c43b7899d879e315a498c1bd042217140c786191b3a15d445c88c121fa20fc898822c81474c4c5bb93df014631f48f38c7f0f0a185431f88d7118a4f743cd471f831a36fa051cb772626028c58b90a511aa434491280bf879e2c2a051cb7723ce4c4c9ef871f04a2028c54e8c810f0a063c30c93710f0a274c4e7818f0ece1dac05f84b583b201cc10140bf8f42084c31686190ac220a4415913910f621743e484b5043d028e5bb931327be479c38f8251031e186485288d521a215d42b98693214a235446b91af10ba234c314818f1b7e0764963859b037606fc03480330d921b3c21291390c3202fc10987a10146087c3e48931138e032439384a31392150c4e540bf88362a7c4eb8213043e002e06480bf086222540054805809603a238fd31316ee479c9ef82610e3e2f5464081bd0f0a4c6c1e78c548e3f063c5bb91e70c32429446a90d10aea15cc34987670e3d1fee1e78bc88147106c89c86190ac2084c3d0821f10f61f2401c80a3098a1fea38fc4250836429446b91af11a648cc091818f1b7e07649638599037606fc0de806900661b2436786d10d9626745eb8bcd00fa128c40285190a961544466866117a22f3c257871f09f523960598028896b032405f87270e461c7c47284b48ff71c9c38f87faa20712dc08f851680d7440c035800aa80b141c2ae54038cc2222aa00c18f0c32217a9ffd0cb10614ff60c7861910624fee46a885d11b5217e42f8830a54b017c95253f9884618329fbc07702794fc646f882302794f8e308863ca6272ddc989825516a22b5c5bf81bd23ce2e0c3c2931b079e2dd2989cb8115ae2ddc9f891e727be2dfc5bc86110a7618f446988d7118a226c8d7931327c54fd62dc8248a627150498953f3854200a29f8cb8116ee479c5bf8b83214a234c89c93e3024609840e983e30f0a1e843e4871d0e4e2df408f845f25da09229f1d0fd17062b5c9b693e2a7df012c14a53ed8f0a1e5a9f5c6ef0d014276039909ca7d3443421853e78e6a1f7a9c0c0f9270213fa9f2c0f904594db610a936ca7c729941288b50a7c30acc80c53dfa7be2c542e58c7ca7bf17142df8b16a7bb1b4410153db912a21529ecd0230ade3b3a394c72f0e521a029ebd199231a1f140d393d58d4611329e0c7d70fb21c741eb93c10a014f4e10c811704814f4636785cd0f0a12b422a872709f64f0c45853cf842208ba9e6c46b0b7522fe2b888bf09b14f2e4558924a79315c49e3d1ff0f254f16458892126454f0e462879aa78322dc42582309143228448853bf884a13ca9dec83521fa48cc9c3d38704594eee911873d09ad4ee646d93b7a19618fa9dac911231618fa9d9c1c9012d4ec605480e8a75f23143cb53ad8396082a9d5c45f0a1d4ea638692730f894aee462889b25754e9e256887aa74b013422553a38b72081a9d0c60909e14e7e22a9206a5e718442df852f084e4bca9cec44f0d4613c29cdc2492733045408d8028a72f05a427983330e061d5a9cad16d0c794e4e280939182561d523fdc7fb00154e3e3559126a71b16e4105538b916623629c4c1c704154e1e2cc84fca70b147490353838e4e140427f8599270317b4116537f87ae1c743ef537d8dde1c6a9bdc42526f31d948c65377a66620aa9bac7e125254cce0649332a62701d49894dd1884e185c6e88572a6e703e44715371983615d29b7c71d0f914db61ef92a0a6d70134226536988d2439a9b3c4fb23d21f229b2c5b904854d7e0e9935ea6c7115407c9361216536766ce8574a6c3226c23f46e78dce232a9afc3eb04854d760e9878f07de0ec29adc425030a160a9acc5cf0eca16242129315a62a11ea9abc60709e54d560238094a6a702f427953518f1e0fbc3ef534f915220ea9a6c8b9118244e441f87c90bde087a8bfc7a522fd4d2e3c29338a69302549a3c01903594d164598846a68749cc30653418b96064496c533f8a0e1f7a99ec1dd2677166c3cb53398e4e1f2299bc6c909494cd6023804109dd4cce30d885d114a087c998c5ed09a54cbe1f583aca65b0124074532b89721a02994d2250ede306a993c4b909d54c963c5835d0ec54c8e27d93218bd61f2298fc5ef0f9503b605780eca63b1f8494a531b8ede064430750d98ba6436298cc7850f914c5e00f81ac8307073c0c150b3908a22c485953158b320782989c5cb0d9e120423f85990b2e076c988c56f0f254c3e3818752a61b1e84985c7850f95142e37b850b09814c2622f8510a60f12ec276530588aa)))) (q (q (ReplayFast.packedGroup 6 0x374c7cd82a91f8d54be308925527c554b68ec90cb151554ae0e983b4aa5327ec2138a06aa4f28c45118427148554963c2885a820f041c25f851089a3115430d85cf084e063c2b9889d117248cc26855238c3a160a1e2c57f089d0f0e1e285ef078545b62ed91a0938b08444e2512d8c8245b411844a9809a1a8c896426d84da12a2a90c15706a14a960ab92a4aa3f017c049551d84ee0b1433b8028aa37004c078551984ce34e2a4ec04b2939349668d8d2505923482a8bc69f27e7012c14845b38c6216cc31b85a127e6081aa8acb632149543668d8d3105ae3492a85c2b505aa080aa7dd50d2a160fcca7d551385b63622a88c21525415436a868d7eaa1f0df41d8550d87e6539aa85c3f30c6a18c43f48d38aa13133c63254e5a9ca0c9a090c32d02920482a83c1f104c553ee1dd94faa7e709940aa8208857f0afc9f9550597da109c5f35503876e0dd41da55018eb205dc1ac54ff8dd20af2a7ec89b24d521060de8840a9f718c431b8262a9f3010c04b54f7824a015c03d54f5a9de3602a79d41901a153c6308890aa9df18d431b94ef177e0f7c61b54ef8c6a18dc1ec83db178d536e02c94daa9db18c431b816104c953ae05282bca9d3016414e54e78c6a18c43f454e58d821cdaa71c84d224a209aa70c6eb0579537e02d829c852f21348928296a9bb0eec10554db8d6a0a72388c7110d014ade02d92b6a9b3084430a821ea9af1e1447154d58b92190a9f1c5bf27c5534e92a8640a9a318c431b8264a99f30d4618851d185d45568aa82bca99b176c329543387ce50cca4c8092a9970b24a64c0312135225601b909a901701f444a880aa98f028415e543387ce50caa62c5db04b246d2a61ca27144a00a2a60c5db04b6081aa19c251286552fe7d68365207d332629a8cc8a97b147c2928ccc999314a429d8cc8a687189c9a154bb892e1a74023844ea97316dc2468204917f170445f40b182f602c401454b78b8e190aa5acb27232e2ca2a59c58b0b3218f48b6822ea577173436792baa96314a439394af0f9216342cb863d271613eaa57c923124a22cc8c584fb0b1618f2a56c5d70116069c10254ab8c2a451431f54a9a0be40443a3905c85c71bd435282e30e353dd636886cf18793ce67ba8f390e8e3dba8fac6cf1305449e3c291f49f03189431391269b8f1b4461d4dbd8da22da26ddcdbd056a0abc15c8dba9b7b36f415b82ab1b8d36f67c08dbca94f00440754f0f9b6a3c3c1548efea94b010c04c54a3869e03baa50c00d003206baa4fc6cf143d52763528290a937526c29d85351431526e50f8525146952661268242a92f032409f54958a8a193aa49c25b22555246354828e9f3f1dbc7cf548f80960a32a46c6fb053d4e560938133272a08b27d3cfa71caf4144a038e569ca30b2416682cb1f4640fca038e50a91702bc99650f98c4a1ddc87c918ca913401c80683c11fb13efe1098cf69f3f48940cb8373918221cc1b94f939f263efc1668f9e9c6738cc7df82d91f3d3bb61b38eeca90f3e8471a82d91f8152161e08f2aa907441c37d9481a15e183280fcf9506ce0b5c80287bf20013fce7f9901f05920b341658fb520e2501c732534da69a1e6aa3fc2d11d553e061588f80a8fb17243688bcb0c7d4ffe9ff8a8aa8f7402c7d282d7209951e600f81b4a08302bca2a80e89da34104768836b1f4551de352828ea8eb01240da54738c36033c11242278c3a174c329421d843a17941134a578a8214d452b54718b9218faa37c6130c7951b630985350c7951ae02680a901d551a60278588a8cf013c0298582a57b03ec46651cd8b9214ec95e91cc83bb17440ee53238e4e115499145eb8bd613eaa32c8c5239d4f2e256872709ae4f2c3e45461a31a51848cc5463a33246340be946180a206b270dce1b1df2501c7ac51f58f2e47d43e4545f8aba196c2ad545da15a517412489150c12119c288545d8b6e074428884bf0051516e28a85130b6e516630482488cb7175432d54578cda1b5aa2ac049009a160a8c7d43f231e4376a1f8247048a074486e5453a3e61f72a28c105289f042c01454078096501a8d2d1a523ef1f648fb87daa89b172c31f544ba05604bc73851ab84a246aaa24c60709d5511e2d385b7094951162a884a2821b119c08685109f1f0b5c7c754438fda0a72a20c6750efd50fe10b81cd048550f69ed8430a5af085c96b543b837a1c7a062c71909e5002e062800aa3c7478c54554398a0e156aa1bc04101d550d625684fea653170c99452ef8b860eba965c1d125dd44de29884ad08aa44da268c531095a4b2c2685433821e0912a10c61f284150c60648e00a85f153432a53658b86173459b43e98fca0fa28d5c3e71d0b043c12343e987d2194c2d285a723552286450879a86df3a141b743e98bf617e41f4936507d21f62a16c18d1d6150ae1f382468caf17642aa8656a8531b3c64b5427831e3ac2a12c6cf1ee5508e10892a0a843154c32a541f8192186c1114c1b983615c2a0ec6750e35506e260860c917f185c21388bea11706447575049a11641241b38fbaa833442440854178b4e194a8d8c00d2361505602794138d520a52a08c3df235150362e4940ca30306f48c092a0a81f178c31f540d8b8617445a446bb8c2e15d2244c499091216ea35cc6bb0d7216ea6e8c5311ba1502e30b9409a3fe15d2a03c6a505f2) (q (ReplayFast.packedGroup 6 0x165c48491ceac9b1e14662564b8d9e320a9bdc4bd0e5a0b04380479d918a226c3ce937b08f1592630396478f1e0fb43ef56458d9e1d5ab21c6c92b4957d62e8878507ba57d226bc53901961c2426b51359eba44d47b252519082494441753458c5e4d122c8c591114559063c787d6a68b12b407c8521268a08b42c8963f9146210ab1ec0f5217558ee2a68682ac7301449ea56378f1e4a32b1ad2b919194a7e1a186d1253d58ce256923aac63202403e562f900e01f2aacc7652ab158b665f84ad0a3e135ab15c7790eea45c2b14c7772331589e2a58494ac4b4ae466356238e9a22d447b859727855886256923310f6587e2c89206ac3b0f641ef8cc69dc70f645974ecd9d9a3b9c3a38ee2ac3719a433886d6ac331ae436b4e5da0ca39742679054ac2f1b7c7b256158cd619cc36c53718b864dc2b09c3b5075a1e2c8a656119a9e345c1b28d78ac1f2c1403b8a5aac1b1b7c7af560b8d9e57fa9c7c053271d582636895feac0f1e14ab256058daa01e46fa5603813636e2b00c4ad2476247aaffc7850f420f7c62d55fd8ede0644a05d40b24b557ee1c595f9809e0a4aafbc7090ead57d63cb890721fa44e498f92a0abe7126c36f52ff8a964bfaaf8c04f2b9957be3c8878b215157b636f8f4aabd7174c8ae92e32a45565e3849596abd31c24af3c33f0196392a231c46322a15076333941cabcb441c30644d98dea0b1226ac4d50bc21362966c4912599578e6278345159d57861cd8326abbf1a9414955dd8f0a06f447c55db8b4a169c1d8460f837a183aaecc54d09814fce02e8092a59f1f941f2c3e5259d0bb635482ed27e5575e1d683b5039e4532aead01920da1d0483355d38b421832350c6a10d461622ae8c5c30b9a335aae7c06902e157363528294ab97044c24a55c98d520a4aae3c7852b555716319845f22a1570e837840b1efd57063c288f8a5f71724309876f25f556fe1648f06ab7b0f7c98642bf865e0afc19655bb8b9218fc46b88c5235e4cf2adcc0f92781041e22f8106a5f714bc21392fb0c7956de39a87df0c0e56d6289851708be157aad9c60d0dee1cd426054418cca510221ec5d5087956c6309944cab5f44cc10255ada432220aad5c1bd1be156a636793c2ab4f1dbc96f51bbaaca166c8dd55a58bb215246ee50f587ba246c2c790f4a53f085494f55a386860cec1015345895a03e4116934509f937a61a1833d040523261ee8de921fa44e446455a187ba213c2f78c18ab3f08541ec8da0ab2f565c7a651bb8c2e46eaacec79108ca439a48dc78507ba0fec6d0887d0bde246a464c3dd261617bc95047078e0e1c14464559b87b656663f79554ab2f41ac326905eab2b17443cd48418ba22102ac9c21507b245f2ac8c8ab11f9563e2e68617084e1dbc9e4558d8fc24afaac5c4552ad9562616286650529561e21085650b7556163848752ab07184c31d55818c6a158c31287a5015d55fe06d80e100514ace2eb81a1256555f618583070fbd542e08582a12ae13fd67d8901920ce542c7314f93a0b641ac2678e6285ff0c0417f83b48d773e4c35d82d705923ffa35dd03705a23f821b9c3730d753936726856f1c0d3f767ee82d905963fd27eed02105a63f72a2bc66528ad4e8e2d293a2aaf707240335579a8ee0a3c35487c4aaef109c36a90789c07382c70182d71c0d55d613c8275076555ce2d58567229a0ecaab8c46300cd54fe04895452a7d47ee2e191fa959314e429a851f159148ee2b08617114536f64c6898f0051020e3678dbc81031e1491d40018102000404154dd839653723cac7950b1a1e72ab7c7270f9e47a4a1a52df8c2e170c96f52398ede170c1a186d12472496a96fc6cf084e4b7c3ce4c1b8b9a185c213876f1835505e12282470bf6505a984c1130a964c22ab6c7850f421c9c9b3556b8f4a1f648fb85a521f155a619e83f4aacf17642a48650aacb17440c893faaac7091c12285a70bf61942ab0c1d307d6091aaafc1130e6a1452aaec54d0ca2168c2d385110c120902aadc61727bd52a6339827504ee19e439b8328a1c7438ca5452598ba249626e8c5c11ba155662e8925a816b17dc05a52d98b924b6244ec5c111394ad62e392b4a98f0b2ca6354bd8a5252f2a65c2b3299552e62d194b8878b1a9c1e255578d6e452aa4ac61f292952660e39498a6cb011414651eb8ba24d92142c1d323d509ae1358284aa47174ca9154938bb6524a1f4c25507d150561ca941491d3175447455558f420f6c98554c1877a072ca6055538e4e17ac3e65551832e02faa9ec3c710f221dc424891f2a7945f68be8230aa9f18ec29d88d924321d5aaa6c25b044d45462b191508a17148c22a84fa890f183405ac0b50a150186030848708d5552e12581c7041642848fe54b18f4252c2aa4c7e7044d551e08985569f37107c21086710cd217547cd55458ce219a436c53cb8a3e4f2a3a7c41f08461d3aaa1c5d30c3a4632aa0c423084215340898510a103107c211861f0aa613aa83fc41f084219c433485d90aaa3e6e36c849e9f0f187c3294dcba0fe409439e90809b771b3c4ad48d19b763e6c4688f870566372aa9fc41f08421774252553d842a54ee1ef87cb8f9654e62cd822eaa6f54d47f582d71fb154d616482d1202954ce31a85650842493e3c7924eaa63107c21080910bba12827e3ce451cbe0b3471d4f9b9b76) (ReplayFast.packedGroup 6 0x43d2ba5c5cd0d9e5a0aba4c2110b9a1b3c1ec9682ae8f18e4ba2c46d2e871b7c3f49424ae7b06148c452e38b064b8c8cc50f5ae7a43d44c4974316e21884a6285db22da19445b985190a9a2dac9e88b6cae87262423686df0c72020c7b983d91eae1fa2ba0c7352e5d5cfe46988d721fa231493d822ead070fdc42796831101316e3c28c5aae7b43d44c486d508da1b7c7a583bb06863cd41a683d4ae77189c07287192d755ce6027828cae6f0f5c9f35731a2be0a2287ad731102e43d42ca8b08a1eb26242e686d521ea08441ec834324f943d64c486d5102e5cc487a8ae6ae6b0f74b99d71907ed5cc64c4846d2e621f8491b51ed877e47b2b98d73113125cd494f9732ae6b1734a555733902e2c1ab98c98908da1b7c04183d91eaf0fb47ab572f8aae33247b24c438b9a14eca5b88d7118a226c3cd85970f0611e423f8033122d26264c48c4322da18848758595187d43d61a190f4987f4a7c61f572d8fd23d4ab95cdb91e0e0aa478a5729897a1a02b8cc5c92e315c9e2ee809129b95c9689f90a4ae4717740d396a4ae4348248cc571990fa2214b66d13923165b32b87c27904ea0eda0b9c16902e603d428c84fc98872624b87971907b208542ee8091039608140c2971f07ee21f443f90fd10ba08c48c4821d01ea186c05e816b0aa24a7c621571fa53e2dc2b8ec3f70f0a306443f885d24595c66b8c970eae370f6410a89192ce95c661ec82150b9226242ee809129ba59d443e888521fa462c118864301ea14640b8816b05de0f52b8bc6d10ea95c561889646ae270d0c36890f4ae2316545d2570fae1e4a7c61e570f8b9252ac94f8b689313205c4c4862121d64c74b86c59516755c2e108884eade31dec8ae56b5a3421694ac650f38eca45727acc211031a4602771c1951195349e15694da93132624b788d27102e3b8a78ec3430da243ca771cee30b2a5ad4b854d27902e3b8c10a8ae51a4e16545a64d2792c62594a7d87a50f1e0fb44e796470fb2349c5a483d30f761ef430c8b171eb2520c19e8f1d05a65b42b85c3bf1e895c166f483fcae0714a4aaf4989902e5bc4b8289892e062384b2ac59515cd26263d283d9042a1724a558ad907ee595444289190ede462c3098ae31312190ab84c0f5217d5c16b819704ae0f37a41fc57058b922384852863f15c6184c3bd919715bd5c0e46f88872ce9557e36883430ea9273e3d289cf2c8d542e22f955e83ab021c0ea950aae032e3c0c88bb6adff1fa4b4d49898a323e6c294964711d21cd43958731174e26243408773232d5bf6a3e8b6eadf71dccb5056f98ef6465a964c6252591273e39587310ef623a44e756f1ade2205c59c56f1902e2b7447088df110e0ff41a18b02ab9f06f4ae752538c2a08440489252a79302442ee94dd186a5bc4645446f8b8615843c993c9120e2444461918b08de18f2b71c6df2dc55bdeb768588adeb04140b856f38da22d9ab78d22523fe596ab77c4a10d3a1b62b76c18511b549069c28b9483bf077c920926aadd74b1c67a56e9809206ba45bc8b7109608b2b73c06924d55b968c1925ca35b151c8d656e39ee61b4461656e196ce20b456d4cd18a7614a466856df918a1e4ab6ec6f5215d5b6e89184f2adb31c0c7e382d305b23f62b6bc551086e13b29efc53127bd5b5602e8028ada71b3c56e56d187f249e411156cf87ba5662b66d40f26155b2e15a879aa73b4e7427656c98bc2088a9d2c4e327495b1e35c90aaad8b49e4b6056c38aa61a0ab60c61b019e088a437c7f707920f0c43787a306b152ae1ec94aaad7f0854a9e55cf845a078407a95ce8efb1df4b5ec4410b115aee25b854709e15ae63458288ad6f061498d56b587da2d32b59c34316dd5ac61a383f8ad5f0614436c3bb10d948de3679236ad5b2174b55c0c704455aa619e83fcad4f515407556a5887e44cca2a946700a95a8e1a18c40a73f146c9cf56a1a2e2591ab4fc4ad269e134ab4ec6d50f29511621b809128895a6e1df8f52ad3310dc2ea875f010e1282450c5cd0d9e11542b088a0a1e743cc3ca5697a32e10dc048855122a530e636886cf18715a561a380f922f95a4e2a28650ad231554341568f8882550aa7cc2a129f14ebe2e493aead1b1dbcb31559381f2564ab45c76f0f295a26b2d8343247d296652c852d0a7e2cd252cca550a4a2962aecc5532bb14cee2c7933aa18b59f41a390c4ad0f14142dd56858e6a591ab41c59b27855a0679e8db905663c1a9dec0f9095a4ef4111567b8c3659eab3fd27907f959f636785cd118a1e742cb91ceacf70324111967990ba21fc8ef4f718dbe020c7b84cf78b861dbc67b567781220d34abf817299ef084467b567587b20fdab39c34107f559c63c2947cacdf4f4465e4dc78d9e371ab36c6d10d9e30b2b35c4272cd559462569650acd7170c30b8570acd307242314e919c9e37540928e90a55f1e44957566799da49a465456658c66117c2b3878b0b75411689982089f6b1a8c2244edba08a3b6c1b28fb4acc708541ec9661acaa163c427565587b208541fb884f2caa22029e4c5c3279149962989264a26b44d4596565f81961c24711565d8bb21524327565b8da21e52b2cc5212191595e44d8478acab231499d5653884a11e289ac4272269594629084fca2bb174c8ae564f8bb2117c2a484a08ebf10843af53df8c2e1b3c9ef889d21a2))) (q (ReplayFast.packedGroup 6 0x1d5414dc3392dc1087e0c588b50e5e2624b618b2f2ebe130c3bd94b50d9e17344a989570c4e2cbc30a863f11aa217429d821f0b9a185431f88d71136231446a885d11a643f42b58211045e08c4a59859b0386070423f84790f26109401986930b1210d40c2888b29b2027c466421f8f4a1dec992878f12aa256431383d7122d062e4c4872f031622d431390eb28421f842a986832eca06f4aab818f037a1b3c36f8ea9294252946da80792eb9062e0c581bd13123d7414d818b0e5e06f44c4821f1986331c3c288371869087e397883111ae46bc14d818b0e5e17440de88b51312555c9bf818f0aa2076c034821e8537062c39788b5131244d430791751916331c3c2829aa36f02f410e5175837a185438f882d183d183e0de91751962322c6639197031a1e1430751758e3e320cae0865aa26b062c0de88b513121dec8cb937f1ebb58944c4872f03161854b0241e1837a4a0a0c5c1e103161cbc4c4878f08da177c31a82110dbe1b3c6958f5d186a330c03c818f1b6a3aa488c94a49ebb1854418882d11aa30cc42e921483c3262445a872f031611b48f686cf0f4a17440de82110f1e3d7461a88f900f2165c0f08829105e43f487692a108fe0f5c29287df0e6a32fa7aec7a50ef64c943c786270c2a20c48db882d11aa0f5c4db89b910ba245e3ef913522e1087e0c78619037a084446988d521fa217411692e1043d062e8ba872f1312062c0d883bf1d4a06340c78c8883170d8c4c4872f22ea55dc1eb88b5280215443d281bd0f1e1f7c48b87650eea49fc0c5491793121cbc8ba957707ae1e943c787df06c622d4a008551264a062c0de89170da2272c61a4917831e186410896ea831706f42618cc3140e280c619861510621b4446b8dbf28fa23148b8873503161e0c3ca8439197a245c2948f5ca80308446589401195d45d639788b5131245d48cb877b0f725a6a921c013004a06b28bac1bd196220c438f88d5190621743bd89f313ee1e9431396470e621cac9928681226b1104b7b48b59312490c31090eb22ea2ca459385310d9e22d459895dd165615343419134abbb14c49e848b58c4243ac59386cf0a621e943f091a1044e19542d28b2d0a9a1f5c96f8b2b0e3a1d9425684550f8a1c0c45a5175a48618848758989263a57744c4872f24861884875931d2e5a5d940de862f22ea174436f97630a621b3c2a68f64a2eb174447c91752c995d960de8cb3195e1e1461688378ba21b4441b8c10ae5b490c98e81bd13125cb495c8cba853717440c6829b24b95cb6b969243131206f498e862f0ba21a0c2a685d30c421604bb1cc3718621e1489b572da4864c740de862121d626249bf5243a4865cb44c49761965e2624397975f95322cc2b96d24313122cbc594972d165a2c044c485c90e5e186c31f88d521a2489458d89890b921cbc30d863f11b2486429a86d12e8357dcb7049cf8c4a1e944aa89590baa23a44e7964722e21dcca318788ae5b26249218b010e5e2cbc2e48b290c3618fc108878f2e5a2c9c36a973f0f4a2cbc1eb87df0dbe5d02b96cb010f4a25544ac88e9139e591c1df87310da21b647a556e187a62ddab1ac0af01e1556629d8480a487490cba29558ac0b20b454c8c36aab3490c39789892ab157f63b293ecaab317440de95fd26fe58d4aac8185031e1bccaab5559837a08446df961d2301490e4c495590f4a17440de86cf2c0a30d465c88f900f214c42cb9242ac0b11b436f96852e5d55664c4872f2bfa1e9410895592c0a30d465c8cc30da2186c0c796eaac0b20c446992330c2a06f44e58cb7186651f42cb96470e3a1cd49c28cbcabfb17440de818d0e3e497465c882b0c36573e42e8a8aaab355645078a0b1962273c64555598f1e1e940de8831236e235c1eb88c50fbe56c4aac95c1830a36faaacc5d50c4a1bcc8cc9559183d56c636f8c2d0da25d02abbc1bd04224a848db8845198646bc60851378a6244dc39384ad08aa22c49b385e90b3944568cc85890baa4452aabd2b919894dfe95c8cb2a5e318440c8876f2b75429e3c0937e9ee314ec29a8caa988721dc1e4472f9312310c1df8adb170a2d9cb7981bd0ba21cbc5cd87850f36241c488923323160a0c7b88b930c4e5cb4875855317221a0c03c90a7172d3dc62e889892bfa56c45cb8b990c4a1a0c875854d172244dc5ca472f9312310cb798b67170a0efc7b88b930c4e5d345cc8f4b0dbe15447a48529172a117c96e84b70e5e555c27584390db13dc63d28adb0ba257f45cb92f115b65d7c5cc4c4393122b6c5b381bd188618848758b910dbe3dc43f095c117353dc65c88227284258145cb8b93260655da621c98915b61744b798c432bfe2e6a621c98917322b6c2e896f316ce1e94baf8b9318862e5c30890a52dc2234c46b88d9172243f48d792190f4a1e3c2a881bd042a544411695cf07ae03d419987df217e1c745ca85290ea9310e5c996f306c615ac3bd91971722310c7b8575f8c2656c4a3e88d30b2e490691996470e3a1cd492055dd997632ac61795dd165157de19c95f68c1f1d94307575da57230dabadcf07054e3c52bacc42714515d5e034847ea1571adc194478d8f1a45dc85587c4aeab178427d43c580a20f12ba9d31b11015d4629d85cd0c4a4a5aba7c2db1e6d5d363f09420ad9b14ec321429b8536473a87ac9072d9a24424c4c9892e92) (q (ReplayFast.packedGroup 6 0x15346568b910422185c2e18785185a1b44161883719050b0e61687270a320b0c47a974085871e84b104173931205c411785d70c4a245c0b98cb922da1a0c65d85190a9a1e14b3e8cb51162248499141738c4a05c42eb81cb295a245c23692e3030a17344c4822f0586119c34185190a9a120422689071212243c919885d21da582c108947316ee186c2e68c3719821b5422a84ad24d601a41a6924902e511364c4822f122e0b0c23386830a9a14642e6844d0f0a4a6c9e88c30889b05c42eb89170c4a072c23682c3131208bca5692e3030a119c34185190a9a120430d82110b9a30dc660969d253659f422a84ad0eca1e0441c88b1114e550c8739473084a11345bb90c90cc60d3405e806102e512064c48b9b27a22e52233c5cd186a331c36a95fe88cb11942dd42c38c4a05c40e585d7122e1734a568989045e49a42b186350f4a45b43c79533141630d42dd86cf08a614c4b3e88b111ee1204afb8cbf16ee119c2328953121e43b423f847900d21094959918d00521dcc3bb84bf21521a0439482c30e01254e2988c350bae59f447b95f716ee282c23685632d3a1d948c69199224611340d086a3005255fc25f860d016e0d3417e491782e22624312822b22da43ac3418cb3195614642a68cad095a245c2c5956c922f5824616422f922e18e4115818b1312254c1178cb71726255e54d90a4845f262431c818b0456245c4a985c90a5e184c97d863d11ae23145cb822f198a1e1494d8c32845f08442e486130a5e18f446b88c511a648cc87e92fb0f4a1e3c367879b0b3608bc1eb87df0e3a4e7c39a8cbc92a717246428c890a5e184c213863d11ae231444d9299183d245e4c481710c7208acba386250bae072c2b185c90c6a1e3c2dd84530d9e245c5c986150c7e235c29d8462922f172429786130c7a235c231c5d70f3908ae0c589890456118c65c8cc719162e643c289171986170c41b491782e226242318cb111d2158c1158cc70bba024465c81cb12a6162c48b8cbf0a3e12b4ab649539312118c61a822b2c12331a48bc633255611be35c86d888c708ac0c5846302e217742e48989039611bc5c986150c7e235442e925288df05c404885dd039608140c285c91312184c9dc86130b922e6cb7987850a6a4d32231c98919661e144c48cab190617240b8846f0f0a32ac30985c90c4a175c5c8863f11aa235c42e88c50f2e1d94b769198845726241158463196120de0cb93fa88c705c44c48b990316322c65c846319861dbc9e44463931205c461a80910bba072c10281850f1e08443d286350ac61894959915108c6456c2298cbf090222bc458885d118a51cc5bb88372cb6120c9bc48379416283cb3b44818a3e49d2115c98902e212040488cab0c261e94115448193121204655898902e217742e4924b030a20da461c5c90c221dbca04965a906f2e4c3c1c615277112060c586131312120441b8782916b5c5c619483782e2062c2ee924b030a184c2e485350c7a235442e88db0a6a05c42ee924b030a262441b92d9170920de4c48b968f0717246418c2d195e3dc43b7863d0e5f215cb2d448182e2072c2eb924b030a18d43c785630b76114c30985c90f4a26249dc86130b9214d431e924111a508ae2e48c2d17221b447b882110c7a08acb9f446f995e4fec0cb8b90831711bcba2818a88df062c0b8898908de1202307c5a52719120665c92691986109c23683bb0902083461a808b0daa112cb064481997249a4661842708da069422586cf2c1911be30786150316173431f88d7113608443d2863508da05c493489890c5e072c3c7872f00d21b7c3c18cb718723dc423f84811a56114c2cc85970b7611bc0fb856f1d511e0e23686df0b9a14bc367847f2e5e5cdca59472f82e20eec30a85cd0c7e235442e96ed0419183e0c5817113120eec934860f041a01a42e6846d1ee21b3c5c9946f11ae226c2408427172d183e0c28b9325e62e5a0c5c1712e4e062a214c71d0e4e589c65f418b8852062c4c48cb1153232ca214c42909635c9c0b8442b838a067c102442993121e941158c2d0da21b7c7ab422b8f1e32c41eb95b10fbd087e3938b94831726240b89727172105c60c58989116a189c0b890eb28425b0c59391eb0fc21b3caff8b3082e31cbc0c5898902e22c6c1088b2f0b92185431f8a992aa2235446b8b31165a21744e78221164e0614ba841718316262445a8627085243ac59386cf04562cc43c2821f165a170c1ef87a12616248444d83df236a168c2a988e301ea439459585250e4e49ac7aa8f6900d20c3c0b844299312062cbb0822b916a5d3439789890316087c59685c30c322cbc31f88d71136231446a885d0f4a22d4313822b164e1b3c29d84290b32166c23c87930ade236a214cb2f0a761b3c2e186190c7e234c87e878f11b2486446b889b11aa2174919856112a6255c108862f045e08b41eb87df0e3a1cd43a68b2b0e06115407d80fd0a16230c23c84ab09621e1c3c18425085210ac27988cb017a0624a6c422b8316262445a872f043e2cb42e18619165e18fc46990fd0f1e48cc3d282110aa2183c115823101ea42fc595852907da3d52115c59907ae08ac3ef871d0e6a2cac29485008c1f22d40c589890e5e087c59685c30c322cbc31f88d321fa1e3c46c92190f4a0844117822d07ae03d43ef90bf0e3a2cac58085290da2) (ReplayFast.packedGroup 6 0x8be29586130c7a234c87e9233095a05ce07c9386821b10e4275410b88a6454205fc6d12bed01b64c4817102e6531405f846d010a01b4034810b191630d436a810d03ea57b2086d4c5186a1b545cc810d1986067e3b7922523fe1e52086d4c5186a1b545058a0f0c4e175c8cd85830eca1dcc3bb8425021a114c22a8cbf0a8e4b7439497448217067c117806d00d2021405f85cd08da05cc4c486df0d9e14ec1ae82ff0c2a255c31d810b11a6235c46c85472466226c90c883685ff0bfc5b3435d9912429408588d70a8e226c9358c86833f01b40ac819e845f05c4036822f03ea02fc367846d2bd908be0b88173017e01b42eb80690b9a189c8cd85830eca10943678795121e43b4aac410d8b9a1e54877847c80e309f47de406d931205c40b994c5010a01b4645810d19861dbc61a80712cb504360b885d7010a492c0d3898900da05cca628a0b141e4acc0fb822f197e151c25b816b021a437a117c98902e605c4a62808500da283c50580bf0d9e175c959924b034e07dc2e6862708aa149423188f728a205a419980810eaa331c115c71d096107de07283d480e324248689225173101b64c480bf0d9e11b436f80850b9a05cc3138171298a130c0e5819f0a32151c0fb82110c2a18f4ba28d2d1b6a34ac46988d711b21e3c87e9233118a226c90c835d045e01b4038844d1d16119c0c28481017a20dc4ab822a88cf173475487950f36165c23c841b0ade23c45008c89197a222c0c392bc889b03d493d822c86bb17342eb919d08c507de0b9819f0a8e146404280bf0c4e05c44c481f7045e2e1417fcb9705371dbc9f188572d3908be6198c1f0ede4f8c46b88c5256908ae0b48333190e322430893e311aa236486892190ae61d54212871d0e4e4e5cb248c8c83ef175c5ca967d1162235c31d85e1097e142a0cfc0bf0d9e11b436f810a830737ac7dc82a91f9d042e29d8f64810b05c40b99269017e17342368627298a262408580690456283c5058cc3173230d430c86d50dbe02140fb85190a8e059465f926b112e226444d923321a223dc0c18185033e15cc8fe8425097613cc38187190eae0ce45bb418388aa1b541dd93a32e8a0eec0e586270f4a0fb4b2386c5076a1c7436083170e560d743aa8c530d021c3419c86ab05fa2dda042d4c5186a282c507846d01ca03740ac815702822ddc8fe80850672067c0c185a3204a18242928511197d08ae0b8810b00d20eec0e59269017e173423681730c4e53144c4822b0c2a18fc46b889b0dbe5d143c79575045e07dc28c854702ca1b3c9358f35053630c20fbc08b273a108c30484bb010a47f40fb8182845f185431f88d510ba08448c9422b82e2042c045806902e649a405f85cd08da189c4c48b9716ce184436a853b0c76235c44d926b08fe2e542298547045d042e0b883bb039602fc0b9898929ba183c10685a32aea067c0d2822b0216119c05f817102e653144c48a0f0396183caba945102d20bfc2268029097602ec3059745114f0fb4abe83b488cf531450784668217531450783bb041a06940cf81cb0c1e55d4934846d0c4e042c0b5939d0976513a085d4c5141e0eec10681a5033e072c307957529ba168c085422b845605c41dd820d030a02fc3c1c5cd0f0521b6367954e906f17343138cbd0d9e115423c842518a61c7439384b11989042e06e8029021611322bacc43123d120630a93b729b108ae0b883bb041a06940cf81850396183caba94dd0b4605cc93480bf0b9a189ca62898917322e5c30886cf0a7618ec46988d511b248cc86892190ae610941158547172a11542408c53097f1c743938b9b09631e94b23448192fe119e06e814700521136150957a84572e6429d846d0dbe41720c5d3c70ae902fe11580bf031605c40b994c5131211346458cc30ede4f245cc444d82e202fc04885dd039608140c2822b02e615440c589890b92113410886150c7e234c46a90fd10ba536405e816b01ea08b42cd947d1866255c60f444d970a2e5c4618b66845712c405fc989031632bc0b88173298a32c405f822a858714a465640bf9312062c657817102e65314658862707762e4405f8185031206541068c2d0dbe022c368844d10da168c161444d93ea27c426181230a8e05340b28159195a3a2c79a8e21013e03f419c87f285873d942948cad045f12dc9ce81410a2102fe05f8cb0810b5374436808b010a067c01484bb01ba4e72115cc8312ae2e420c5c1710bae05ccb4b817102e653140c587e913125b8a0c5c1710bae072c934856302e6189ca6289890c6a1e943c785bb031614642a885471962320c61686df0b921b445c882110c2a18f47a588d511ae2364b9f885d118a48641eb925b0fbe1d94915871d0d7e46347a08755224601841cd833311a1062e0b885d702e6062c0489197086e454a0c5c1710f1e1e940b994c5131232c461686df0b921b445c882110c2a18fc7b2973f0a520f5c9f38cac82e705c44c4822f045617340b98cb90c42176c8b68651197614642a68785196a115439395a9278905ce115817302e226240c586210bb645b432885190a9a0b0cad3966f19890b0e16186cf27a2321c65e94dd10da01a40c28dd0858732346628c37198221b436a8455030a22720c5c22b02e608bc4c4818b1916569c661422b82e605c44c4862f045618842ed916d21d619446598cab195e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac2dd47ed806253a43f6909a959f0bac9b24acd8d220b6c44a4ab3a35e4792553d2332272481c2cb87c895271e1442b4a858c3e5a4a538c5d118b5296e2d293e6927b580c55983cf127924fe3d0821507be54f249ec93d150a24fcb07960d159d24fe49f8a5b037a583c95c8ace927f2b34b019493156524f6b018ab3127e24f40e983e315262b3412a916914e20ef4afb4a7194e22a9cb018ab314b606c40c687e71bfa45d4563c09b1b512a4e5538a71042618545498a5b1577063442f4a93ac1e2b3c3c2960315660f8c0e9893f127a093495a8247157629c430a811f15262b1c36a85232699583eb0191e71565583654c8a70ac075834b018acd2c1e2b3c3c2947d1525583e3d2962507ae472438e960f11b24864b018acd0e6a2b1c294955f152558968a2960fac1a580ca388accac1b580c566861514e1580e5499603253e2a12b02c545153557de12785db2bee4beab01c59526ea2b3aafcc0f52ac157de9f38242a63f4e044694c0f8b92303a48ec87d123a246489c858d263d22ee45d91eb11a54fd69fa87dea3c706348f147f78fee2192af6d13325c551be06f80e700514dae0e991b8a6471474a37932311a546e612191b904911a8635085892332139c2ea936aa2eb57b48ba807900e62aeaaf6d60f166d574634e844ea9d71ba4a7555c1899211cc21855b185d60e1414755af881a3cf287dc49721f556a607480ab0481561600b800f012d55ee00b800f01253b7e01d803f1dbd55de0bb819886b31d641ac55758d2a0dac01d8286aadf3d6c2008f3caabb074c8e4955b8c160922aacc5550bb2193aaabc259299947962e791e4894317743af802901121282aa9c12300ea580aaa5c1c70416552c0a6c14d042e0902a9dc11f04d25582a9cc25b2999542e30d915d2a860614212969f043946762a6919ca60f02442ee8623086e196c2a89723094206843af80dd260d4ece10393b30419536628f956ea90b3d6ca428f42a96f0b443f8490382ee15bc3ac819912061dc2448c199112210d2a56ced906ca410a7e4c2a905663f22a52ceb106ca3d0aa50c7090861513e25e8516a89b1d043a39094a85705ec10d540f8e4e4e022f6c1cb0bd9502630886130c2a2ea22f6c2570bd94d362e4934ca25b0844896540184a643aa99ed33d1ded4fee7a28f1b07823cfa42bc5c90d9e18ec42b8792a7f3462c9f153e78416081c02e804301614f5e022869f05254f462b4856303694be63e192f8a7934f24819873f20554f263a1874121054f1e1848418a78b19ec00a914d036a4e8e9d183b0a777071c126942aa773175c0d395aea76f071c8d54395872a57e29cec68904da10c44468858a72f07ec0495393a44a065c460883f04394e362c7859908fd48462eb9210a70f1754b5246fd8dfa0b129c1d20f29a9406e36f93dd06a2406a9c0d233227213fa9bfc5d10f2d43ce0c290f2a6f30dec17092f3229a007cac4536f9f2e3eac1578f829d6f3adc1b48faea67b3cbc15a8f4a9e0b3c1474f856f1df523f61b093cc82e748cc87e81728a6f184c29b86408b1723d447e92332316190432185e10b1613ea991c62b0c264e9a990c6250f4a1f12987c17b03594a5e1f9806ca3931e3c3ef44ff8a0213fc2cb9320a33b044494b82530bee17ec28885b7048117b61de92008a0714ac41b88d3233a4722119c233046216642cd85ed0bde140c8f487d0916f12b429080f90c360324108822d116e210c42388a510424eea97dc1c7049e091a979c011001e0b84162867522994b860168685099e11d421852db9ea6104479752d982463a2c29f8cb0a57b0d1c5b19312a56b09340e583bd21aa023c6e052ad8c2a18fa8edc0ef23b54aae0c786c2a54308541ec8230917708543d088bb0c854a661ef83d9198120de91990fd106d472632086430bc24722233c0f921fa48cc7e783d70fba1c74233529784a6557205ac609016915c62df8570a5071724ae8527f8b82556a93dc5cd278549d62969392a4b7173494b50418ac64102929c5d12679490631293d689a3147c26847518e3a1d42380c4b90e0147fe09e847f01ea47b6229859726de145a8f5c215227243f43d0953aa393163c45b519d8bca190245bc0f9116e13fa468c0f90a56467432083d711a61f7c87e92330e3a23428dac53d296d467629586411f9e234a3e7d0fd22721f343e785ef2a71464e38e8c30923b0f7443e8885123a44e48c5940f218145d65498075187544fea0996bd052944ee211841f09e544d639a8c30a1eb1f3c2cb9552a1bf42fc18882fe858714ec16150c9a3162124a2685e525413f3e91990fd01f208cc118859925b53da62a08f68916b2acc619834511693ee63c783ed2e1e5a827b4d13f0c853d962e490f49ebb152ca8541078a96041a7abc2a1064d3d562b293f89e8306f4acf4ea98a82190a745c53b0a822ab26f5c4f309de12dc2ae4dd19f2a3f041698e349b6b19a433d877e9a57594c6294c39a4d22aca618c1130a8e2a6e25b85129123209444845718c2215c22c2c6330b0927d6221858293e314f403a92ac939f03e49c14989895e232a4a9c5c90d9e5b3429d88d72d6e4a5a48bc327065a0a8c89d48d188c614ac9c0483781f2119a362c33f2b0912fe03a91c8890312dc2a182ff09e21c749874467a702118e2cc8500889b0cfc3ab435d8e6a0bfe25b85432755) (q (ReplayFast.packedGroup 6 0x15ac0d7817506b11d663ac8770abef075c0d6817502fa0d6478c5163856e0aa47918f090d3a458a888c2c706c6444478d44e5809a45042bf84e509ba06d40bd87b30c1903ce16882db1c2a0b5c78b8691058e03cc1b19111294103ce0268031058e0a1c429880901e601ec091804d01de4ec42718e83025a3c82079c0571d0602a4079559f8f723caa8f2d1e51df5552e77b94a185a23c6aa3fc2c729214e5644694a0a5433ca41688f76a4a3347c1688d2ea3cb3d841688f1e99c351fc7504ccf8ade3d8a622c1f5077d30067b684751ec128be1638a2b809e0e3c14649f193e238541648e1093e30b541658ef091fb0b1c07748cb9a460b2468c486f8ade00f40cdc1770eb20da40cd482d905a0b641698f16905b3c941658f368eaf385c71182cd1c291c960de85d10d9e14fc03a925123c912ce0428bac821303e410880c7067604ec40d881d02e62174b644085821230041088a2b145e12cc672861919ee021467388e111a6235446f90fd10ea217444390b1044606240ca872518ea030c10883d91bae0fe40e182cb10dd1c960848c01145628bc16383d92542375c1fc809f0386049c3f94085810a2d040848c010966339467b8c9d07e61c8456286190422477c43f885d0446031c1e98c74896702145a084b307e604246008721158a477c44088c50e4a163c2cd87570f351c961f98109180202145a084b30e422b141a3959e8e43096403644b389660fcc3f44661854223f2259c109180202145a092690bae189410883f30966339c2e4861511c242c446a88d711be061442e88c5110e46642c1822307fa1d943ca933b272a2b140368c4522460ae415a8fb103f63712259c085168249a464e85d70c4a04246008211145628bcaab90d9158a14648ef834710fa21fc440888321fa2174462967d10424864667854919c203e441b817327ca198409e813b0e4a1c8425981c103864cec366802d0ed2232a042c109180208442e8882d2a96333c0848c01037a17440eb83f3031a57dc64e8ce704c627c40428ac4aa97552c0c2818d031e5d32aa5c5d102123004108882d87b24602084c1091682552c673882d1889552eba0954b15895d06129972eaa97477c0848b41175a57dc43e887f110248cc42e91af263608748c4974103b21b2409281310bc2166403480752a9557de0c795f6aa97333c27e95a519c14a2e03a853f0d9e0fec440889b235e23ae9c691e482132eb44758ac5021226bc6734a2da7322452475c10919ce238446f8887038e092c94583f6821318842ed824f0ca2042462286d129ba0eecaf98f4a8213093c2ed8109158a0d1c5d686210ca214645158a2f193a477c43f88811106217486888c524324894672967d199e152467086610eaf1b4462246618f2a1d543ab87650ed21db4392872122ba19840c288eb043a031c3854109975a093c31085db0ca2071c5188a2d24ce42840a68ccf0d9e552c64e819f19ca4ee4959802902125582aa5c24f0bb618843288a2d14620eecaa5575d84965cba416cbad0c2a20b466788e111aa21748c48a8b253a0614ba6cc9d0de63392ba3c3fd110e244cb2d5745910e477aba0cc1103ba57de6728185031a5bc464e54d387b20854afb47cf87ba1f3a423c6150426031ca6944ff9096249c42388b301f21c9c27f50c1923e210c3d090c11bad10ce34b843327b74f6c135546983a65d04654946919160f8c12380f52e5e047c5548ca10e4e14b49c088f51b9230a2a34c3f32e821fa465483db07d63d6a035c06f00d546de0c291b680a7014ca345741850a182c1aa860907de50fc0e982472e6e1e3c95189e913d6043c9cc811f06220c8c5548ca1076a14b4ba0840d19155d061f983471e6650e42ae83d50f7610ec07384f2ae7f10447985737850a182c9a8572f821e5582b96c4550a4e140298fd31f27c55c9e3088c0ea64b1e9c9925717831e15ca0b8c26302e15bde30a9188add70634b75821d107221748d7887f03b204d41fe56eb826604c4913c3fd244e0762b37c9091222244c42e8283110e063410e966f03b15b8e08f871d28b55b5e02080952d7b005c07556b78fce1952b52c25522555a7e30d80c92cb14d669ac818503b15a66312860cad2f0b647a65693808a0832b3bcb6311c105360e3824b214205348fe53bd8422032429093bcacdf04bc1fe55f78322460248dc1bd123543fe37c84c0982f038c30485fb0aa2196cb6b930702f64c3c06e9699182d038e30485fb0aa210ec07184ec9f0b071cafb446f8d3e11ba1cac6a90729237613c82750759197e89284f521fe197c46e4183acde3e141588182acdf09ec15b8182a667188c21b84ea8c0f0fc408f87df0c0e182c28b85b704912f3e0f8915c979b1dbc9b844b595d62d4425a8bd5079e59ba25acaeb16a21f9c86c83cf044e14645e491e704ba06345eb8a790ba21e1425a882b1006244c3cb91cf0eca2f34aa19197084a4ccc5e75481a20e1bd4a404dc98da23722b37c83111ae2f240c693dd2635594e2ad91970ab902062968080ac9b06148ae51558dd22b340509154ac93159c8a650efa1de4882b12cde916ee583e19c833f151d583670b81251b5d493e31a924eac07580c7794f8b85a63e2ab01cf17059e385aad9c27504ee0caa3e9c6350fa656caa9ed71907f153a60778627015d498e30c9262906f14b441b41eb83fe) (ReplayFast.packedGroup 6 0x2672480d49316321744b52825522d60f3c2e9820f18ae0ebc63f44b59dfe2ddc3f389010f0a2c3c78482030dbe4f747b9825d096a274c4204eff9f8a3bfa2f5c4550a4a1c9c2f5931891d71d943e2428380ea1b3c29f91cf121e2444876828311d53bfe4808b0f1e123bfcba08a651f96482c5bb4fcb96f21f9c12a95529dff2d4458781bd12022de43c288f9040524063c28b0f12023bfcad58b509dff1764b528efe92031e145878f091f8a2ddc3f395ab12013f161f984449f7f063430c8bcc9d0f0634b8e4b0f9e122b5c58784448fef1e8486092b911c6217443b88a30382070c8c483c9014e1bb60ca86ed0fed2c46b3e88b0961f3c2456b86210fce2c3c5278e87096a0f3c1138b0b162a065c3b787850c324dc2587c3e1069e556412e8b0f044e1064a1086cf162a0ee458887852b1e2c2a743c2290fce3c2431081231f7e195486c8e869f7f3c2456b812307c21f9c7df8b1101de03241ef8e649f7f1e142a2937316251dd63ba93249e8f1e84b5f4f09a9263c24101971316ed3c267a3812329262ddc7df8b51049e0fac78483db1bd2406a7dfd49308893d2e3678f6e9e8f524c7a58f4729265d042228b509e97524c39094931e8f11145324f298f421fba793d0bf2b6936c66d885369e47568cb3b4f1f877a4eb23e7c7cf22013c6e3c788a69baf18fc2c78dd69e2f14b478b4f19a27248cc393852d21e93c266e78b7b0f8e3c2278bc3dd04653c36393859126313c265bb86212ace2e0c5be8b510f0a0f6cafc94d88b2355b42c8891e9dff16545bb4efb87ae3e12119c72709fe03e41194ef98e6a5cda3f7c7ef0f993bd61a88de91c2d3bc60d88eb09ddf169c8d548b7837a22da750d13910353a1e12f83f301453a0e1f792d09d03187ca9c4e278a4e4d8a712d467282538761eb92c09c2b048c8ed4e138026490caf54db38b7e3efa4ebc76f13ad36c6865941e8fef1fdc15e4dad87c210626d5c391292134868c181da99c319bc3c8914d0761323e021934898f702a484c49d7a44a065c4eb4c11a53a460c6084c758ef64c82632cfcb056a3f12631c50d0491308e02181b28897014422549038046009c10d8f54887f17548c69199087e2432480c6211bfa12d61f980a304aa12d21d2c3a5074e1982466c25d285d222ea488053051921ae30c92aa9017186c9de47718b8a534a3acd25d105220ac87e885d27ca26c463d949518e9139610891808727217494e40f381e6148c63140f398d6147463240ed89221b6a019c03301da552a019c0ed0066202c7a340ed80660e4c16982cd01e60b1c07684e522163872272c385224103b60768ef31c223bec27287451dfa138c07744e582be1d1477e40ed8ee23bcc7088eff1df6102434e84e51dfa1cec88f8f02807b01348ab80ec80670e4c16982cd01e60b1c019803d0eb21dc61c291c3224238823accef31c2210242728efd0e763c0c1878ef907823bd41ba83d4807b552c019803d1e9509be3128588828b1a3c481403d87260b4c70c82c72a2d00ce1c982d3059a03cc163803308da11d4238826f007a0e14890828d008a364201ecef31c2236ac01e814485db175c8c6426f806611c423a846d07260b4c16680f304de3bcc708803d058e36ac0a2c041028909be019847508da0e4c16982cd058e36c47978e19008a1d6201ec15702be36ca019c39305a60b3407980331de6385c89083851e5d00ce1c9826f058e00cc611804b22420bb41c7837b070a1dc44358e87014a323c78686b300b6222c757803d1202443a445c68f08363a9401e857b111623340bb8f3e991f055c02f92a5012e072c8fc47718066308c89083851b6200cc6119121070a323c3b88f0c991f0c1c0198c2322420e141bd93fa98470e4c019868f05a60b1c611947f051a2b3c713804f1b2238042bd888b224a09b4709830b0e723892611c3851c3100ce07980331dde0c2c39c8f02806703cc01987711b5500ce01986b301e60e4c1698e110d1e0b1c0ab886b1d0203bc261805b0862222c892910e806703cc1c982d31c220b1c0158033007a36ac74f815701d255ec0fa954a92031a3c9ca885890d701040ab93b08ee311d4019870927390e4e78d89011e3e1dc40798ef1058e0e14a3f8f29070a1a3c236828d22420a3c02780451c2a1a7c7508dad099e3c8c2b7857b111644944358d211e52308c1588f0907360e4a611cc23232e309a2bdc03d0af524060798ef110170b1c885477181e63bc4163880b1e461dc48e1480b81e63bc41638a2b120236b40798ef1058e442c78f84751d42338470a84cf25c2222c892880b0ee25244794856f1e36323c690c3691e320e6c1368f08991f324c647862300a53386025880a920303cc77882c7008a202e1468771870a3c6a3acc157028b561407440f3858e0b5c16882db1e2e38540798dad02ae5284204835081e709ecaa582d705a23c5c381840904f603cc8f282db1c2a0b1c1a8814502be11cc790414580621a441a8815f028a3c841548f0906161cec7934145824605140af8e831e42015c40595c089cb057c1a840f38e060b5c16891631e2e03cc6708f1b0812567c950836b2aea2134435835906ea0e4ea808f1886b30b1c1ea40f38e06494416b82d105b638548b180f3009a00c478b8d210d224444143884d10a224041ac8f29072613921acc86b03ae57dc1be8f190eb2))) (q (ReplayFast.packedGroup 6 0x229e36e89390c4e21b451f8cd1114e18dc50e86cf083e00542118027004600743e387a524ea3d546de820f11c2185446a88d910ba48641118ed126a5229e51f89a707b222ec521863512bd21b631386dd127206cc4368a1f0a524f8c46991392aaa288c31a87a512064f8c46991392aaa288c31a86270f4a3d5410789832a5e02f489d87bb06a921b649c86dd250606cc43688a70c22148c31e88d311b248648bd9275227255540d985230c4e107c21186cf1da213cc275815d2e5d3b4633b80230e061c64aa7874d058a0ccc19e871d1da2276293ac627083e005421180230aba49d28bdc6dd127206cc4538523250618f446f88872cea25c2453c939132521b636e89392c3621b4a4f88a7210319dc33881b3148e1cdc3f48f5f8e4e424a453c86d04264a0c1d789eb29f6527c313961b0f4a240c3c7925103a6177c1dd88a713860d0c809486d8c32084c31381b30a4654bc05e913b0e061c646f4886c9ccf092c74249e393d6254c4f149399cce24e27a5d2c71071399e3188e669beb107c00a80271be9399e31087a50fc24b426fad5232a8628663bd81ac92731b740d989390b2a26966df89ad07b2205cb4a896d0e42251a49cc6dd0cee19c439b86312c3606cc21185650c424c2c306820f1bea1e84aaa87271272247c1298f4b1efa18ac20f87bb0f724204aa189a5143137d631884230c4215940d9961b0cee19c439b930b0c1a083c00a801d14461b3c733928f12da3dcc1298947012b025403a8df49ccf288c36785cd036614944cd86212c36107c00a842300461eec3dc954314863d7c1d789ef07a603a425a84f322f61564a938e669ebf107c12990812a4e3d7a985d30b14461b3c3d8899b083e0054013928f12da1eccaa18a43035e063c772530b8e4e24e412987b11ef924e6aaa89210f0a51941ed8939068e566291dcfc11cf20b3c800509d84a65082768c3f1021e0cb2680c5650842175c92749b98c4a160a36ec6dd126e34047688a0f03661b7449b852b137248ec9858959213a4ce62cd947ca6171b7449b89b903663b4450785c90a5648ec31e88d7113648844fb92e18aca10848a8c5dd249d3b4676886dd25c224da768c6dd1a0224da36eced1141e4544ba089a10dba41fc4fb46dd8e4225644dc80150ce219a400e846d0daa01e436e80990fc237d28a8ced1141e285cba0878513421c84ad589589da306cc76885292476285c3c287a10b9218f4469913926713b462e489b90366108431a85290da23b4491d863d11ae074c3c7972f12fe092c985895913ee4b1c8a88a06a61706cc29485c90c86235c46291af22ce5d744ac4ed193721b4429486350b92159421089a100da4c2c321953f11ae27dc44d845508f2493c2eb95290f4a3b42992c2532d854c2e31c8262a5cb0fbcaae52e18c421e943f08d010c6a4b461aa89029a0306cc2968a170f421c9c98c892523163404a6a8a0e9a0306cc50b87270f424c64490889b124622cc90c90f513ee247c33b86710e6e048c3158015004625fc10992ab13f603ac25680c90c36340445152ab883e005421180230c3e153c93ac4ed09d61c6407450f58a5a1734367845521e948ee30a897ea3b3162c3aa4ed18c4e240a75bc2130c2a4764063925485270a4c76883671d6d46161a78dac9b7f08541098970946f182c3e24a3587ce5262519c4ad042a18ac30b923b1436210c9b6894689a3266c52184d11445286e0de934493ff445ca7f49e787b6262a4e5c9472a62288a4d2c4ad247628724c5c7a10e4e1f320d9c98b134a49d451b9375036526fe108918524b9262e1149275146e06cc318862112bf1e9448141b3939628dc4df895f146a262c41888d3227206ccaaa89fe939728d44df895f13ce262c41889cb11aa235c2cd885d118a56543c792510d9e286c2ea929d1465279e51a89a5137e257c0de898b139726fc4af841f13961c7c6df8a3313ce061431292e4937f26fc51b9275836616544ff49bf937e28d47d7c5db2a6526fe0d989ff131623842e488d311b244e490c9555146e26fca5589a4937f1e942108565249e177450d81b313fe4d4438e853b2abe26fa6dac185139b175c2c141b383660f3c4f341b3883e00540138363036628cc4e68a350fce49d24e6c9cd23ce28dc3128765083e36d44af85d70b06262c0c28ebb842618549014db58b921e143cb8911231620c44c549cd86c6107c00a80270c4a46342c485d703590a4e7688ed706ca3eba0d9c3630ad636d43b78015004e19a495583bd137e0a4c4af81b303220f4475d827d13994aae1b1856b1b6a1dbc00a8027131606d40cb8ed6a5430944b975275aa4655340d652518c6e074cac352478c0617fc2dd52278b8e491a71dce2f1c760b4472f51f98c2a54b28f2d6e50439476e312918ca307187c327517b819e031c5625163819e54ba8abc6210c9d44f63c787e88d0f1a1c23a857aa2231ba4a63510f8a82211a880c835283d43d693a926a9b23049c6c8501b9c8a38bc1648e3a9f971e84985913d28e13c26a5f8ed49dff14a4777c727263d2f5e3678c5a961f56b43a949d39dde5a923accf1922f512d625a87588f1b1e943c6499d831a489a3acd31d17063f143ac49018b3207723acd31d16ee1f9ca498b190ba224045eb81bd04222674051825d0ba60f3c54f8c57031a1d624ced49316321f9c1138c7f03c2) (q (ReplayFast.packedGroup 6 0x19548ab85db04bd2696063813a93471b4419c87548bd722c449085ea92c30634add495f838e399a4aec5a7237108ce296823292b70844118494d80663cda4a1c0cb1cd924ee28e86130b1a165c31e938b240d24e604890d6914f171c50f479f8c2612b4a578aa70f92234c2c6863c8da71b4c93541b38ac216fc991409584ba089a042c085036602543cf8529114e234ca6a48a7a27213448f3899a8f3f06cc04280950b92084c30a85290c7a234c46a913910ba13443cf8939151624e430a841f1252088445381850c4a479c2c4877b13dd24e68f3896c9253185490a48a7a3ce290a3cfc08523ce1e7c0d98085012a18542e485290c7a234c89c84d1128e211c1e889d88f5f177420f842112b51e7e04285ed0366021404a86150b9214a431e88d3227213448f38a23012a06cc30a80850b9214a431e88d711361b3c913879f0c72155c313961b04ae107c33b86710e6e0d3c9db8f731ede34b479a89030e7a1ebc600479f810a095c0d980950c2a1724294863d11a644e426895312c364b9c12b812313961f8c7b544d18f424d2a062d7370646091a04ac8a70366021404a9493018a19dc33884d10e6e1e7c52187e70f0a1c9cad58f7d04aa269a3cfc0850eb3524c6fa44d18f3e0212062cdf512c1025649480850366025410980150ad6009c49481af010a06cc33b86710fce1e7c39b84d10eb2176485c96a512ba03144d14759ac361d640c7896d1b763d7a3accee51dd61b3c3938a2289a31e7c00a856b004e06bc49c84ad0a3e21b43ac84d112d91e7e310863107d2257a3acc6210c62176483f96a512061d643cf87a5146625b204ac0150ad6009c0d789390c62252c31087e7012a261c49d85d920fe5a944968dbf12e2240c3cf8a1a9277107cb0d898323ea49b204ac94b002a007485c961b130647d429290830aa602544964939883e185c30c89870fce42e4b0d91f51dca15b483c4929a9260212453c8a7010a06cc20f91e7148e24a43d0934b147e24842eb8625118a46343b2965b138524a64c980850366291c3d0934b123e43449128928914f264c04281b312ca479c52387a10f0a4d2c49088a70dba28fc7df8929879e27aa453c8c50ba2527c3cd486d8c561e84786475992be26b236ec5d5075f189420f8015004e229c2c140c5930e271c518408590da1b740d985650842021406283af0a521d644a585dd249e4e0c4cd475983661b744368085018a0ebc29485c90c864e0c46988d9133643f490c809d12e21e949a8871d2abe25d21d7c8e111aa21741d7929d0c2a238446c9219181e54fc4b685290f4a591c38e955f12990ebe47088df110e0ebc1fe834313810ebe30a821311c2235442e8221030a107c4dc40c58dba21b4042907f0366264c10980c5147e17547cd8551145212b430d87591a02259440b83af13551d6636e81b30c5619dc3388737148e1fa43d095550e4e247c6c588a2818b03142ca8a46818b264c06285dd12ca4a740c7883926361b444e140c5818a54cc4b246418496071c90040c5883e108449d408590da1b740d9841f084203143208759042602144a185d9127254cc494893ba53a063c8e98839263601a499b49398c56251c95587a12aaa580449d40858eb202141a389392b3625949708a46875f1e3c92840858eb2084c2e183af12720d1cacd85d9010a25b48d087e10f4a4a22042c01500460d1c4dd80eb2b363ebc4d2808513de093c06483d31de924e6b3c929c8eb3264c496852d068e1d644a58faf13360f6c78c872711ea24e23acc81712e2566c9ba899a8c83031436e81b30c82263c4c9892d068e37d47d7899b07b61d62320c0c510da1b741098641127a28fc1a3959b148626ec513861b01923874b6849bb8bb2107c210854f12b7551424f464190da1b7406281b3002a175420f86250b06009c8c6877b035a1654a998a47134a1ee49474085948e4aac04240c590da1b740d9841f018a1904470861511aa21748c4818512b626e62ea89b892b7238446f888723be24f2320c98f0baa14a49c1899b083e00542b28027084218942c1918d0ef6493c0d640c58dba21b40d98611018a24b4607899b0f4a1e3c0d985290c22190446c921911a225c49a8871d127337244ba40c58c221594210821311c2303c46a885d253a088c062892922a2251a062c0bd0aca108429588470192111406284b322a22572062c41f0846189c06247ef8f420f6c39387ee914f28648c6486d83661b744368625083e229c2eb918d0eca24e4294895b0f2a1b3c68093831445256e48389112272462caaa88e11a02266a49cc86d114e24e4b0d949f1a024202453c6dd127221b4312961b083e229ca4f90810c6a1e94481895b0b0616242d287b922fd256e4b28185263622041fe83431385229e0d985c90a52190c0d9852911aa2174453818512b65bdc4a5495b8c4a254cb7b8982914f235c312841f0b121d943bd895b24b6235c8d788c50c4a494c453898292b75d444ad48a7831a278a436c93910da1b7445387a518be526c2ab92832c3606cc20f8015004e008c00e89bb0d9e41d450e8a1f29864f8c46c92192abe26f250fd46d27164e7a50ed759147d26eea4d8a1f143a4f8c46c92192abe26ea453d49b0aae06cc20f86770ce21cdc3f4908920ee1c9ca93486d9272586c0d986770ce221b450e86cf114e1cdc3f48f5f1485) (ReplayFast.packedGroup 6 0x214c4048333010e09ec8a88d09028e33fc17e812f00fa01646a8844922ca35820a3ccf3056600c4140885310124544684884d224a00240a3826d1ac20a74a1c8d651a4e1cf46a891651ac50a7604382c7053909b615980310502214c40491511a12213489287411aca0c8c1368d50889344fc6ab408d810e09ec88d8fb505f90026046800919e50a7626184e304d635720d7c64d1ad100266ab81af00620acc1408853102621348928087058e18042b185f51abe04d43a58d6123ea11b42398d5d0d3a5744224804d098613c467f917701a61abc35e8009053a35428fac13500620acc14088531012454403e8d0900b2354435e83232296359439d8d62835f06bc6b44fb58ac611b423a8d5d09c23ed2046c15f1ad206bc0464281810e0b1c140408d99e600c404382c7011a47d4140d09b05021a5434583631ace48046b051f59abe18042d4884d10a64494404917b1a12144402b812d1522149403e517b86220c246b294db1aa106be3268d1e82bf0d34043408d99e616a42cf82b7055235846a886df0d7a5bba043c0871ad2489c0d784b5011a33fc1a885f50b3e057c0ad8650a237158c8bd40879ad2021c101808d19fe49446798031244e446c34a81af23ea0a1c4268853224a202492d8d510c0616acabe87e8a4b701641368d610dbe0d44236812300f949460438d69244e06bc101808d2a4233fa046c2db0f76358a043d2511ad2489c0d786050c0618042b285690b561b7cb0a87e906a255f46a882a919e6021c0a58157011a4ba2928cd690f76358c88d8d5b0c02158c2fa8d6105560adc6a88cf31846344c9288041008e33fc6ae84f305b615bc2678c70a4a3356c02f9241035d02ee2b2856904ea017c01486050c024a94049814b0175308e2b18569070e07d461152419eda347a913c1af1ab6485620a8d1ea403159c2b1901aa26f07ec68f41afa236355c0d782d7226e358a8fac36306d644b468941af9aae080c6ad8d69081a158c15a82a7056611146b08d5119e652ec6ae839b1ab221bc68f81af1a2547a62b385650d324faa8ecc1671a3d474e39c8d62813301042d4859f0132024c0ac849ea34f1d2c6af517b88da11d423b8d5d274a357a8a8c057025601f289fc7410646359289dc7471ac544de3dd8d68a237446c6b3512d80924f4288dc7b91ad1435e0aa8d1e835f158c2b48043035d0c36092812f1a120c346ab4fc79f8e347a840c0410aca15a405496d49f8f158c2b481af83de06ba7c8c59f2ba538feb6c8fc705963faa718d6d9202938ae71582d505b20b2c7c84e2b9c5638c41648e3e9c570b3416b8e2aa0ff12cc65d4ccd999a14e429a8abc999b2ae42a08ccc899313247359077099a41f2264c4c9210e132c73c44c98992133c7385079918a46bc8b34e599cb6396472f5075934e099272cc4c91cb1406e34d877e9c9b151413246eb8dd6536c88d82bc9c8f39347234fafa0363ebc7cb82cb1f193ebe16a82cf1fb13e1e4f896029f07109c73449a5867e269248ec3dd123922ee1ec88ba84d700fc1354f7b805a53da52bc2e114ad21be349886e886700fc2194f6f8b8a5c5a7b6c161272d3da634894b69deb15a477a44358d2e10d27afc2cd29d515ee349857a9e9f0dec9794f39aa82021205ac60101693cd617396dc85f30be4a4e474f8e9e02123cec5cd0f3912fe2e684be857f56cc15f42a591ba0a9220dc62d226d077e2e781de8017106c0054f198a76496a4e7c52d139d062e2e1818a9e27170c9ef4f118c565882786c5d724813c2e311913e9e07173494d46c58a721b1277ac5ad2ae53bb62e396cc9dd7172c92e4ed1871e013c0d64435807e10d2756c7c923d25cb2736c52923b1399e1a38da107f2163c7b44e11a15257bc6fcc2a3076936fe02093b084d71a5ca1e826a9b7742447e082b71bf10e2e027838b05190a5e0048003052e426a6c5c037099a04a40694d2d86fe060435846f786421bda668c2d705b23842632c36506d23f0a4fac62313e9317e9ec903c980315647c3855c94af0e144f74a339f5a0b647174a31946628c49b74a3398ca3e0a518c2a70556404a514c277287e2864a8e801d02364372511cde305523ec250fc6370c1a16b41214a1d9dda3af250dca5714ba14e459f4a1984ee003c01180b321b927be147828d0cca003c16249e3a87e272a35ac69129910cbe35a89e3065d27ae295884693c702cc16286f50cda1994181831d0db2276679c89d90e7a1d047b649d99e6e1ce479a432f87ce50fc35a91070c6e091412385fb0c0a182c10c96dd215e16dc0e894830cca19b428b951d065e0d3c208941713b203bc026804109d6157436c944693b3104488385b70a2e10ec2ad89c6887713c42ae843b09e51ad635a831d2ac1272e0e996128d6b0b7c1e682e705c20b1c4e583e7287e1ad44f589e313b23c0a4f1c9ef13c63ab24f7c3e7287e0d941b589ef1e7e1ac47a849ef87ce50fc2068f430d623ddc39e8f7a93d73a8c779836506d63cb43588f3a8d6b1ad4ad78f2e8d6b1ad47be840d1e9d1ad64ec86b513c71cf475549d98e7a3c0235ac6b5054e00eca71828093973c4c785873d1e21271e7be8f6b0e763de24e1c667234d270630a912c8c0f1cd430349bd8e6a071c1f8811f0c0e09242da92ec8fe7027c07e87f29377462c8da4335866a59da4dcd083210e1ce484449a78c42)))) (q (q (ReplayFast.packedGroup 6 0x4abc3404289918a596c5b342818816414a136c191172d09ae0c8876f1dad099e3f29538835f1a7434d918c833b102c821415f8c2a4ffa0a3c011012d051612794cc826b47f4102412d838e093c12140edaab2097a069c60b050902ee0e9810f049102662b49648811b109c62e408787d63e1203fc3bb041101f611d815104c9016e1ed8b72808f124c981403f9462080a017d111222e034a004c0091a7600fc017807d27ad00be0048d3b007e01140178d570c02158c2fa8d6100b6357403f8cff010e359c6ad8c23070a344caef856f1ac613cc2678c4119320abc02340878ace158c35483910efd01fe03f8009224234ea03fc0091a7601f61c28d5a80b7002469d803f008a1aac02d82f50521016e2b180091a76444c01f84930d564e3c02286010bea13c417b8290807f00bc6ab80091a7600fc0048d3b1ab60e14679802f1aae18042b185f50d3e03b46b391212386448cafd8cff05ee35742798d131ac6133c2b78c4119320ab4023c3691aa20e6c6ac403f9ac200fc6b08047001234ec6ad838519e616a42cf92c31aba129423a807d0f7e57c46b3805b1a2501f66ae8cff005e355c30085f51ac613cc16c950880b733cc0048d3b1ab60e149618d5d08ea00bc6ab82b90ac615bc61d4047805e355c0048d3b1ab60e14a03913a807f0bdc89d402f801234ec17580091a7636ac6b3802f001234ec1c58d5a805f002469d8d5b005e358434f95b0805f344c0048d3b1ab6442c6ae856f007e33cc01785a90b5a167c3648475094a011c0eb8205082a016c67f804b05f20a346b1836306ee05146ac405b8ac631a430085f5017a016c66584ed02ce0d4202dc0cf1741011e2d4859f007e1b242528cf31aba11d430085630bea45d468f815b02ce33fc6af84ed0996332a01fcd5b001234ec01f838526c900fe00482eb1a750026004808d1a25002668f80991a1200ec01f8d6100fa00246a882ab0d66016ca218280801300240b08d5b03f6026c20a803f0b52167c05d8047093e18142d68307049206bc133407d9ab600240fd80991a1201f46b3803b007e3584043827b1aae01fc15a804102aa0a044269125256e547c6a8409980fa359c01f8009010e356c13d805d026a347c0fd812d013201fa096cd5b001207ec6ae827b010e04b402e803f1ac20b1c2b385650b5216ac7b6809b0132004c2368cff06220c243638d51055609ac26790a91ac504d66ad800900ba00ec0239241007e35846ab82b5050204d489f8d50825b052c0a0807f8f7e0bf203ec00900fa01fc0a48d1e80ff01f404382c7007600fc6b0868b06d60a244298893001201fc0968d5d0af611c46af81631a3d04b600480870c0a18042b28569008e04d46a8827500be55fc974407f82be01f604382c7007600fc6b0868b06d60a24426912500fa3574096807f1aa104d601f8d610d660aac0048047109a4494043827b0ac6355ca6f8d09026a113c24991a6826b19ac351908105f901fe01f8d610d660aac03f94df1a1101fe004804700fe356a096c009008e356c02f9137012501f604382c7007600fc6b0868b06d60a24429889310a22094004856f11e215ec23684c30ac604b449e403f8012021c1638d5b0ac652ec6ae803f0d2e01f40468d1301da359c2b7893d06d60a2442988930ff223c42bd84c308da04b604d958503ae0674064943719fd03b61c49200811b00240218fc680ff44dc9f9407d801201f42b194bb1aba347c13d8d5b010e00246118d1319fe048c01f82c702c605840a48d5f05fa342426587bf013e359c069910d11e101f686b800880b305940ac82fc801300240468d57010e0d2c09a400980fe01646af8cf300fa342409680570b521804288800900620a045488a9510a6148cb18407f810e02341a68d5680fb33cc0468d5706123544154803100f901660468d5719e600c402c83091aa20aa403e4059811a355c6ad921519e6342402b8059011a355c0048031010e0b1c30286010b5216b40a381351a3e0a04429880901da357403f846d0abe157428b830f0492393203fc0310c0a18042d485ad00fe09ac0eb84c304ce156c124830f0a2d03b630085a909221a74076855d0d6e145a0a3c08d23b2355a09accf3055235440468d570012180c2d5957d0fd235a202cc08d1aae002467980311ab6358415b828110a6202402c8123026a11b423b911b00ea357c67f8f7b061a342420486030b5635a43f4933f0ab904d66b0805919e602346ab8009010e356c30185ab026a359439c8d691ac6105c17987e919fe0c343ef41359ac201640918cf300620adc1408853101202346ab80091ab618142d681351a12015c03f8d1f03ae1054133830f049104d60468d571ac233cc01882b700fb0a04426912522f501666798031056e0a044298809102602346ab8009010e0b1c09a8d5f00fa359402c8cf308da446c67f81470986034c04f8d0902a650120a3c46d23b2157a03eccf3006202346ab82b70502214c40481351abe2134892807d1f6a474a03ec07d00ae45ec684413588ee016603e805700b234241848d50811b02346af81350e86359209ac08d1abe04d43a58d60826b33cc0468d5f026a00c4159828110a620242b186b7028e47a413a80131aa2016403e846d08e657446ae4147811a357c3a48d62811b33cc199814708da023436f8d60828f33cc01882b30502) (q (ReplayFast.packedGroup 6 0x102c7d88121081e102c20983d1079e067425a8b750406315454c8bc9049a2c2c2e5883111ae1e1446296cb203139467f182cf1c9d393615d83c910ee247cade4e3385b6393a6f9d1eb1069364e5f18d458c2a33f686982228def40741688fda8d53003ca3c4121833a048218fc0ad063d17fe71a8fa105963e520cec40f0816104c1e88d7d1f6240646bf82c90bfe3fbc3e187b529010486090840f0816104c1e883cf04060674ae18fb120320d9c15990431bc605f420bc1ef0757010c0d6419d87a20484207840b0806104c1e787c10f6640641408383040635f47d88d7f033a0acc20b8de3220e07bc021930f0c190486207840b0806104c1e883cf19fa1f043d98d450d52080c6be8fb1203235fc7fa82a7295a0acc34d8fcd04f234b43ae86b11ad2378c1d586bd1eaa006400f8011220e1a04a1986f7097a0482354ccfd0f7e103c20584130d5135a604c8d929a8b33f43df87b30f820f441e7840f0816104c7d886a9040652b46be90191afe0acc35880af1bc600440aa80e899fb102c2098c4299df0b647d64c43a0de3b641b58fb08ff3199433391d705891aa680c85ffa0d60b5c7d845b18b623ecc1648ff08b630b347c742e98d524fba14ac7a1042a0f7cade8ff3123e0aec621422f881e479c205840307a20f3c7268295045e52245c78b830816100c17482c9059a394416583c11f4d0ba62058fed1fca0da41b38ec314563e32117c2951c9a0f3c8f38b8f07a22e0c207840b08260ba42d8914f02fa1fe43b0878b176e18943e285ff15ce524c126825703ca07cc0f781a717722d8453a918d042a33bc2e493d5175a57141174cef8c4a1f148cb8ba50a76139c270944b1be517fe0eb81ad00923eba2d8d1e70826102c1e78b8f1c9a17fc2d8422f845e2eca2ffc62522ba46645dc85d70baa2b9c4a98ba48b632edc3b7906e85d30f3c1e882e9229a004414642e987a20f3c333828e852b0f441e782e9052a0f3c1e882e90132441c72691e7171e2e0c207840b082617fc05b85b125f22dcc13e8d448b630f441e782e90826102c8f3840f1c9a17fc00f914d0ec2199c056800f171e2e0c3e286251f022edc0da85b08bff2e3c5c186fd09b20b143e292170cca19d4312914f229a2edc00880f11f0216c67a28ebd1c6615bc7d442e99c9a0f3c8f38b8f081e102c20983d105d216c42ff86fd0f8a18945db89ef0ff20a4a2ffcb83001e02b41468b8f05262144179825703de29d46b4812f1c5d17ce2f985ff0f8916c61e891071c9a0f3c8f38b8f0816100c79a84d9001e573414982f327a2079497c85b107610ba61e891071c9a0f3c8f38b8f1706103c205827b0526214416a82d71ef60ba479a84d9001e02cc17993d104ae07bc97c8a7519de04ac67e4f7ba07e0d9c8344e4d879e479c5c783d1170639347a2c27d16e53ace1688eca9d1354d47ec4e4d879e0f44205841329223ec2725c0b72855364e696860c9acb3b1476082d71d651fe61e7856b0362524c0c291e70f521fe45dc47a9860e1ea412b824d081e102c201841307a240644f88b51067e29824f8c3df05011ea6207840b0806104c1e883070f5240641f9856b01460a041ef89f08f5315ac1e781b10816104c3d44295a6f23d3c333829493e32b4c128833f14911ea60c88ed88b3f06342e891e4812b524c04a912b2d4a09748f3833f14a229ecae38aaa812b364c2cf80950fce1884318825d1aca1ea416387b5290227c2046c4ad08aa1b3c72586170119392eab68ca69acb18843f3825d0caa50842d3859f012a18c416387a90f6a44bc0788e4d0022392c37847a98f8a1ea46b24dc38e124f2a04ac7bf0f661f9c3108631058e0254a208dc3225619542cf85a7152238ac726c631015e0b1c6c985532bb203c430680111c9746ac10d4dc387a212d41e7825d1b270cfc19c8a8c812b0f4425a87bf0c421ecc3f383cf0c62174c04a90411c4a359a6b4cd6905ae0b646c94d699b860b546cb4d678666521c16b82d51cf135966b28f0105920b54792829f1c453596019829f19a1358e39b89d89ac30bcc987941a9abf357c20984111e6d357e7bc840f2071357633293ee9ab715049f8909e9ab31e3c0e980c50769355e0d4820c9aa3387c0928e889a77007ca53408b84ae022c1064d278aa21c642774d1fa0260acc7d54d138e324aa257ec8e111b2486430a834328fa557c8538afc9a1312dc9304cff8bc6449a679ce2b1f3a3f7c1678e4a91573ebca3b8e30907b032441e88ab2662507a447c68f0862223c3854c5da52e3022611cc23198633dc5f74c2391c2235442e90d111b648945f64a91a15e57923abc82d0ead24c671d82d305b63e32478c4870491224e38984f290a3405c7cb8367200d2096312962890271e042cb92ea8ff31dbc47947e583a60fac9cd47adaa8646cc8ae47aba19a49fa375c40d08163cf2355c5cf113646bc98a44318d1e00e421846a58d160adc84d46a381420aa416786ea8c07189c27845f58066388c79282cf1e0116ae31095668af7188c95445678c4e13b2248c085234a1cda247c6a505ee441223bc54d260111cea3081b0889f1eac3d6917128a5112624785de8867414c2098f44882f0f047f7441588ea10ca1c5c5d328c10dde0069346861b0634498430784264bba17cc197031a2cb2179c00f262d0a760e58661076d0a4613986ab2226) (ReplayFast.packedGroup 6 0x558410c8315119620143ab443b882210343dd84050fce028c1e883cf087616845af943f2542272cab08a73062a0cfc45585b79d123e5a21dc411081a1ec43dd84050fce1ee43de80a307a20f3c4f486f714ae09ae8838a19058a287c190972f14320b1437d8a29220e50fc1358315139509ae58f943f03ae091c2d385b728c2513c0d8843b052609ac5d4855b258624f40658e58963f01240258292963b50fc0eb95371c622c7419f8f0904e64b0c768804b27de16241358669231e24f258ed4891f2e453433393ee94af54dc718916b254208644028f851f2d27a6208840d0f761f8c20287e70f72028c52b89e894f71dbc5b74a5794ae074c12391ab01ea047c5248ae1067e1504393931f2022594c5714a57838e4edc51a93bb023e0214a5493e70bba157436f90e293d3104420687bb080a0f441e786f690f309f419c8f969087175c09046f78b422d3c13e833911563e5a2d0c7a1042a0f7c2d0887910ee212448f87ca8b433e641e4408b881a1eec20283cf012a1e840458b532b7a0f7c48f887707920aec72b85a08117025420280a3079e022c3f385b115522f8c19f83df2e7d16c654c910f14f5022e1e587a1012a0f3c0458a9911c2234c46a913910ba4d2c98c96c117be1c746188bdc81171f9c1e78b23012a0f3c5f183df0f420f4420287bb081a4c3448f887707920aec04585a18b621bda045c28d1456022a242c531084e1352046d549292644ac6fe8655163e2c842de8b1d0a321c248f3808c8797028c1e883cf090a1ef43f187bb0f6210441e580330eae232c6988d2f015e201402593ef258603c433186650d3e34246b143cb879e028c04a8213090a10143f1841107a21ef43dd87b114ae10343f387b9057627a42b183cb29061684090950c8797084c4ec83cb1952174430a92ad11aa21748e18223017a04e21e5c2130f42210c5f1861528e2234c46a887510ba0f2cb60822106a62f740c295db2335295e0eb856b031e06c46858ea31a1a3aac01982d905ae2a447008d5d1d3d27aea86860c93d32f848f38ca707c2210a465c03319e6324479b448581460f3c4f48409090a232c019875719a233ca465c485079e02546d789e90812084c0518a57027202f446595491b25232e0eb81b1119512161e780951b5e075c05183d10f861efc3da8485220e136479a801f05e63e44a3088cba84e2f82242c3d113d20f3ca3b87b50f7e1f0c04a8daf03ae10240518d251f0e3cac465912f090a1a8425489eb17c136be1e789e923ce10241ff82130146210c2048f811e7933ce0198f2499a33cdc8908c9185923c024f5c18f1e0a0b247514485a85612148d148438f424db41ef88431e6221dc1e482cb059a0b2470d49e981463d4a291cbe1194e242c65241398272334478082d51c4504e6779974f1c2d02561f3852301460f3c4f489eb0c421f9c6fe9417021e026c04a8ad9170e299c5b28079066e36ba04ac9eb0c420f444f480a30fce0f3cb5285a70486182cabc86550a32505c08f810f01ea37f429181390ba60f3c0d887e7014618846fe809501363a8c6d7818f22e904e658e8a5116422bfc063833700ee4884938813893d7148c05183cf19222b6459195612542047c52889eb164132468f380a3079e32445c78b8d0ba25584950811f14ce2e24295864311a644e42684c9181460f3ca34821313d2028c30a883111aa21741108223030a3244197c32f062a5582648c0a307a20f3c05e882d28ee3e1a4f4c409014650fc1e789cb014627a24f8c40913c7278c4f4c3092ac127960208dbf2b5124ce7158cf28a470f9c0e3949301460f3c12387a90a4625dc4f491ab023e24cc4f589e48f53047c04245238146524c1e79469079e479c0e380a3048e1ea43d080f50a4627c442392b50f0a047c5c38b8915471c9c75649f1879e028c29181c7048e03d412185fb287e46ac08f9399154a4ee4777893c8a47071c12381c72356047c2918aa50a7a4ad464845238a56148c95a8aa28f532e3c8d5811f155627ac6514381841e45aa140d75111ad08be3f39420824318949618e2481470f441e781212586102c2018381282a38fc05195db23b5028e1e8841308063e2c7c78281045e0fcc051824d0f520f7c5e94381845e0f447c78f8b079e0484961840b0806104c1c087a907e6028c12689f117a50e06312826f0b060e04aed422f87a23e3c25a8f8b079e048496191e7045e3204109861525de238463f88d50c4a217454591891b6a2c6254eca9d16953b060cb818d169539060e582090b4a0ec2702cec105b23812705cfe11c820b647ff4e079c0e0b2c1698eca9c0f381c1668e0a9caf403416682cb1cad38fe8828667229d38c671f8e309f33403416690509c4b38948c64f8b87a20f3c09091e71f163e3e1e883cf0242103c20588aba8ee44844f788aa9f1b0f7c43548ab9c7e22aa7c5d2c307e612d462b8b7518aa084c54c8615179209340518b0b0c4a20c446a885d04420614a4885889ca30b241668fc09c730b2416a8e429c5b39447d04cf399e638b416d8f8a9c5b38b41688e388def1bdc7cc4f85aa6e3c267c682cd1f593ae66b282cd1d713b0e16b8f08833b52b47d84121a3ce0f441e7819d1d86048462b8f81867230aa7bdc2d71cbd28c61b086b914613d567cb8ec906ca401a7a2c01f002203a2761c40f0816104c80c419d8826))) (q (ReplayFast.packedGroup 6 0x2f841e68bd29b5f18e45a587a115322bdca0692a1127a150447088d311ae44e444d931926961c745a184b705fe047c59b91ed0d9e45d423f4d9384265aaa6aec1671265352e30a8b2d181e2d2a685cca702be2d2a672d4d51dda338e2948ba1237a2eba66ec0a30831332e95e893c996f2f0c19a8bd29933237c4438c71a43e2f0a620c2d1207125363dd894c97fb238446f88872d512ea63cd86d118652cf628b808491f30f5c47c8220963b2fb40de806d127a49646194ab3a6724962513c60516390e0605183810441037606e9290944b53547548529127a3d745d748f9841e46e22f4c0c7043913fe2f48ab317fa28941268b3d175213fc67183e31062234c89c81d304a223e467287a10f0a1f2438e84d119ba047ca2c95b4944b289c5598bfd18822cf451292b5199613fc6718ba9193224f429e884707a231c264ccab32e5e2ff2620cab317fa13fc6718ba903a60f8c123815f19324a8408f83cd127a3374638852b1d6d2ace27f8ce311f2339454c8ba891f3479c2f4ccb709fe338c2e48d0b11be221cb5183fc8bcf03e40de852708aa2acc85944ff9aba2ff46a58cb70fce36d459e81bd1b263394316862109fe24f4466825d2ab2337462c8ccb0e4e149422a85bd0f0a17ac2ce85e90bcd13fe6ae8bfd1b6a2cf46c98ce509fe332c0de878511f2310227fcdb5167a35745fe8d4b196e1f9c0de8d9319ca18842ec965d22ae2ea466e8519042213fc9f24d5d9b2633943c286211aba36bc49e4d5d9b2633943c28db5167a0a0c66585d92d4a35726dacd9319ca524c6aecd5d196d36be8ce940119ba332c6d6d4650bd5364e8f387a50fc232dc6c9835517f9364e5d48d4b19c6364c67283dd2439364e6a58ce30f4a2ea447088d90f1e48641f687df0e3a1cd4620970319b9352e6a5931d19c9352e4648d4a9abb482c49e8d931aba2cf26c9c2591b253576905893d11925d045fe4d4b967a352c6ae8bfc9b27352c5fe85db234233946aed7131881352e5138a251a9632dc620824f0bb646848e38ce49a97093c2ed8f1f1b82010ca604d41ae8224f2698c6212d6d106e2e6841a8bcf179c9b34d2f8b9a1b3cb6f4d0f87be262a369c5cf00f21b4a686c0691e3d164631687a10c3613442568590886b176c12781c704090be69ed843484db0be41368ada9a17502431f493192623fac71d82cf1f593426078947499e740f47e182b31bf533462eb81f52bd932462b194552c69315e62b904298df343c6a083691a95319e7bf836b1d61315e7d8836720dd2f7673b83691ca52f267d893e11bc52dd621084230a1e0212190c3cf06422dd2297c08d0b6d03ce0798c7918de14bc6334b21a3461a8258fc76f176d2c762ef8660953b0084a8d4a1f8c5658ca078c01f002203c24f4ceb91d6921e62b19698905b19f43c5802906be1d8a3f1d75b1e7916de62a8c5716ea2a645e445b19fc60b5c800443b9f2a39447d043cb832e489414dd0cd28e502567c285b6811b0c841e5829b012a09ac05183cf011a16c4a498aed087629422d8c3cf012a0c84046829b0b620f3c04a829b04d6028c5f18aa908770f7c19f956e811b0d3c1e780a304d6025414d83210796023413580a3087516861de8418811b2bb454c8b230c4208bc466808c86430a6c3d08095079e2d4c10a83df1c9a0c8221dc3bd1b590c861908333053602541e78b5307be09ac1f08ff286430a6c04a83cf16a60f7c13580a32add0a6e8f3829a836b006400681b48537025413580a3079e0f845c783cb164a0ef4a498419195218545f2821511c2235442e834f0446031c555426b81460f441e787e70fc61eec208808b04d60a6c5c785a119510a6e0458411081a1eec3f187e701460f441e7832108762ee414d8a75067e3cba14dc1cb1336265c2f68ba50a7620b414d8bb6905b175c09090a30def232c0568138887709ac20887bb01460f441e7843b0b4344c430a8211044602f441689ef027110ee190826b0116104420687bb0fc610143f380a307a20f3c10892ef19da175c8c381cb02423c7c0d081a72c26232c09c805f015a5472190c26b0116104420687bb0fc61f9c3dc80a307a20f3c190843b0dee2d3221dc61504221bdc2e488e1153a235442e88db0446061405e826f258604e2190d2db06722dca135c08b082210343d887bb0fc610143f387b90f7a028c1e883cf087616841908bb910f22b9c1358b1c90f3266c4cb81c729322c841238a7527ce15042eb85dd176e2e9414dc29b16e50c8643c89e9169a2c748838a2914320b1450f8321163e5cbc56880c71c3127a61098a47148a071ca4c8b21048e2b449f380c70bae33b40cb8619219e489243cc9e910f2443c9508a5e9643071c74249e9838e091ca4c910f1642405c3b791ab128a251c4f4893c9643071c1238339021e2a5a2d0cc0d16c2443c54488790b422bea52bd0071f460b5c81f4879a3f23cbc3a48f4c8b4318542f68bfb0a7618ec46a88d721a2489460585d72cf910ee04587e3079e02545f2408b88220f3c21d8095011608541098b5288771eec21d8405081a10442d046f78b3e5a5c797443b8dee10ec208840d0f761f9c05183d1079e295c3c28b2110f22f12590c61525b63d343a38749269921e64f7887894af00cc7a649e98bae4f9a455d39921b91bde0518405082210343dd83d1079e50fc8b589cb2542) (q (ReplayFast.packedGroup 6 0x149e298851f19ae3d7467443e58f4a0f92186c25b09fe0c34a0683cf0a4e479c5db878504b613fc30996fc8a4f084c8f38d0b1532149c57b946d11aa4a8442e941f1279149e685861302be36d21e6c2132d810c365da821304b613fc30d8b49079e32948f38ced131e4a8449e830d1899099e07c84550a4e4f0212dcb1d2926096c13383d116fd099e58e87e7163a096c13380a31b9e187c3298655284216f428c8545127a0f341e88b14879b28041e681b1285a329c649898d193d28066348c7718fe26363678075123353f42f54267963a1e94967425b963a187c48c94c50bb6096c133893d0ca2373c28c85451526280248ccb1d098611248f38b3715c62edc3c289191b9e2e84502898c923356ac48c4b37a3ce2c740518dcf011a1f9c1e7822f1a6206c449e85190a8a0cfc5e9942d166e2d0c5f0c6cf0e4e078c2684bd39d823ac258ec4c308922c741e88c7c963b2c740e583bd098611248f38ced0f0a0f845e98921118a3e3c045808d079e10646268f0304fa335c7d88acf21a92f4eade84d1181233a4126811f048d2c7605184c308920f4463e8bb523ce33b44c781d307c6091c07a91ab023e24f4674852d09a23a844d24a93867e031c12d85db29823c7c0c2806914870874520d245027d28161f481d307c62edc12387a10f0a03d4ba0811f127a2a8c5d74a01976e2e845d789e78f0a36b24c7cb492b8e30224c6cae32b8e2d724afd5bd176d24665da825516b923ae3c285c90c7a235c4628bbb1785112627f8187089115465d785290c8511262a88b9708922d7494f8b6e8893112449e8551172e22ee2a087eb29a911262a88449172e44d4672810f175e2364972852924321c74aaf8b6e8aa3479c224c4490aa22b8c45d8bb7172e0fac4af893d0a824e0a45dc4490aa22b8c449c3bd07c6071c126898f131a091ca4c93e70b4a0ed418483d1083209ac5bf455188922edc2e58551127a150484f88d311ae44e444d87a109a22ebc25b811f217e47b460a8ba08aa3172c5db87a10aa22e5c1ed88930f9a24948c58eed19c6190a449c71d0e4e30c45d74551a54211265db8b5d07be15442c6893d11262e5c8f588bb10fa14a4ab484488b1b47ac4698ea90b1e16346f848938bda2e842e385ed2c162e822a8cb5d07be2b8c86491eb124a234c687909f1dda2ebc49e91bd174111265d7973b16fd08665ae8ae3037a479c95c8bb6830f13fc10c8449030e154430a975d199515462a88b77221e5d7449e45518aa20fbc3d293510e3a26f44af8c33197a24f436883451cd9154638c8627038e185431c8cc50f421544469913907d61fa49a58cbd023e42fc1248caf0c1623ac54945518c2a18ec3498caf0aa224f2380c2c10e012246a1f9399048d204e3b288568d27185498945518e320394b9d85510c0632f425594b089f7031c19d96d0830f086422488930426185427d8187196e0f6448c9706830f1e940c383bb06c6072c0eb82130c2a2fb45bb910f11c224f446a88d910ba48641118221019a061449c8caf0d9e14ec34983d723921c7439a8c708d27238446b889b118a234c87e85c90c2a4f3ca59859b038211e43c986931121061e0c386e7196d061e0c38c8889f7112427d86e70f0f326447046e78c2a5c6a27dc8930f4a061c0c9c3d31911061e47088d92432235c46288d510ba234c91990fd0b922fb45028a010426185431c8c230326061c11189e707ae472438e8735197a30cc29486d12cb61d34a3e876d0ed2165c3c3881309f6027c07e86e693cf4f3c2cd8ba89383084c30a83d912320fe44f382230266049c4e049e7906a217487e88d51bad224e30a88932e36303c605489397da208e54c8cc48893479c10c8449038e09349db893d0a46290c520854111c2237c41183e3256a091c66c80f5189e578c9fb4523849a071c30a87a107c6091c47088d311aa44e442e8d932696047c1e88c76889313fc2248523127a443c395c3d118fd148e22488e111ae226c46288d510ba17241de861504ae17b466c86cf0a7646243cd81850b2e5d5c10644498f422a642e488e111a6235c46f91391136208c5f09319269624f438e8c030a8212dc17f8bf70d9e2f0c1a2807723fd086610986150c7213fc2918bd302be20c446a88df11b22174443921913ce18d43c783ed163a074c9b586072e1e17ec30286090c16086404291c90e3a1cac3988c71044602f4623877507a65a843868445058a224c30180c708920a4449e8d5d0be931c66448cbd07a614a461989a316ed311e90f8c26963b148c5e9883111be221c46b91af11a643f431c8263163a027463849e797a620c446f888711a644e4291863909fe311c4f38dc7198a1e8498c934b0e3a32f4618953a9b8f237c443920f243e313a4f3cc0b17da1e841ed89e70f9a5ac4601871d186224f26d7cc0b0b2a2fb2623c83111a643f454c809d19892f4e2918213165a352c3c78bd30c0e1e945a1852918772bf45824bd3965a18e41318af707b24a5c733893c8a4713fc8f386151b5e20c446a885d0a4624f46c98bd31a160f3463f4bd38c2a36bc41888d510ba148c49e8d9311ae226c469913902be1e8454c8bd3127a15042e5878526324d2ca3e871d188e12dc17f811f23da371c8ba847f187536d63c2947d184d148e0af86150c724a841e7852297c31e8454c931926961c746188c0297a7) (ReplayFast.packedGroup 6 0x22aa449c7a50fbd1f76946870f23e516e63ee87db0b72556a41bc1d12ae1071600c81c527991e1e39a808522e11d4e296921a8a4f0d1c1a18a9481a7034c1aa44638e32485a088c1112359112623192f684b7154c8c14219a7a60474014419384b608640c9808b089224f429383472b364c746278c0b049e0fac97d91df01ea047c440888319d6226c4109223244213fc6e78cd88a4f24f41a3929f2b364c74627445d84220f64b6844498bb6531412c87212eba13fc109861b0c42194498e85190a9a302c4368c0284b708640c9844904b61174bae87871811096e10c83d9243a096a224c21903261124293893d068e1d4cacd8cec8ea7149c49e8753181226f4674852d068e313436884b10e3a1d54ba288fe8ea71e94b23871d0e6a3134674921f106e21f2293c5270ea65d74604475399da5c4c6264527a50e302412dd29f1899086629386210326176c045825b198a08645f6824f0ca2146412797412ac224f407a811f186632f436883450e4e4e0493b42198116064c12d8cc50432149a086c4b705fe1cb439996650d021c3408642198e4224f410887851be247ac9b988e3112e20d447a8cbd043203d42a28a9b217e1c7465786cf0a7e4e449c6452784b6022c6618449198a1724a3688d7118a1e145d4425ba63a022c661844919861e942e4946d11ae2314b238c330e3a1cd43688cbd12761e6a076c0ed1bf90866a0f84fe832708640c9852704b62bdc9ba8b4b2b360d1c6a045dfad8a5aa2293c1930432149cba085df12791c1e08f94592175177e9ba859523be220446291af0c92313a293c1930432022c98e88171b5d086604581930bbe08645a485351a961e9461d42198326177c10c845d927a0c36109967a8433064c10c830d1b8e20c2186c59519d908660c982190bbe5034186883111be221c3d2853515fa057c1fe8c2708a30f4c6f4430d8c36084c186846d147e28f451c81d30f1e0fbcb8787a526a21c740918527021e075439a891519d200ac44983fd10fa220444192331e2246bc90c92070f46557c3a9859908ba116c383962f08a1224e1a18c4c861b335c367830d0f4a4d4438e861b0e6a33a4256939f2c4622bc384885d18fa2a2c1e98ca48433064c2ef88eb127a08640458263281a224c045806d183a302a475c61b068e4af47a08c089127022c13181930bbe086429a87a5011601b457e8bc28bbf11240c98b490b2a33b440b8c0909fe0fbc2ef8893127a477c44088c5235e19246264893947628fc071c1d30176043c0ea80e31229177e0c984491692503466b85df127a477c14180751102166c8ee45df8892064c2ca8ced09fe177c89a8ce88bbf11242ef819316921654676881718120fbc0e9878f0c6a022c27b80bb0c0a19841db83b506ea0efa362c6c52b22135a419c829105644e442e922d2695064e0c986210116084c596931d198a1e14ad58bed112613fc30d88eb127a14e44368cbd03a61e141f5811f0492182485d883291d74674a008cbd2bba32ba449c08b165a33143c295ab17da5d0444948b5823e4392449c93d01162cb43c295ab17da0a0c6578893139232f2449c08b127a14b426887271246486445a41938116330c2248b2d1062235442e83cd16ee057c0c948478a3e50d2419c283195d1cae29f85eb1136191a369c323077e0ed2324c6d124b2166caca46478ba201d4609450d87de074c3c786350a9e19241429737048e1814305850d06aa191c2dd464987de074c3c7854f0c9a19241aa8e830c16318c92345238da601e4419889e84b7205c94f8b048433022c661826318b9022e045821904b6224c5ae425b81160864a498bb504b613fc29a86130b9218f4469913923ce257a1f4c59726c1022e10c808b04b613fc1f4893d0e56524c2918a3f147609340e383e3256a091c66b95dd023e33a2395d1e729260324109861b19da495434943e981164edc10c408b84b613fc045893d042608641f494931b6230221f4c08b07d2084c12d84ff0cae24f2290c85d0799022e10c949307d2096c27f861b0116302429a949311d63022045c3e904322a64a498257077a0d3c1f0841907a2022c63e43e98432096c27f949323ce33b429a83e9127a211c39543e9a926479c67684ff0a6a186c12b834f0a420fa466c85c70c7a235442e83cd0e5514861a78257292617b48f38ceb09fe33b429a855719b23ccc45387412c2d0fa604892fe861b14d42988cd684331484186821907d22edc12a825b09fe1f9c3108dfd174257744c78bae8433148410c48b7801a5af2290c8b70a41263e12a83e7023e505a45bc30d0fce188412a8dfd04b613fc4e9893d019238a4b6b91751b71148610985208caf47ac8804521861a18843f3825b09fe186c2908af70cae2d0c466965d127a03248f38b4b07be0f8473296d722ea379a32bc62f095a147c8f38b4b0f421c9c687891f1246228c459961e8a430c3412d84ff0cae148418686210fce096c45b8a932cba028c4c795c717ed22de8f3830d0c421f9c12d8ceb2cba3364051898e8a43096c27f8657127a186c29091e7116d1486290886d895a21b245bc8b71815195e31087e704ba195c4668a01140a2a4eae38c02940b1e84316861b095a28149b68d352c7d2816aee8bf6940309743f3865723ce48dc66c498f89fe24f406480751c525b5c6dc498d8e12397a329d5b50ab5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c30e85630c620d8485c854f11d2196c8cb843725020bcc1bb92430ee61edc2759455005212e40bc849e86c316542e9836107e613f465e8725102e2fea392cdb50ba60fcc65e86cf1ac622041fb83d9178d0d8627e836107e6174c65e8725147a2cec6f38af0947b16541f985d3197a1b3c2e68afb042228f45a3973b096a0cf470d927c947b350444096748e4b292c6f38a5e89fb4dd41b0932509fa36d42ca8a9689fb295427e937514bd13f63c291cf120e44e4aaa43619bea174c30e85630c620fcc09183611b9e42e42a788e90cb6465c21b825f25020bcc92187730f6e13aca2a84b92596127e34084610d72127a1b0c5d307e613f465e8a3d06c22f6c39282830f0a2f925edcbdb1c02325a1b0c5d307e6048c27e825f0d0637d430e85630c623a248c691992d1e0e2c26d9243039e05ec9a1879106c20efc63f4a3d87e6048c12f86830a3238fc6f38dd7167513f69ba84fd1bae26762ca8c9689fb174c30e899d0c9e1464a4a8e6d031a074c9ba8df50ac618c41f98cd50eca4664b478a3d28c6490c939879106c216ec1db845307ae3a1c1fb887d10fe2204919885d235e08740ec812500ea13f266ad66f0ba239924cece6d031a17440e99375024637d42e9861d0ac618c4b758e89231a4664b47838b084a110c6479243042e3a8474f834723be2674914887d10fe1664919885d043a04942ca84fd99aa13f45454ea1896e11949a14e9f80ea1aac44083f707ae243432680049d1359bc2e887651ccb4cec7324e8583a637d42e9861d0ac618c43d887b9231a4664b47838b08860bcc1bb9243042e20b430684b90d023a0e3c8836118fd39b69ba970d1baf14fc6eb4e65868e4a12674cce91c31396e2ca8a5e958b165425947ed87ee43c49bf479f8b2a2b1228ec51d0f3d0aa615487ec8dd710243754d5987de3562693c0e51a4d39661689154813f0b6c04f415382a650e218fc2e5063d0c861e883208d4b00c43524431899e10c26dfc1411b7d08be12e822e81770fac05d4e578c323dba5cbc08b172d27d62eb89f4816b17f405a4e15804e4f1248bcc0b122d362e2618e14897f14fc25f409f813e362a726c3472515060e03481829b370f7c8604bcd83222f326c8cd9b2c1a04ac6c84e3f9bae2bc271dc0af2d4d17a61fe887f1102217446285e921e64dfa718c06903b138ae3c893689c4b5ab443f4e23902e2f9270dc3d915f538062e882112bea0f743b2964d2301367e0938d9e80ff072c03f4de787ba5c741fb970b030a22042c7915d118a57f26ebc61d0ba6431223ec6cf0b9a11f25e7c5630ba6493c3c783ed2c8e1f6435f87350c9a2f3c32d8437232e07bc8a94bcf8396174c31885630cc20a740e296130d622f3a6e3d6752cc621fc3b2885d2e7a45726dac6d1243e358c4404daf877e23aa6b1c8c5263643cc3ca4d5d87e6335c83f4d4bacfa17aa6a0c61d0ba61494b3e4c758da25d4c90f4b118a3e18742e98b11273d1bc6113861d0ba6158c31887a518ea43e41e9871b26fa1bc411c87da9a6b0fc42274d0b8fc243643bd8c7509c2550a1bec37d06fe45724dac387136933ae0d786d699b342e42a78cd8894318742b18631217210dcb91854f250202bc2504ce98c9a396a66cc65b236e4a024dac38922b91cb630e81450ba60ebc1f581d3023e1c1cace90ad19b2384c1c586b10eee1dcc340872d289e0efc4da4ce5823e55841f581d30e0e5bc466c81ab0c9a5172671c78f0c0d336630e85d30ef65bc48df81ab034619ac87c860b0fc9335e06485390c36477c43f888510ba20f49ad821c99970614b784cbda3421f8412d825e996f1decaa196f1035618843f08c7501da4f52657c5d324ce0964af6924a89fb178427e4ca7834e072c1f58891038e069c0d081f1145a0a84b094135a5ae04d2232c6330f221192652d45528ce0bf228dc4ad0a3504d60e3824b214204d259ec3472d9d108e21084231679308e3d296410f1e072c2eb90f924d2158c8ad87290ee6308a64fc3f12ad532663d28625104a5bec8cc444f889e47da613cc272ac1324e90f8b0898ff18748ae838b28c605e41d94c7d90fa21fc919885d22c131de12c963a8aab550c2a685550aa61eb49ea92cd0cc619946b14c719e5a3cec1b38ef298d324f46d8818682930524a2881a70411146e28d930493eb069c4fa4c6387da591c46e878698bb031c5214c4f8192542a626c3eb287d311e18490ac9877451429b4c278342069c9cc4c23947a3c3260ec85d182b17ec107972098274c3c40c4c0b84ea09dc193485f8c2a217a5d4c4251751300e29f813e97ef176c0e3824f07760fac9af956111ba047c04293e6810f0eec0434bd38e32263a5e1c62b274d2ea625584ea969705343284b4981921eaa5a1c11f21592cdebae8ad08f571eac10e4b1d8c4e4ea2520ca411b252c560e3835b87d60ec41da835b054228b2582d21f178d1c46388843989de13c421c932a95ef13ec25a4a938a8a4b722d4c5a921c917a62f484b4947f047c54d481987d64daa07fc81901fd09060e3824b214209042fd82170f8a47f41788168947b118c1ea4a3b87a6111251cc317140b0dec4994a019bd2481238bc3d309691c4638b87108ef31de4389921693a70f241658222821314b4084498f8a8a4aa24afc3bf1e3523fe1ba83b691d71e3c1f7952a915f0fc477c943f010a) (q (ReplayFast.packedGroup 6 0x117425a833d014e002c0bc83f30e42064c2e1821104521f8470d8d95161111761e983f30016029c390849f263a2c9220ec179001626cc0c940a7801605e422e8729127a186405382718f3e12d2053c45d00160f740bc8729127a18642b08785042218bc16387a11b364ae47a388e31146217443b81c1038609c4053841d23121bb41e4479f87ba08443d08d9b2b36217443b89d28e53482c22e45558c32186c27f445da63a11742aa800a88bb4c7422e800b09660844b3d445d88ba1514005821107b24a7cb4a8c4a88bb11740bc81930c32002c1e9872888bb0d1c0bc81930c32002c1088621093e0f6422e969515ee02f46898ca28e5312d41088e252d51002e2ca800a8dc314945f045e9918a17aa1b0c7850505002e310849f02f2002c0c983610bb6499ca6282590ca245b428c854d09665d745f28bfb180e1b3c22a96af11390d86310800b0f3e1f84aac872902f2064c24f85e9031e4a7441c885d263621fc1b086e08bd31e7c310800b0fc255643c68729093e17a45768af121d20f4c25a833d2066053c0ad81671cea455c84180cf0b46149457990e515e91e7e394817903262bec0c78c75178d1ca6ba0800ba63a002a378c7791a6917a68748f728017127c00585e9151225145558947010d17a60bc800b0326186437885e909691c5eb3f8d928de30f4c1098179032618642e185db0c42127c5f291df049e21fc440865110ba226c28c941f231232740c2854f150a10d4a148c972dce328a005c1790326002c52f818f18ea2a5a005c00b096a05e40c986190bd3364c42e887f2d51002e0bc8193093e0f4c1a3800a837f18640df400b964a27b40058aaa8ab3170c367931108f9155694f8a968a371494b22447591fe23aa0dfc18f1b4a166c9b841bba47e1e5a005c18f0c32170c91483fd0b3606ec0df887f11024dc442e90d1235e4b1c3b5821d1cae076423a800a89fb33dc0c9449f82f20c1c0c9430da77208620bcc59502f108660e3849e82f34c741f9817904321c8427e830d1b8e598c30d8765232e1e7a186c4fd0ba618748ef8cd710fe0c3425944fd87e605e410c872109fa5d2455f44fd8432375c61f421982f2174c30e856309fa0864933851b1512084c3f0864f21722a0430d924f2582120c1eb8583030a17a228dc61d24ce5c8c0a281c7049e1f844a28947093d086627e81790ba6187431883f30aaa086428d87e10f4a193caab8903125e308c2ac451b8ba618744d68a8909662fec63b82590a6259f46038881116223dc588851b0e3a03d40e58caf27722f1c0d08343017e0fd425a83d7069a0afa10cc1790ba618740a281c7049e1f8434193b90a3257ac0d086f1233a251455f89472cfa086444092fb07ae0fd41a18a968de305e412786832e8215622f4c22124f20fda2aac4fd02f253142aa931d151115561fd817913ea531430e8145038e093c3f08945093d13f62e9861d23be21fc42e84fd19b24c746ae44fd8ba6187466b8dd709fa05e49348bf317f61e945e791a089fb05e430e8145038e093c3f08683277212cc1fd854f1442127e1f5889087f7174c20f80850e9e476c3db9494861b217466c41798b2a13f40bc83f3061a127c40b872886c35aa438b430d82f25bc40d581850ef637d42e9861d06c217a4259861b061a500412991bf0d0619ac2aa918f06660f5c1fd92d310fd0c360bc83610bd212cc27e830d1b6a2a5a2f4c17906c213f42e896f1030a1dec8cb93250de212d419e96a9245222042cd88c50bd2473c55f472580ea14cc9bb81d88de30f4c0bc45b5867a566a27ec59507e605e427e849f15f64a7c58444fd82f20d844b4861d0ba61dec8c684252de206146fa84fd0966186c8c4883b11525d046728a5f2d3e2d1a27ec17906c21dec8cb93251676375c52f449f9a1632da1b0c7e11a161bc20bcc59509fa0fcc30e836102f203b43f0849f1c4513f61f9861d06c216d40bcc49f06c205e42e9861d28024dd42ca84fc893f0d840bc861d07e6127c07687e10e4a16540c685d10966186c4df87299b6a2f1a392c3f30c3a0d8424f85b581da1f840bc8ac50c3616546e38afa893f165424f861d06c250042da93750ba6187466b861b031a1744109918923c631b441a883910ba166403492331ac621fc36483fd2b4a1d2c3a09207159516d60bc93750965127e30e8361280205e42e993751cb6335c562436f86de4fb21b0c59506c2127c2da931d1c4516d62ca974102f2127c2e9861d26ea13f664e8cd71555127e2ca85b506c206340bc85d30c3a1c9424f87e10f4a193c87c84fd0a3215343d687650e52186c3d287e1031a1744b2092c10e3a0f5c7ac87ed07ee2fd42cb8c7c8e53205c5f9449f8b6a0d840c681790966186c24f85d1235e358c92e86cf17f51c962e9861d07e6097c34191a10a3212cc30d8cd715122afc108967d19e916d6ba0836102f24dd42ca85d30c3a12cc30d8cd7157e1b3c6b1849f90722a2a1b0c361093e1e146f38af1239e244c443921f15d1127e1b081790ba6127c3f087a521f21eb43b284fd2cc62bc227ec5d30c3a1f8432785192cfa220470e83f6893f05e42e9861d09662cec298967d1102324a1b0d74102f2384c6fa85d30c3a158c1b087e10f4a468432790f90ab21eb43b987290fae1f6c2da91f3047208ec473436182f2396c2e9861d1bae335c59941799bea) (ReplayFast.packedGroup 6 0x23c2145c6c92b2907360e983ef0f1e11d2094c1cd042e46e2084c8e111aa217430a807b03ae002c1f9871f243a06340dc88f880f70fcc03d81290c2a238446988d511be21d442e8887083a11ec5e883ed24260d4c24f844502120f641e1410988f601ec084812911c2107414588d510ba18548c48185093e1e94b23871d07e6111419a83bb039624e446c9219100228045e0428b8252238446f8887093e3c8c14583d92e0d127e1e9841c87870fe416583c288f704a437381290c2a04248f8845d981e2f1a145c12902120a2a20ec1290b9252ac20e8129021247c45de441d8252238446f88872cea04a490e83d711c22354868922500f6072c46f888711ae231442e88d3227218542e481090326175caaa9189030a18948f785830eca107c3cb87812e1e3264582435b82da0992145ca79066a29da094c595025105261a18d94825304a4145835b08ba1e9403d800b07e601b40a481930b8633dc20e834308a230a220ec21100160fb40e5841d18520eec1ec8f1b201910761ec8d9482931e94b238735010a1e3c0e583ed2e1e18d42b185d71932493c0d081a703e207bc0a48f1b076a0a84330802911d25604631816d0ee6107222ec00b253e2a521adc28b00164a7c628428b80f6072c09481090016303454387a50f1e591c1f68bc506861b441ad8c09033e2f8c1dd877507a63c6c1da828b18c62f548b283170d3e02521adcbc50f4a1b441a196470e6a3014398871d135626a40e585630bae189464c924f018606840d39451051607d40f8835b17f223a43af96a12b021dcc0b5841d8906476a1adc5252cfa23dcaaf428b9e36404a118c5312cf9070e80583651f4104a6094810900160fcc091826500f6072c1dd81c30f4a3c6c1a38f2e8387002c094836300f6599c30c83f303865874108800b09f60f4c6404129801601ec0e1821102521e94b238735068e0f648be80f9253e3122094c00b07e658746548cf719da175c0058cf719da1894108884f07ee598c2c7859910fa21fc440876521fa217444d91db233208c4a0f8425030a12cc10e91970252049423d8cda8387002c0848c0d0f4a591c1a391df178a1c7439a88830da21d4c60241098b2a04245fe81c284e30c5c49941c3821201ec0e3800b04e24a1c4de8085083a25040e187a507761e3cb2383550eea23ac78d835b0f0e0c5c14587bb0129107603d810904e24a1c16383f3018e0cec20e83bb24d2064c1a887a5250e071c31b8e451ada03bca74862701d2522c020804d1d92082480785a50ade45fc3dc9016883b042403d81c304e3002c59b800b067609c41b196670c321c5a138c2c702f30fcc1ea410980f60fcc08488e111aa4344bae8271137a1e9451d8179032648944d78a8d154a14a457e4271aeba238446b88c511aa434442e8615135e2a7c8c4818504e20f4c5554271aeba489449e85d70c4a46643b2965b152d042603d83f3021228ec0e1c9bd250e002c3d296470e3a05e40c981c315522a54368819e8387002c10992ef194230a429691df2b5a37220bcc3f1038e1e3cb8789bd010a329c2eb8c98821301ec0058c8107a6002cbae8ad10426291c5228ca925de33b465391df0016084c65492ef19da175c31291990eca21fc440885d118a507c3ca84b30cb6336c36a8c5081a703bc3119040818706bc36c40a78a7e59f203dc3f30016029c13180c300f6034c0368aeb066a2ba2069c00b07e6029c13180c300da2be2053c59501a62ff406183f300162064305820f07d6034c4b18965169a591c671871d168a2c1cb5485df11062cfc90c80e3014e557a069c07b1f89030e06980c302f1034e08488e111be221cb5481090c2a034c03d8b1915d6293c3d296470f1e1cd44688b128213034c03d800b169a2c5c52e8af902122d140e0c7a52d09034e00583f304d2034c30a88e111aa237c42e888703820cd4ab483d703a6090c10796ab14990706069861500f64af452740d380160fcc134807b169a2c5c19e81d309620fbc069824706220c744a64179801601ec58b8a5d0676566a061c615181d01ee2ca807b00160fcc3d280c302f2098cb23873503824a5c57a852915fa2ba20e0c0c311c205e446f88870c2a59d495e8a4a82f3030c03d83d307e6002c40c820f11c2235442e8615044206146718085042e17ec1f7878f03a65c3c46f888711ae0efc1fe88eb07620d0c150835315fe28b44eb81932ea24e1c58140cd87de1e3c0e986d3048d030e03d87a500160fcc10980c304c62be41ec806d14ba5a54b428b448187002c109807b0f1e0fcc0e983ef1032085c1e98b2325de064c061834d07e60efc58383b106861b448a689c32025030e6718b450f4a0d541f9826914ba55841a3852d2e2a3ccc3dc9652814f149459c407b80162d3403d861511c22bec46a885d23120f4c1f9800b1032085c2fd83eb030a2d3447088d703a618544b4896d164a3b0495e8f1914be2cec0ea9387145901ee00583f30452098c5a689c100da297a005c41d02f2002c0c9861900f609c416383d3001601ec1ee878502f20fcc0538721032618642b082110c5e127c4a789510fed01ee98e8621014e1bb4aac845d096a0cf40bc83f300161c840c986190b86048c10882291c36259c4b58b3b2ad236546d096d110fe22042cc859b0382070c06680c310ba231444d88cf2312201c03d85588ddb))) (q (ReplayFast.packedGroup 6 0x2ac482d965d2c711b9e31081d71db20bcc2e996a71cc6158c318800b01921e842e886ed255e597465a872709a21b9c8369127123e1784870876518391bb60eb800b191e478465546d5a1b214640c68ed90ba6075c310800b217252546478de30daa2ab46a58ab08dab06340058075195a1344373891f0bc2573a2efc1d71bea174c31681d30c4218c400587b90f62550c1c5915d00a2006400f8025042e20b443c84ab0ab21644b5385df155e186c3d08593842606345458835107221ec8d7859303b9177e0eb8df50b2212ac0c6800b0f0a1b544748681097a1b9c2ef8cb48dcf14b441989012ad91b5600582831956177e064853919d11646b47932a8ab3174c2b186311d0504261099741001618840c681d7156e4bbc66285d30ab23b641798109217241fcb538d9c8213002c55b81d7021232ca2acc5d30ac6002c50b8a1303a6188431881d70f721ec4aa1838b22ba10940288019003e085c41688790ab2330423284b7097a41fc340872511d232ca2acc52d1d0a313c83f450f80865a02284c7851f7d13ee2298455022232fa1c9c6091031046638e90bc8213323c8f0407b80f604641c9810909ef0f445ea4109838e093424f808b0c320f8c1de88dd1c2a4ad41e88c8118aa31ac3c28108893f09340e385d70c4a4ee41f183bd1e3e091c46e87a91b810e4e08c807b00162ddc6458bef04260e4c22ed2ef19850e4e0058cc70f42084c0e38a0f1416158c2eb8625194e5d748f788250b062ad43b28773084a0e4c658865b186a32e4b2d861b0a7220f448843938f0a002c5078a0b0a7e0cd495d8cbf10722484232941f0f9249cc854868119721c7438041d5a1de5a720bcc5090b75046603d8b1700160f44597407b896a002c03d949303aa2f645f8821302324bbc5f64119a926002c10985db0c420464328851902f22f9c2d58dcf17d616445f441798bb619440e593b90016084c3c2846d13ce2fac542854d17d257ac53e861b0192061411283931071046600594930f0a084c2b181cb0f42267c4d085db0c62096453e811917ce23a49578179106a44e426887c917d61c742a4845f2b8a143c3c597288233524c005825914fa1e143d085db066a2fac08c8393918a3c0c5df411980161e84109863110722484a0f87c917d21c74a4a9605096e1ee43d8811910f250ac8ae43358d9e173429f8785154617ac22a8be1113604ac23f41d583aa064cbae824f2926002c2e1830d0f0a558408f9329183e2a8464386d1068a0202186c00b191a48943b790d11212596c61b41d5849e071c31093b92926002c0c581d5049e071c9dc85db0ca2146400584f7010a1c9c12797412ac2086407a8935270223d46e489b683ab0facab0943f023e046c04289fd1459062e127800b1426285c06641798016507c66c8be88213065c3b786cf031501ee1e8800b16362cc4577821300f64bbc596407bae820fac0e9800b14a61e84109862100f62c9c3838b2b09a2247c42e941f19b22ca203dc5d30f0a002c2e686cf00f642b4a3087650f26241c48488c5227221742f587c9283e2cac38e9605165101ee07a811f00f503361f581c722d20c3203dcaa31655019eb2d8b08801701ec40b8393019a1e94005807b021205e40338bd5135626a43ba96472d421c7439a962b2d520cf443f885d04264a740ea8192819b033424f83350c2a042422e449f80ce3f12066c0cd021304240bc44758f220a8ca81410982120e4e47088df110e019cb82410987e6002c03d81d71032182c10783eb03a6019c084878f19c64d44b8780850eea1c74b158fb91bd20ff40ea887f0726064a0eac8e900ce0fcc222807b00160ff443f88811106217490c96c11eea4c6c3aa818504de1104a5e8cde82130fcc005807b03ae206410781090b2a5aa42ef887f1102339c42e88c5235e4a740c9877b232e336c8b38c5082f3019c0bc40cd80160332084c06700163922033c3d300f6174423a94ab08ea075408487a52c8e1cd40338bdf0a522bf45de4475801601ec0338475102e2f8a23ac07b102e01ec0c68067001631d45e2441da18657120eac15f00f50426005807b03ae0fcc03382632dfd03362ca8c0c80cf01ec0eb800b07e6074c40c83eb0bf6182c10b83d300ce238408488d510ba03343c786072e1e02140ea8343253a064c4a9847b28c2175461041d587a659dc03340cd87a6019c47088d510ba235c00581090c2a0fcc03d81d71032083c2fd83eb03a603341a6810f181624a41108193030a5d444ce86dd03aa4e1c48a40cd80f60fcc00581d707a61fa4134969a80cf0fac00581d300f6075c1f9841d0f1e12c4303970f0e3a0214066826908ea0d0c0338193031e06fc3b7929d1822328441a88390b32166c91988c52636473c3a58c95240e038c64d406784d220643c78607010a074c1f5970f042e182c2fd806708f651842ea8557077e3dd461e8c490dbe149482e447b8eee5bea23ac00b07e601ec0eb841d019a09a440c84b10c160d5410b85fb07fa21fc42e929d03260efc1a6878f0c0e02140e983eb2e1e23ac3dc82a1062e1eec516957f00a60bf2033c2370f1e181c04281d307d65c3c10b86090bf61c6407284f30c06110c0b18a2d261e0a8403385a3193103361f984b100f6075c066441d87e6002c03d81d70fd210741a1859518a11076b4d8269069a0efc80c43c38c6e) (q (ReplayFast.packedGroup 6 0x12043b291db23de10940c2821d107622a42628cdb232e339c29c870909a913162eb800b198e14fc6868a4289031894163826b1a7238a47bf87b32081117600580a3198d0f2eb2d8c50845f0d64a49822e86e31c246c54173842203e44d2881b103a05cc42e85e12d5508be592835906de08bc045436f81465522186c00b018e033c55b94c5197507561a88e168317062c6548b250016524c646418b80f6062c0058cc7181a2d34109824d038e291c522830d011618640cb876f244a0f8c1de92b503aa2304123943f2c263384aed8cdb10e620fc18a8353229a1ac41b882250cce0b3c36786d71ff50c3603d818b169a002c6638c0d148e29142eb81d5849a071c8e0418b831607540459493045f065c30c9225042623041e5883f1682089411780c714bd07560c594930316174cb528afa8317002c598800b17e2062c186819280f701ec0ea836f08ba120425a8c54890312d40c6800b16ee06f410885d10a12167c3c281dd011602f4414882b105e200c312913910ba48644898221245a1e6c30d87c90d9e1c9c39f874118e631ac2408c7888bb12d4640436f87a201ec0ea95c706dd10be0de82110d8613942f188ac86df075403d800b198e32340c681bd0422002c2e881e10b3e077466280bd1056188442e82210c3632ec38c898f19b2330465985250a4630da0eac1d500f60dbc64092b90b1e4f74aff436f87a207540058c8b00f6084422e807b03aa002c6638785165e282c645836f2c3a47ac7a389070a1e186c65c930719623c0c61a436f80f6002c663878504222ad48f588e326e6241c41a80f5197e473ca0f8cb1217e32e20eac07b096a0f4425a81d50016131427d859106de33dc21745918e422a821b7c36f0422002c3908aaf2b7a1e841ef861b123e21dc1e3850fab7a2484462891f10ba084495c922b26750dbe2b181cb0bb618c400594c50e321d3c49a87852b7a248446291cf06de2ab227dc6210422002c27d84fd19121e148f5861926e620d41118c87283e02f45e98c8489f7143c3c284fb0b0a164227dc1cb26e613ecace8211001623a42a495c50f5e1e2c32b89f90d02238c25e963c8b2308440058657195516162e6960a8a1f1c642ed86210452143c2c8898f292a037c2b187b10f721614a1591ee8b231e1400591eb120e20d48e78cd91959143e3c2937289f708440058657196913de2b18e3a898b075400592b90b1e1286aff86d1160107560058b31001632341088721156e4bbc66285630396176c50b8a130c42075483f880b283e330441c959d094232cc474915b24e61e2caf7937b0d01128683f85db046107560058211191a4bbc66285630396176c50b8a130c620754659836f91d20dbc25041d580161c8438c8c8d04222adc9778cc50bb6173429f86cf098a1d943dc949503aa3302262c00b0ac6072c2ed8a1714261884318822923de0bb4b478185084a13146608ea1131e02aca1544c58422115423c8897113205cc42e85e12311128625081a10cb510de25d85911c5600a2217c721127907560ea8c3686af1c9c42341098c3e0bc4177898e80f704241ab807b07a2315203dc10906ae13dc03d810906ae0f4464083e303a627444ea81d7014645ac8b4860b0a12022c21784370812080cabc88910a1e50b221bc3e3287e074c12393c7139510be3c280a3048e1ee421f8c6b239e23142f5811f18f10dbe957927286af0f4425a410980f6002c5bb810919162f64ba0800b191a0d5c644818f0c322a841098221107246bc0db8c1e86af002c550878504261e840e98357190a507c41a9139261a1f241eb871d06de321c08f872d048e1934a2d436f8426002c2628c8486af074c2e985630c62002c4ee89e103ae177c643872b19064abc36a410980162ddc03d810917de0dbc1ab43938c32158486888a31cae12ac9df436f8016331c1b7800b198e18b41c98cb90c361e842178cb10b2612ac256919f197d10be30d8213031a002c636807918690e4e312800b0e320394b9d8cbf072632c421b8d268727174400584fb0726180c2798519084a17ac36796568727075c1c94357801601ec0848cc706ae0dbe2848cc286af01ec084800b198e2fbc5bb86e70016331c0eb87a10c5a0d5c65c861b0b2612b4a9d8cbe86af002c66385d119621e842b581d704d22824506818d09861c648cb84370fd21d947b18f7906de449c347842f0dca0d5c39194028dcf002c5bb81d704d2084c0e98ab5031a173c03a81d918da20a4401861b2272244c65c87190f42283c5058785261a1e6c3e483d70e72224475580431b6d04260eb83bf02111b564748df50c421c6432d91970daa490c90646d5886e153c99345df8ba6158c0e986210c621c642a284b70af62a14275945508823a8411b823928b915662ac8a8f00f22ab22acc07500e630b2262c61b039f147c4364109801604245f881cf0a122fb20e7c7a10c5a18840eb800b039e03b411390d917ce097c2a9854d17d257745f541cf8016075c4cf89a10c4218c43dc87b12a860e2c8ae80510032007c0e7817b105a156443c84ab0b222fa430d859282130424262850903251316310863103ae158c262919d04a6500499282270f721ec4263d54322ba1eb402886651ac113162e981090c5a075c0c681d30c42002c2ef8ed905e61b54b538e630dce2abc3d0861b0b26131c25684c520d6) (ReplayFast.packedGroup 6 0x2cc452987a1041610ac59485392b2d10ae6e78b27066a2f5c59583d70a8a047cab1420b94a62bbc0e4cdf31b25069631885db0856083410581a5071e16b40e4948b1262441c430951c91ef2ca4b7c8b2691e30614789435983ae031c70c83591d4922aea1f88aa904b47ac41a8825044110be1ef8f8d085e239e6658192919f5be4659428b8bb60a2a463c1d30da522463c781cb00fe0fb4373c3872a1d17a6005833d068e299221ac00b0dcd0c061808a2883ef0854b4a412d81ea07da07bc0f70f761ef43f085e9118e206c21a88cf00162e3c4cd8997030a093c0e383d7025a50fc44880cd0c1251d40288bb716e613cc2e1876f28162eb2467c00b171e266c4cb824f086a2dcc78e876f184e2eda463c7bd01ee2274933800b11831e141ed95992aaa0d0c49088c5239e2da244ec00b07b65664373c3430dcd220e2da8b6090db0cf4b6746cd918a1b3c29f967d163e1e52365c52d1f9d17a63f087bd01ee002c28d8b610f0a55541ed8921124e231444391cf07ea2d5c1a3926714c1146e0058595253e2dca263c00b167a299a145c25929b907de296940e81ef07dc44e88330f721eec3d887bd0fc203dc562800b05164674a0084c707a612d419e87090b6a0ff45d28bb31106486428d44c7a802467431888c70ac6131a145cac5107a0a2c1e984b501de597a145c84f189a0e2a07bc1f7113a20cc3dc87bb0f621ef43f0864d0c96094c41e8ac50a7203dc1e984b501de17a207bc83d158a0d1c1fe8881235e231443e91392466002c318884f22ba0e2c0c282f302f605d4436931b03b2494c43c828b0d921b2c36695a509821b8caaa899513322e3c5d987692ca203dc035489d8fc222b444cc7e100162b9c56983dd1bda5552423c5390bd31c244a141f780160fcc3dc87e1108e07dc1e984b50b2e373c036972f0e49165e0058253113a21ca0fbc00b07e622646e796c300da06c42f488c10aa60fcc0fb8596918f0fcc03685e90362002c2ca8b8f176e5c043b78eae91832d4c5ae876f211517a60058ae715b22b4c56e8ae30f0a46748fd85e915c122661298899115b002c44ec595102e2d8244cc00b2ca9211e42383d3096a1f84439883d06760ff444088c5235e20f4324800b10eb16545b94873801616d457348478fc220cc3dc8847109e45740c2886d8ba2002c41e83472452166c1419710909f20f441fc347107d211e42383471079211e8cb883f87fa22042ca91af118a002c5c784a7176d20f6005859514e920ce00587e12ca920be00588170e49165e087816a894f1dbc417428b88a6165c14584a6905f0644929481b849e206a412c18500fd20760c2924a9037176c21a8387271114560c98b968a27145428985a30bee1942403c535155d200640089908ebf1cd404282770ebd200e939876321511cc666487309003002c50547fb802e1fea346c0430d191f7638a87dc8fef4474218437794da002c557409383ea0ddc04945f98bf244a23f6c5f926ad1f6e1368b1a8f6f17ec9d047a9838e09223cfc53f19991e4e00a8f3901d51d7e18d844e8eab4a645f540d9808a547a06aca930b465252001c0d500060362346d1b1012517c62f89419112917c601b868c81af02842f880d68d4b07ec1344031806253cc35244cb8a821d52099c0390266132c9f480d88eab14d429d8ab88ea70d0c5b545278a4e0d1c1a28c348a4f149c55a421f843e2e6a398d4bd19a614c466f472d8a622b0a38bc71715b51ca6b678bb28e4b2b4c5b0872307b61e8453847238d9e2d5a38bd5c717351c065d6842717491bb61ec83df17351b9e1a38a628dcb29a407c8b9488cf119c43e46d587be0f6465d46c3a0fe0f7c1ed8be88be3445ca70439187220e3c88a45ed943213622f0c00b17d2033c4c64393831e186442e92490725177e4f48d6505923aca2c9c00b1652186c0058b29019e1c243c287a127962cac8ce8aef2b7a1486290891e8b2354145f445238c3e18b4301898f09562cac4638925269506b61098619031e088430c87a1042618b40058835107220fc89c88bd035a13442a28ab08a1f0cfc5f04509a89213bc275860129150dbe3d08a1f123e343a1accf452dd106b62b08e57175217c203dc2c706a101c603d82c700e202341ea407180e2075c03d818d06b209ac0518ef106b2028c03d826b00e2089c7a983ff031a075c16386eb035a3ac4a1f8a2b1e0e09f416a859f17890ab61568f88835b3ac43758ed1035a3c1c02482d51c510a5616a8cee83c74d94146804f041901c60f1835900e20ef403d826b04ae4612038c1e306b20dbc038807b069e4a841f08af904d60a520f1c1e300f60d641de84fb814613961358f52898b09f419b8ef284c31e446fc41e386de0d64038807b03c608a413083df07c209ac7ad41e386de2be41b78a5d00e201ec2629561023e2d14583833709a21c9c29686d103c51316051835889031d940c291ee86df01ec1ac808d0fce524c1b7808b0362065c0518eb083ab0cfc0ea445d8c4252543dd898e82e714b40b943cb82fa51d21acc35900f508be00580c7019e2aba0c5cab113ce2ab2090cbeb13ce2f9a038c07b031608bc5a68ca90016331c038808b0ede48948688909079501c603d8ca908ba1204568800b198e0b1c2eb812104d617b466d86cf18a21b7c03844818016331c1088123018e0cfc977808b0bae)))) (q (q (ReplayFast.packedGroup 6 0x1ee43dd87b10f7a0f4c5fb80f68317031c52040f7a4d2064c30c8b770c62240c0c580ef03aa19340f480f7155e2adc290930c83d3211c0e4cbe9039232ea0eacb7703aa2adc1b8907e83ab2ddc11792690326075407b8aaf14fa4c34384836f123e2ac445285ab090a14220eac0ef16ee08bc0ea418ba4d2064c30c85c316ee01a40c5864d03f607a40f78567156e2fc4186833f1b2620ec4108137027e03d407c853f198232cc25b90ba8acf2ddc93481930ac218642ed862d0b0a03dc53e930d0f42084c8f5893f123e20d41a988a304460e5c25580bd2216159a2c2c5850f42364c41a913923d64d2c4cf810d17d51616063833f1b2620d441d91eb1042300c287418b8bb62a146e7818b156e2fc46598cc10d9e389c6c9859b24f620e20c5c18b039204822c0d29f00162dba2bacb9316ee211c534457393f2002c4c2455997da002c5ae452394fa002c530450f97ce002c5ab4509955a002c53544778e3a11da1b7c21506dd128eae38be88943294c5988b2716562964287435784b20d5a21cc06d177d107620e8222886f01b45774433919e41fa1c9d30d07ae23741c98c2e885f031c59883eb0602247c42e8d93083b087430c88e686031e843c284d10f925b8c59541ab87a618c42e996f120820e3c0d585f5060204e21c9c43709e108e63d08334834b02844ff41758f4215d207bcab701830f7c53e40a787be2bba040c3df0865007e3f082390c8a192c32680f70fce069405380810f721eec3d8801e80d71e142e885150726107200fcb9b0f0a2b6c2e88b8512f625e44bf897d0c621c5c3d08b5504a6074c5348283172210742b191db28c245744749197255e014400c801f02ea085c5c984f7105a21e429c868109561b8c37c84bd172a087cab691271cde37bc22d876d0ed20304035441d8a2a06c4136876f1dce3b8439d91268473069407b87e7014e02043dc8238846b2e6c3c28adb0a2a08d41c9c5e3179908e638b8b552e822e6c5c2871716aa1e8453482350ba6476c8ae8051261e4d7a11acb9b0f0a2b6c28a826d047208d42ec8b90814f03dc3f38081034a1ee43de87e11736029c12c88890f0a4ae447191eb0b1e1b9448391cf0f36590c5c840a787262e5c8ae8b9b06b2029c5aa439397361e142ed8b850ede08e42f1881d26e10d5e2ed865124ce15341ab4359970a176c5cd87a104722e5c4bd897f194d0d5e5c889e71729029e2ed87212b7a29a44908923014e22cc5c88dcf0b562e4c5ca86e506ad08e65cd87850b861dbc893821f0b562a145c88c1b17250696040863902b71f84038408181ee0f3c0ad87bb0f7a1f845cd87850102069438b8b55233a50045ca8dad1721069640d872116a902065cd878507a629a40408b972de249a40c2838715b608d411c96f9172102061e98b7714d20cfc5cd87a10b86069456d871716aa074c5b383510da201cc0408c5b1ba62e541eb87070dbd0a2e2b48f45255e10e211cca6916ee2e4c07780cb131908d629f86cf00ea082e3ff91ce834b29a45cd87a110362d5437695ff17ae1b245c895a504662e520adc1a502b60e241c3915d03260f3c07b828b0fc25d0410986190b86082c11a89b3031e2efc11086d11e9508d62508aee84172cc44d98bf0834b03dc1e783d316ee1f843de87b10f76056c1c4838722ba064c30c8213034a206c105864d06b2063c1108c6d107222f49638e570d921094251855884170f4c5bb83850c6258941a88d230272232c0778a912906373ca2b89d8834b2ddc30c83bb0472097c6e780ef034a26cc0c78a7d28622fa20d2c20b1661056e0d283cf01ee18c411a864d0c96191412c82530f761ec43f083d316ee056c0c996f1071e0e4cb7c8c911262441c725887887270e4c20e842b97ce16045df441d885e32cc2c08c3687272cc4593858515dd056e12982590426158430c823902b626cc0c78bf1044218b43d08835227221ec26884ab247a2faa0adc6190b861584129825904262cc457787a10b2657fc29186c902b6438a11cc5c3047226cc598960b164d041e083841c846b06941e780f70c6208d42b185d30c3a5a44b6183910f721eec3d883d30f5a32445bb8665152224c211ac1a5079e01b407b81930f761ef43f090eb046a5d0411cc5c304262bbc5f88be7031e18b43c287a117ae3c4c8e786c30726242211ac06d298a206c1068be911e22f9a0d6c62b114106960d2861d0ba6158c1e780f70c6206b432687b90f761ec41e99269075e5bc48208b7704be0e3c0d5893104ee441c54888790c06199411b8239046a1eb448a82a1106d06b60d2861d0ba60f3c07b86311aae1eec3d883d31bea5bc48208b77071e068c0d5893104ee441c43c80b704360fac45541a5832618641e780f704260694326864b0c8a1eec3f083d316ee06b41ac818f044220e496386c906a2438a1acc2130c3215845988a530c5a1e143d08d93106a20e489c887b118a134498c84ab239e2cac38e93ab164d06b65bb82130c321584318881b035a2fc453e862d0f0a1e846c98835107244e443d88c509a24c6425591cf17d61c749d58be6835b2ddc10986190b8601fc0c281ad044203bc11788351cbe47ac384907e835b18640c285090442109441c88bd0ae506960c983cf01ee1eec3d887bd0fc20f4c5bb81a50856063c1ac8ab7035a2abc077822f131910ae5bb86190b86) (q (ReplayFast.packedGroup 6 0x12d401e804710e5017e01e800b010e011c4568ad2807b021c02387e7003e01a407b8adb16aa17443de87e1173600f48ce9401172a04845c8403d81ee1f9c3f08b9b0f761ee40438b55008e2b6c00f806914d200f402f85d323b645740c28c8f0926076441487a12272134498c81191729017e56d8b850fc22e6c035864d046900f63f380f70f621eec3dc808716aa011c00f863107a600f42e991db2de20df4069838700be5be4249857480bf4d5402f932e807b03dc3f387e117361e841e98b7714d21e143de87bb008e007c5cb8137007a2e4c077857501961c2430b854927962e5201ec5d9010e1f9c07b8b55003e01a43de87e114d20f4c5bb81d30eea0cfc5cd87a10f0a1ec43dd897f12f618c42a7803d05164cd410f8b950f9214b44918821027e02f43db87e4826f2e5c5bb8a690ff62e449178335172a263c5c9930301961c247c140f78c72056c07b97410fc21f9c0438bf1008e03dc09b87bb07a62ddc0d181932de20e1c3de85d3003e10acb4896f902aa17820d1c2130ac218640c7814d106a22e4a3982251cae2fa405e84250aa613ba0a6c7a10c5a44e443d84d1263212ac23b8bea826f1f9c00f806915de1ef43f0919d28022cc45958b270b9a04863678525123103de09b96f103460e1c0c2863107a6174c3d880d30f7a007c8998047075e0df43f38b770fc21eec3dc812101ee06ac326877503a6053449a939907d6245402f83ac829b174c00f91330fce01a419f80c7108e290c10e853f106a20e42199139235e06dc1c9413781ee064c0c78619003e01a48ca4121810e011c3f3801f00d229f412f87e107a62fc45bb82130f420cfc063841d106a20ec89c882109a24c6409f813717d61c7428c80f50a2503de04380470fce007c0348aef0f721f841e98b770242064cb78818514a6031c19f80f71486186c29f94b482432ddc529833f00d2186407bca530316146421740cd8d9e2e42043c7e1010e08a44568047010e08a444c409b801629bc1a38120810f1f8402387e7010e2b6c00f806917361e14b798840810f1f8410887e70452011c00f80690c6218e403887bb0f621ef41e9890316ee026c036816102c6055406685d1037a021c0c996f1030a0e3c0ed8933105220ac88390fd10ba180ca1196c10da9033600f87e700da0554325816302c218e403883d316ee1ef43dd80690c622cc42c991eb25721dd426184f109de225c0dc85990c02441c25c842508fa24cc47b829081371f9c31c807107a62ddc3dc82110452011c00f806904be03340de80870326174c8ed86830926026a066c63900e208445298b31018e47ac41a841c810f1714937818f1a41011e00f8047010e1ee43de87e1019a03dc00585db02ca19440ea8b8f1336265c5b0814d14ea07a4047849316e6476c5db876f1e3a0f5c45541e9868e002c4cb84b31336176c5d295a70d9a2edc4408cd11df60fd20eac00b113a024446040f78fc2146c04340cd8fc21eec04380470fce007c034874f01ee531400585db02ca2a146e780cd0a1229d44f38a6e82cb002c12781098b2a2d82066c347001604240b280cd2b362eca0b2c24f0155033629683470016373c0ac959b132e2e942e686cf24d643b44878795019a2c7a084cb8916a62e3c370824f1b9e2e1a01ec545007903dea6287e1010e20f404380470fc2531407b800b0fce1bb41ea87b90bb6007c1a383f910fa1b2c0908a8508ba04240fd81ef05ea3b2480b836b1f2d0486005872881ef002c2638b8e810f011c3f38639010e1ef43f0807106ae2e6a043c0470fce007c31c87b90fc201c40438a69172614e43f08b8501ee19340fd81ef22ba2e5c3b7906081ef2e6c3d08b93170a03dc2d58b910b9a1b3cad395ff172e2d541ac915c81ef29a45c985391736087c5ca8aa711ea03a66e48b66810f1f843f380470c7201c453487bd0fc22e6c2ed87a1010e222418640878fc22e6c3c2897f12f6176cade8921124624940ea81cb118a22cc424864d139e473c5ca810d1721011e2ed87e7003e03dc00580470122531412c87210dbe020c3dd87bd0fc20f4c3288f391bd212d428c81650a9a40b40ac87090ae60532023c0f70016176c3f3801f0f761f841e99269096a011c12781c713ca021c07485b514e903a61a895e90b6a12ca043c74f0b6a002c4cb8086808f17a43f087bd0f76002c00f80e901de07a4023864d108e12cc4368b58808f07a43288047024107a60058a752d9e2982090c00b1106002c090886d0b5612cc5db870101961c2473440e98bd21f843de87b10f76002c00f81e90c9a00f4055812110da29d2055c00b16c21fbc5ad403da66a18c425b845d09d636fc07480ab0b5200f20f4c00b150a373c328851902b204845358a7517c229ba0accb6116b62f845ab4121801621b4ac98bb281ef176c3f3801f01ee0964390812112f625fc5aa87bd1695048600f809104b2176c3f387bb0f7a1f841e984450ca23ce40b281590a9a04840a6827304ee24ca090c12117e103de3f3801f01ee29a43dc87bb0f7a1f841e98b7703d22e4c077870906a2579a0f4cb9b0f4229a42ed81e9049e0c3654281d526962e520f4cb9b0f421e1453485db16aa56f43768215123e21dc1e3835303aa19340fd81ef11c60e5c372910b216d075649192191166248444d8a851b9e087c5ca90f5172103de3f087e7003e) (ReplayFast.packedGroup 6 0x2e6c5bb80871976032c09180ef003e056202fc087024603bc01d8b7707aa007c06980cb01aa007c043812301de2ddc065851500be066c0ac8b90833701d42138d99260639aa02fc617003e021c09180ef16ee032c310965d02b2017c5ca4159831e383c6308e6281a7021c09180ef00762ddc1ea801f172608bc0a2803b010e2e4c109818f24de20e48d781b7185d00ee0059655003e021c01d83d5024620fc113825f02b2034c08c4159907e174c1d790d90ac618842e8800b0c6223a4b2e834723be220446291af03a64abc2ca899724e6053c3b281bb24a61e040c290e70906548a0a7c5630c4218c41c5915d0f8a00443878d60829b16545db403b810e2b141e984b501960cec09180ef0016007c1fe8e6310fe22041c4838706ea0e144528e7d1c1e395471a869510de00ec0cd86172cb2053408c80750a661aaa0a6c621001659742da8bb2828b145406ac9b51cc5021e98e80d50c7201c406a801f2172187c04395571d02176ca4a800b028a142455889e7156d051606a8639003e42e430f80872aae3a040a285db292a0534108800b0c9e14641e98b77018e107441a883b1042269407c91eb198105360058a7d0a1e2fac5f880710dc20cfcb7040d58c3e007c04385db292a05147409557217203545348b5517222e5437294d717361e943c7821504cd035698e861f003e021c2ed864f0a3252540a28e812aae42e406a86ed01360fdc41e86cb10f90356291834702b1021e06a801f010e5084129825d0aa643640a6814f0016064c5778cf71635053e0a680d5003e021ca10825304ba154c86c8ad315b62b8cb468ad8829b4c7400f80870aa6436412d814d0326158406a942104ba094c0058aef0c320f4c25a85a31662029c3d08785042218bc00590d90c3e42e498688e323d6247c07a883510ee228c8728223079212ac59580bd059e13b427c91131f750536043801f2172187ca10825d04b6169406a83d3096a2b6c56e814d251a56343c6833d0d9e495a0a6d65515b5035600f8087284209742a990d9029a03540c983d50e3203942fc84630eca06fa06ac14d003e021c12d85a52842094c12e855321b242e41ea871901ca13bc2fc911308c61a9c0d6814f0a2a158406a414f8b2a053a0d6c0e50e324a341a6875f05f9053e5db8b610ee22e3a0a6c01f010e154c86c814f03264c7400f942104ba094c4d98561031e18640058bf1042608840a68834829f021c00f83d3096a154c86c814f0a2a158498e80d5a842094c12e8b55037a18bc85c8b9104b616f43768b9b2a221e143d088451096167449384550fa203545ca414f902e096c2d1942104a609742a9861f2172143c2ca8b610e461e3419e9083206614940a790e516b5035638e80d483570fb422740d380ea173c06941a39f760b3c7fc415b854642aa07bc3db1e51021e07b80870c3e007c2a280a30ca904de051822681ef021c8f380f7010e18e4090c3cf00e103de04380f714922b8409091e715cd048600f90b904722b7207bc0870c3e007c85c8321014619541138519011603dc8f38191024229bc5d980750d9e1e141054121824200f453a412183221dbc2e880750d9e077c3ff859b0f3103de190801f0146089c0458b9f007a479c5d2403d8e4e00f2043c61f003e021c2a294950caa41d42d188b4810f007c85c8639010e002c09b89a704be146462c85a501ee294c5938b2b15de068c22a82110f4a56e207bc0870016007c09b825f044e145430f90b901ee1e34b5a83d710d650945f340f7801618e407b812102b62ac207bc00b01ee2ab209bc087003e42e431c813726ea068e005807109425b8209bc0870016007c85c81370a122ac49ba815b8d9e173c0058ab70f0a4f0c2f54137a6ea021c005801f217218e407b80750a7e048428a807107a65bc45bb8185067e3172090c53f00ea002c30c807107a62ddc19f818a81ef002c31c8cb3195a01c41e98b7704261344063891f10ba1072043c01f2172021c5ca8b9115b629a407b872b26ea2e6a043c61f003e42e4090825f010e29245708ad32da63c5c0ad8f72810f007c090825f044e187c85c80870a461424537893d037a1b3c0d68f730f0a1e3453a4087803e269c28c825f003e31642d280872d6a0f5c7268b57173e119c8ef4087868e021c48d81588243007c09090d90a32174c042861f217204dc495850914de1b3c22a879d0bd6327c53a4137803e048485c90d9026e14642e9861f218904de28681188243007c85c812114922b7457083470dc24c745734121826e007c85c81210a1229bc28689e714e90486042801f2172068c9ba81208347007c85c89811742477c44088c5235e129c5c381190f4a1bc209bc61f003e42e409b8a4915ba2b8452c96d3068e420c5f0815b8f1a2b9a09bc61f003e42e409b850914de1b3c29290830f1a20f209bd1830b4a42e409b917f0243048429f872b010d04de8bf811882430d845d9411980165c4207bcb9115b629a45ca85e716a9034e29f91df05061b3c1f48880810f002c5d28ae714ea2ecc3239745113d01ae5f58bed0c2e017e25687270d89011ea72832c807b17443c28bcd0ede33fa00fc7e100be5d0403587b9007a007c0348047107a213c8ef915d110206145864047807a011c419406b80be5d041e984b5007a002c03585b514ea477c44088c5235e19245b9406b87a6))) (q (ReplayFast.packedGroup 6 0x65608782130c2a2cc43d283f10b92238446988d511ae2364919885d113648641e68223165202f43139135032a2cac1418b270d9e115423c842518a61c749fa85b90c121eec279428392aa256407141a38c2a0f3c1e98b77003e068c133883111a6235489c885d1b261344a9d8ab084cf443c52941a38426007c1e787c70fd218541e98b7704ce11b42e3863f11a6235489c885d079a088c1108185050605943bd862504de46642d180bd021e0f3c1e98b77003e2064b9786090c16442c3e28f3503d2059c28882c303450a0e59484d107d62cac2a3830084cf084c30a83cf07a62ddc133883111a6235489c885d079a08840b281850ef6189437991991956168c26881111959099e30a895912aa2c9c7e588e107ae2354071885d079a2ca212ecd6f206611bc35c8fa122961b6481c866505a20b6c7f1829f1c9d066ea36819a83930f740e4425b9326002c5074259ac3a0f6c5f7424596c2002c5f84239826e2d5211ac13717d108ce1638f8709b204e2113d4871ace38cc6af422583960e3c1bd93a284172f241c7837b1c8107de0e5860f0dce08320f4ce2d1c7217fa0efce4305b63e520e7c3e1039609340e741db867e01d429f818a83b330c465f41d597de002c5af41cf946a091c20c830911ba296c1da41c990fa247487e91390bca178c3e5419b9652066c59341bf84c63d6a0dbc7352b6906b676590210ade40da0d5cd290b75065629d8529032a2c9a0cdc6930c7a294c2948195a3962caa081c9150052040c134865c82cb05940c341718356021c0424165842624a20acd0c7070e19020a7c245048e169c60a4137845205c2090c24d1ab103b60198f7881ab188c3be40d38a7e01d4462889b235e4d6425f40cd9cfe3a4c1b28e8e81971dbc5cb40ab8f7e40e2043c7352c6d007e98e801e80ff2c3c1fe405fa69e121201ecd9f1b3100ee2b5800b031e1f6a00fc03d001600ec043801f0c7201c41e7862107a612d403f8ab720fe017caab9559198a084c598809b196501fe31c803d00e20f4c25a83cf0076021c00f807f0156033c066819321b2089c0ae80ca819b1884aac95570b26033c0c787ab0c36002c10995c7039e143c8ce8cac81571884aab800b16525d04069407f8f0a0f4c25a83cf0016021c00f8aaf01de08bc30d82130f4202ac28480cb127a109c04d8e6b14a6112c981807e8197007c06a409b884e026a055c6212cba370c558409b831e0a6c72b405f8c7200f4038800b010e007c86c82270c3a0e444da816302ce2f2461b403d80be00ec043801f01460c84113808b0ede18846fe94930136233401e8bad25be2e9201ec76f0f0a00f4ab292df15b900f656f803d174d026e5368a752c0e292202fc0ab0076021c00f809b00be1884aab9559019643642a680cd173620bc57340cd810e1e142ca8b9316aa2e4456d8b95037a106a065c0cb20fe2e3c5db91bb15cd032e3c280cb17262e145cb956515b5032e3c280cb019a0f7460c95a10bde06f4b308ad90ede2b8a066cb5316ae306c5ae40cb96b2232456f40ab879e02ac01d801f019618841e99557096a298453a886d14d1032e055801f01960f4c25a80cd0e2e2d52066c62101da165c94b8724819702ac01d8a6114d2205c52440ab879e026e01d974100bf20f4534403b8076007c09b805e80d73ac46678f7e80bf00eca49803b0246021c00f805f079e0f4431080a3225634c40d880ef096a022c6fe85bd0a320234065876f00d64e4c04d8adc80d702343b781911c120dcc706840904f61efc701405f807618e4090808709fe00ec091801f079e188419080a3036237f456f8b9d032201d4563403b8076176c00f80870c72017c0358cbb1736284450a928f22ae2fc428c880b04223304a0f8549107220ec659889b117a22a40558cc524d201c2055c6cf0b9a032430d842716924994b35848509a606540c4845708b21dac3b38705131101ae02f803b00d649a42ed801f18b218843c281230c7201c44448df111c6163c37295ff2cba0332035c03b00be01ac2ed801f18b218843c28123010e18e40388b93172e2e14444876f11c647ac37288b92cba59ac5c8406b8076007c02f8123010e0f4c5bb80ef0bb6455c9478123029e155411781c900d605642c880aa80d7152403581598422195a0a7cb9301960eec731407f8bb601fa0a2d15f2aed017e00f803b0016017c86c8227049e05145b0814f174a1bb410a974a829f002c2a48bb3068e564a0a2c03b003e017c1138b3d02c9017e01d805f0b2a007c005928f16c22edc04384b3028a5a345c74145803e2edc04387010bb6048c1e980ef1706032c055ce6b08964c0c03f409b8e1222fa02fc00b0076007c02f8621251e59745b08bb30dda07da02fc03b003e1884b2e801f251e048c1a380ab07ba08cc04d403b8076017c56d8b310c7201c456d8213010e2ca4064861b0f42048c00f941f106a20ec90c862107a62ddc0778d0317862cacb2e8b270a661c24367844c80bf00ec0918087003e18e402f825f044e145406991bb028a0f4c0388b84828b048c5bb80ef019638a2069c4a320fd017e2e8803b010e007c31c805f07a601c45c28b9b17261e143d0956503a6145406982831721034e2e9856312f625fc5cd86210c62597447492af043e49cc8938765029d017e043812301de00ec5bb83d5003e017c65d80cb028a) (q (ReplayFast.packedGroup 6 0x2ddc1b18cc70f4203a465c83cd106a20ec87e91391042219c454936d17de026c658806f156a043c214931880df1c24067861b067e14e426b813b292e0b7426a84ad095e015c080806f00e61a5c189828681370f3c1e9800b16ee015400f83cd107622a438480cf165e084c04d8531198613543bd842504de476c2d280be81d30f3c02a801f0016331c3d08b2f042603a413181292df227246618cbf24de1c9c41a9139263104a600f83cf01d2098c02a880104b61fa43ba881903a60fac305877902521dec23a8b1c8253007c1e78055001632c45978213198649bc41c9079186903a600583cf00aa007c6638b2f042603a4b7c8cc324de3e3441a8bef023344e44e484d1197d03a6313800b079e015400f8cc7165e031c55a972f17de09649b6884b124e1e843e6898b0e3a0762063c00b079e007c02a8cb10b9e0f4c5bb80c7067e01d40ed92d90c3204fc5218cc3103e06143bd889b0b12109496240d58d56235a02ac0e902320354934805507a65c1c02a800b110a462c8528eed1742172451240e981aa0f5c08c805508a21e943c787d90f76072c1dd83b507a6472418b921306f649a402a800b1e3602541fe972516fd035608c926900aa0f4c06a812901d2002c19e972716fd04a608c926900aa002c1fc8885231642940fb8bb681ab0464934805500160f6c06a8bb72eba184495e8a748233007c1e78055032a082c43e90fd044a22148c5811907da04a2112c00b0452085404e82631cce4a5c524420b832a0fdc02a419580aa0f5c1ec845107fa22148c5812982321e9402a800b003e591c39a819502062d6c29494d482071e94b238735010a1e3c3ec87b90eea0f3c00f812903a6073405f970f1f720a8408181a3888e09ba0cad0a5281a154208cc05507a606540d1811907b65c620fbc05507b654f208cd0a500aa002c5738bb70b963bb4a3681192df212ca0d1c3fd0b2a03a20cac8d311be44e444383fd2aaa03a6005833d1705035600583db07b22d8205fc1d307d61b9a02ac05501aa0f3c05f8a6907a62ddc00f8541067e03a45aa82650b1a2e6c3d281cb07760fb411281f71e362d9c99e95f31e6503a602a80d524d22e5c30885bf079e02fc53485410c7a236490c81950f4a0f3c9a8871d01d1065602a80d5079e02fc534854107a62ddc19f801f07760fac5b383510fd21b44815820b2be640ca06ac055079e2b6c05f8a690a8203545cd87a5032a2d5410a81bd29aa234c87e822d2d0a1b920cac3cf00aa03545cd83d316ee02fc534833f003e09a40c3c7a507a60f3c0e6935106aa0d4418b894c81ab0f3c02a8adb0b96007c05f8a690b1a2d5475488d3227254ec2688b94817f015405f9269172e18442df83cf07a62ddc06a87a50c7e236490c81cb07761e3cb2383ed16ce1c7439a86e7134624e416140d5879e015405f9269172e18445cd890b2eba2d5205fc055079e03545c98adb0c26172c1e780550a6a18f446c921907a62ddc05f8b6681ab01541e7801f04720f3c02a862715b6061c1e7805501aa18d44bd897f003e074c1f781cd0f1e44d440c80e3144d03561e7805517360f3c02a862715b603543088b97030f5be40a7c953172103563c2947d16cd01561098615029e0f3c1e98b7701aa08bc111885d11aa03bc02a801f04ca38a485288310f721ef4634921104cd03561098055079e053c30a83d316ee443c2918a99156e035461c90a511aa217411180bd046903561e7814f00aa148c54c8ab70f4a24dc49a82130c2a0f4c5bb826710624ff446a819310ba08843ba818501aa5a820a7c3cf07a62ddc02a8213029e49a40c3825d153218540ca87a50326429446988d511ae43f442e889b079a088c11080bd030a072c1dd878f12723dc465581a307ae484c8e487d9076a0dec3dd957d04e1065665d8195198909765f48559032b14d48b14187829e49a42618187214a0654109861511aa217411180bd079e0f4c5bb82358f4a1dd40e583bb0f1e318cb2383ed1e360ec41da87131471068e36785bf0c2a08d20cac2130c2a053c93484c3030e429446a885d0442061411180bd11ae226c469913921fa16fc02a83cf003e1fa40ca8a9903960eec49c8cb30a761b3c0d183d7046b4f3ca59859b08f215bc42b41a3879e0eec0e5893919661dd45098a170c4e098438696bb198249ac22a806908f23904212837f0fda1f120cac61517e21e847e5934b2632464c3aa414f80aa0f3c1e98b77003e098c0a78235079a217446a8831086d053e31384c300aa007c1e78263086e20c446a885d02ca5be409b895317cd01560a7821300aa49a430a83cf07a62ddc63490a511aa21746c983cd044624d449b8aaf017a06543d286f1079e0f4c5bb87bb07a60f3c1a883bb039a12c451c935c832b0f3c0e3863707a62ddc00f83bb07d60d44b078a8f0fd21b4479e820b03fa09720a7d75d00ab068c30a83cf07a62ddc00f8213029e09a4133883111aa21746c983cd0446088449a8937156e2abc0b280bd030a327c77c88af0c4e1dec37987bb0aba014c221933500a9053e10981a30c2a0f3c1e98b77032a20c446a885d079a088c1108165017a18540d1883111aa21740c2814f0c4a254a0a7c6250ef646642d385a50de6158c0878637079e0f4c5bb801f196627cc65587a507e245fc06a814f112646e43dd94830f0e1edc3c481671409) (ReplayFast.packedGroup 6 0x294c349854111aa21743f4895723123daca9d81d9165900ee025805f001618e4085826903a604b41f7824725461e949a88b1b1062235c4ee89e1154200ec0698c8308f610fa01dc00b1542150458d863904d206c46448165007650e4753412d80be002c0258c8d00be002c0258b1b1062234c085863904d22a84a9d9561025a321a02fd1e700bd01ce0398da280bf05740af805e817f42b48a6405f83b6057441888d7235e012c30a821303ee217c30a804b02ba20c446b91af11aa21746c9805f06961e84469913907c606140c7808b0c4a07140e6931901a6047c38e8c21215a4e1c05f41f7956630aa0edc10b009618545559671151907660c2945e839b134461241c59062235c8d786151565068e03983451ab5066e856946082bb479c0ae8625042618540cd8db103462d0447088d511ae21748c481850cb63c6459d41a3833605740d186250c2a1a4c46a88d710ba23148c4818523321d940dbc5c927d9068e1098db10c2a16f431f88d3227217542d187a109a24c6438e81a3166a440c59941a38f0a47320cdc10b0c2a297c3c2947d149905760ae818b92ae022a0aec04b0216294430a947111aa21746c983d11615042e0ae815f03364a8400582130216338c595410ba542002c0ae85c90c2a066c0c588d521a24894596862511b2486446b889b10ba234c919804b0f4a4d4438e83ef03a61e3cb8786370a52231c1248223017a068c59488a7240e042c59341a392b2305c59384550d9e34aa0aed2a10016012c0cd815d19c6321a0aec04b03361e949a8871d2542002c30a815d190a24eca3e8c1e82bb4a84025819b0f4a4d4438e878f07de074c0058b1b1062236490c88d71136234c91985cb13ba2784313816502ba305c369824882bb14a4b258c830e9a115428587030a0211e425580f5084a13ac123815d09e50596261883111aa21740b2419b83364a8402581b70016068a0dbd2a10c722064107819b1062235442e8615238a012c30a800b2ce2307a0d1c15f1919066e087800b25422cc40258b1b0c2a18e440c83eb0bf6083c30487a128e24bbc46988d7165a44e4180931909a2146438e8b2b2612145c8f68b272cda168c3ce4195801627ec4d88936831718ec0cd4187862e0c5497240c187b603020b9c0230f25035e16580d682b3048c3cf4149809601c209fc777034504ee0458558825349a4421411980964532086c04b07a9040e025912c8203012c56740e980964482071c5430219033e07c87f2818f237470840c58352329a05fc423057d02762b481c481370dfc6b4407f8cf620b2037c4cf111d017e559820280ab047c04293988097017c00f805500de49a45da85c3079e2e640258b5f042a0f640a48b7080df017c00f805515ca0f3c5cc804b16be027487e887d07a62e041ec95688097026c02f801f00aa012c5d583d317021c241e78b99067a1e949a88ce30e3a2ec428f807e8097007c02a805f079e2e6404d87a5017e29cc0258b5f042a0f64b4a96851761012e02f8055003e026c03780bf0f4a0f4c5c083cf1002096c3c7835526a20eec11a8b1506a21eeca46804b012901be1e7801f00aa017c5cc83d317020cf4572806f079e007c05f826900be015404d8b9907a62e0419e8186817f026c00f83cf00aa017c5cc80bf250e5c7c5af40bf879e007c02a805f17320f4c5c0833d15ca01bc04d83f1226a007c1e780551002096c07180e88137017c02a801f1772007c1e7805500be2e641e985b5170101be7a08b5e80bf0f3c0058055003e01bc9348cc30c320f4c5bb809b017e2ad46c9883b104222a402f8cb90a72135c4d284ab095a03d40db8cbe80bf0f3c1e9800b16ee015400f806f24d2330c30c80bf156a0cfc02f85dd01360d7465f852d031601a444840bf80de017c04885dd1122026a02fc05500160f3c00f806f24d2330c30c83d316ee32c402f8cb9018a02fa02fc0cf079a1c2402f40c580aa0f3c00f800b00de026c9438bef19621b3c3d283d316ee44d465f85250f1e0fb40e583bb00da08d41d88c350dbe3c6c0aa815d06f6347c0f3409b803e0f3c02a800b00de49a466186190ac2084c1e98b77198e18b43d0809b1972033c1e68709106a20ec5e1887b104222a490c8cbf0956121465885dd08be4c2455a833f0a72525c4d284d500d203d421284a50a2e1b243a8409b803e01541e7800b198e01bc9348cc30c320f4c5bb809b018a2ad46c9883521fa48cc0638bef04b2273c4ad9709197d031e1e783d300162ddc02a801f00de49a466186191b26046441a40c580de026c2ee801f00aa0f3c0058cc724d2330c30c821302b202444128bee8137007c02a83cf001601bc9348cc30c320f4c5bb8cb1013602fe55a833f25b2062c03b8c348137002c1e7801f00aa32c4663809b04b20f3c0058055003e01bc9348cc30b82331c3d08bd68137002c1e7801f00aa32c4037824b2e8501be00f8055079e002c1e98b77017e1e940378bef04c6591c0368735156a05cc65f406f817e007c1e7805500162cbc1e98b7706c608a404d80c51972186c06783cd0e1220ec4108867115201bc55a8f5d2c59031602a83cf003e0fc4400825b03a6073407182690189026e02a800b079e007c05f8b2f1962026c65c8627018e2ad489a80e987e218d41e7801f0f1e20640e981cd0206289a05fc01f079e01540058b2f07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x72c2eb833500e658643b9913328ce0ef49dc89f5005600540088013001e49a40eb86b101e604d410d887901021a0437c84bd0dfe32940b38731137103ce00f85632c3209941aa80f304162dcc2ca8b6681e70b1c2b58dbb028a3ef477280f32095051616385630ad605dc6d48ddb1b8a0d940a296b882ef0adc15882b91f123e841d083a506120c2c2af945a80e7069c8f787650c4a072c19a83bd0bae519ca2a972313ea00ac008926903ae15ac3dc87bf00e60b1c35881479a9e345c6c48d7901e705dc34883652e620662039c0730c6618d4318844501e62dec5c18b810c261e149d740818cda119426040739a9e544c683405f80be0ef41dc83d10c72479c0408147007618542db815f00e5051e02f83bd23ce02041e88b8315ae571c5a892a107a202048f38b8302431e14101820714c9020602f83b9077a479c04086390242083411782248243048402f40e380be0ee41de91e70102038c106822d15cd038e02f83b9077a479c040863901c607dc19b822481c7017c1dc83bd23ce0204090822e810309ac08e862507a2222c205808d1e0e09f40af803b0441019e1f0826b0831017e033805f23ce038c5b982290c720204128824d04ce0a0c84f88d7118a46bc324408180ce074c1f1824701ea019c02f91e701c62dcc4cd83d1170608a431c92a104ce068c0408ae681c71e142e4806707c6237402f92a1028e073c071818b0c86234c46b9139118a09c42688b6c81c74a842e481d307c6017c31c811f049217ec0f190a528da427c776808b052224b453585d501c5078e0e987850c72234c46b9139118a09c414541cf8f0a017c56a82071491051e02f83d12776127c07a811f0116021477f81cf04d62df2040c26b039d01ce0a38aea80cf479c051806703c601cc8c283d1080a09ac5c1808116a101ce190804b07a218e41a5910b29224d94b9c81f704de022c0e6861100e60b720f1d1e700ce012c1e880a303c60d2e19080a307a213ec5c18b5107be4ae47b2893f26760d161b38ef680cf479c1a283d100960474312888b0c2a028c31c84fb0b6e23840338ef711aa0dac969434587c2028c08e85d7230e06840e5804b0c4a338406183d100960474312888b014613ec101933d06664b6a19fc60325c5019e47088d7118a17249f68066866b175c19a433d85a63f8a19bc3370dd50cee7838f7905b638a219cd4f907650cd60d3904486270524572430d960e571c5e240678c2a258403343018c460bb216ecad312162b9a15fc61513890ab62a58f9a82b30564265872d157901ce0c8807285372e3c01d8ca8852329b401d8ac285171e143d084d126322db48e6871d023e2da4a2d82ff0492182432942878bae448ca3395c905d9099e1338ad085072d3402f8ae684e317445dd42679512017c53a425d830a38c201ece91007a04ac0978dfe83cf1e8428e41838306079a0ecc18d0ba207620fbc1f714e909665688a5d2b8e2a1a11ac1bd25ea3baa117cb7325422b54ae38b4e845b2b4c2e49608844b075c5318b710b9615048f383b916e62d9475493410b1a1e143d088d311ae022c5a791cd2272231431283e316d24d2c3cb85d516da1d945a1946084432c2454c8ae8841f479c038420d877a2b52105c03b00e1081e2e486d117963aa20fbca492b8e29820f0c9c32035076e4a98b68839b022c0ed811d178a30a40f08b06838b07340e28fc90559076e5b98b652a4a2dc20ecd25d216a4bf20e6c1c51b8a0a9c6e641c59baa3f247d0418f8da23c3a0c5c5290a8229ba0b2c3830d62006410440d381a6235a0a3c90b1631006600c8146825b137c97c412186721baa08ed1e7011600ec31c804b12ae0f442974117885a1dac2b8407783123b8a01dc6150b92002c01d805f00ee048408e8193022e18f446b88c511aa2174109812d2412017c01d800b031636c40b28c2e83172a3c0b2d25f2cb504b630a85c9001600ec02f8077024204740c981170c7a235442e973d0cb5045e2a0815d0cb627d40d08116823b048403b804b0426017c30a86390c52002c2b0811d0d2615044ab88d311b24864096871d1b92307a096d139096232343d084d110f6321c08f84ab1e4d0476090804b00be002c4ab8aa080ef017c025800b0c2a17240908e8b0c7a235c01d80770326175c312967d00be002c30a85c902423a2c31e88d7118a235442e8213007630b4b2d8481044101de005805f2cda18542e48e8b0c7a236490c88d71136235486892251542307c6418077120a3724910847f190a1c740968c86822f24d4294815d022e2ac408e90be822f14642a0852902ba1ebc5588029022e42fa0aec541100d04b6229910282435d7401d410b87ce22aa031c7392051017e01d83bd0242018c01d824d07c645a40e3805f2772062a031c03b049a071c1f1824722d250fc1de88dd00c64ee402a40638c2a00ec025808b214a234c46a913910ba018c0c2838080c709340e383e3048e0ef4a1f89cb00c633848b5860b0cba081c10685dd2bb64534358866700fe1b5c0228309267a047c0e68c2a80bf09340e383e3048e50fc1de88dd00a900ee09687a5007618e4085805f04d2074c1f79351050a091c0af820f0c72002c30a8a5311c2255c13388d51b622cb45bb885d165246241118719030a02f43db850728bd04b6096815f007504b601d86390216002c02f82690c2a) (q (ReplayFast.packedGroup 6 0x60c0c08015004e008c00e899b1b7a25c44c9818f07a2038c030418f831e24b44bf806d0f9e1c745ba81510845063e85288df00be221c4bf83dd031d060e0c08183033206bc01d8148835f017c4c9419983060f440308085002a19dc01380230cd2007431087e704aa1954a8e85450e3603b20c7d67312e9060e0c1801f04b5060e0c08015004e008c00e803b133636f4308803b181e25fa02ac67b0cfe19a43c38015004e19fc02a842283031e94b42808482ef0d3403040f387a20184079813882eb2564005894a82d724b400589368243103c2fa40f38826089a06ac97f068e24b2069c7eb213d02e6a528f068163034c8da409da0d6021e3a3906680c301840058b7723ce01840a48061001602c203fc3df02ea4c32030c061010e027403f8b51096a04da03fc08715ae018405c82531702172c04e8b7700fe190c8e8820281735cbc0304087810e2ddc04ec05f096a2e02043c08701722d42043d75d00c101fe03085290a6a14ec5be8b7b23962de2030c4b517020274043805f16ee099403f80610c22338c6078b82810f03cc5c180d5010e0272079c4b502422e0206ac4b5170202c425a809d07e61fa405c8ef916a102e694f8202813b12d45c0809d0163017c5bb409d94ca2e045be852b29aa234c89c809d2aaa2e0a04ec22b16fa29945c0852b0b16557c101407580ea46d429e80d480ff01fc5c0805f16ee09a42ca8005170501fe005803b16ee0196025820e80c3022c5bb800b16fd001668081cb0f4a03cc1f68004805732e40058baa802f002c5d340058f4a47243c78635002e59a40e595c511d205dc2eb8d01006e007c8f3802b0c4a158c9278c9908f61e1c06282ed232e1d8c03f8061090656040328879090e02e4002406580561e3c31a80172cd21e9468080370396571423d88e923921e1c03f95810ac6175c927862505da120c0308763232e32640628177003e479c05880b7000b001478d835b275900162eb8625006e030c9348287073607c43dd800500ca063ca67406583063bf470f8f211cb23d9a002c16b001605940328d510009019629c85411755005e0e0803724d2158c2eb924f0f1e18d40e5809d08d61984032801707de23ac123829d03e21ac48f740178ac6175c927803708d601943c786352232005c0e58661013a05dc680862519d6007c3d291e724d2326423d83ed2c8e0a1c0c282ed076a1c740f8821b10f21f4c26e84db02d6063c0c0800b02ca2d3c5b8850316d906066168b67177e1e0c61a41778f4a175c87c817082cf18943bb81af08821ab20b2c00b0a464a7c5314147807625ea079c67d0cd63ee2040c9dd001625da01fc9b7001625ca01bc03f039649a401b83bd010206841f08ce081030ef40e59187080e098201bc081007e19b4312803701e60bc421e40f38f7e00de2b185d70396020495794e7007e1abc2f98d8908da075c2b5810d058e0bbc16f82eb1a0e35ac6a786e9006e1a440378d830afe051c079839b073235546c082a929de33ec15584971b0d03ce0e585d7041253b48c34081833203cc01f8351003e06ec0cc92690c4a0a1c079803f0666175c2b181cb0cde00ac17782f105be453c8a691ef0b064b8c00c818125661d940b287b90f6609941cd839902ee18dc12486b910f20c4426d820b02ce078c0e780810009078e531974714d1073e96c854107b62ee20b3d07302ce41c20ddc1cb0f22436c0cc80f3007e0d440cc80f3007e175c2b181cb08ca007c178855d061e0fac1f682650fd2271a0d1c07116e10666079803f0f2219bc01581cb0bae49a41de81a3080e066478f83392765068e1de81cb04c10666203914f276505de3c8924f0d7e4a32079c03f069e03ca0b3c7390e76420a09ac7910cde453c1d940f3807e03761a6810c80c72efc0058b4e807f175c2b181cb08ca1e4433986710cc600ac9348625007e0ef41438063255e1ae42dd86bf08d203cc8f782ed04fe06840fa91b3005212ec0bb813501ba5bd40b484e10166059a0bbc6250ac61ec43dd80af0c1a02dc0b3c2fd021904d660093c92076424c3a5908881e7072c2b185d70f22018c2dd86bf0d721ee43df80f3207640cc39c903881e7072c2b185d70f22018c2dd86bf0f721ae43df944d21221cf48494063a4d2189401f82870d5e018c3dc87bf01e604d435b8d891ae21cf46c741359b1235c46a78d551b0e1a1416b82a919f607ec69c40f38d821af40794063a4d2189401f828723de09fc0fa80630f7634e2031c6af0546346c68e8cf11a66543434a82a8807f0a8c00f85d703961e44337802b24d20ed41d9914f23de08248c387bf080600fc31b85fd0b6609942eb86250122058c19f403f8f22072c1da866f24d20ecc8a791ef0f7e1ecc3dc85d70c4a160c2b1866d00564abc35c85bb01364b8c35f84dd09b6130c01f8287058e1ae43578a3105fa0c6409a8062807f18942b18129152207a401f41458c4a0a1a09fc13f00c7018c812902d0e7640ba031c0630e8a1cfc81a406380c6409a09fc13f1b961d0c3a4908c827f1d1c3a0874b210904d609a8827289a3f4a09ac859224a203c4348135027e0d24093800b000504fe73c8e750e7239ea09ace9b1d321ce474e40f38b5e1e4495340819ff23eec7e890890d4639c2039c5c9037500ae31281cb066a0ef408681a723de1efc3d987b9003e04fc31297230ac6) (ReplayFast.packedGroup 6 0x48ec6e882d103bd05d61de825707a201841a7806682e7419c7d882b71bc503c63f6957880d703c4035403387a200ca0b5cbe900162d620a3c2c31962149465f412d84c63d4a094cea51ea20dac77b41219d164b6455a41199a8635ec1b38d7281e30f4403082bb03d21a840458c5f05923f0c7db856f1d7901ae8028ec70ade3fda019cf8700c1008e5118fcc801f003c1e880610146012c011806b01e2013cac4803280d70f44025802300c24b0c08c8121011609ac051806a824304641e8804b00464b0c13740738242382c039856f1c09048616682d31c8d046601183d11b5503c6354812905e5038e76a903f06d241a206ad0091ca60b2c7f3400f8146003c7bc80b387a209ac03040b19c0e3b12011c023012b0f440468060810b232c030402387a20184058809500460214007804b01e209ac8a686b10ec21f143128d090166177c1b586ba816302540118085001e012c1e8806101e209ac8a686b10ec21f143128d09016202ce2048c4281630f4421d8060812b008c04283d1053e19d407881188047003c0114085801e0f440308085012a04844994095801e02141e880b129460f4404a806081630f4403084090816232a042c0850162035407180b28223353c1b28d1681c70f442058409001e0184a8680ad053e0f4488380ef01e2038c950821a81c7012c43c9440816702c420480b281ab02c42058409001e0f4406a806081630f44030800f0162038c1828303081e441c00f8110823b351c6a4860c81630f4408e83050606103c883834f0161047608e83d100c209ac66e411d810a0f44883800f00c20ffc20084030f821ecc071811d025a03c405683e7043634644f5412d87a228cc030411d87a2441c69e8d3f1eaa183405b83e72855038e071831f023a405416d8e44823b0b547bd40e39d863d52059c00f07a2018420581388163007cada865301023bf2042c3d1220e003c00f806104d6028c05886250f8a1bf4059808508120c1408840b181620c7c00783d100c209ac051804b023a038c1ff885114ae0a5473083671c5d04761e880b100961aa416286fb0146441c00f8409060604461a795b50ca602047a440e38b4206c2058c3d100c209ac0078293081202c413e8ebd18ca51ea058c3d105261024051806104d602c431287c501ab1bdc37e40b187a20a4c8f3840901460184135804b003e021437e87c50bf60ef48b581cc810b0f4437b8060801f00540258013003e0f44030826b0f6a1f0c3df808d0146017c04286f505c63cd488384d90e36479c7c8800f0ff243e4085808b0d520a4c1de80e3032204446888c6f290102161e880a300c202343df826b010a0ef406a8c5707a2028c04283bd01aa1efc030826b283a023402580b081ab012c24796932b9902161e8806104d60f94042805f07a20184046801f01aa044613e80f3861a3142071c01f06250356064840907a2012ca3b80a300c21efc3e18f87164234242548f05011503261e880a309ca0182058d14f188502161e8941d01460f44030826b00960f8ca1f914d2909020656480810a5214b4561408195922b042a08cde80e73f7471e401380e6004c04289dd010225544bd803b2876267a040c073002602140a3801300e6267c04289dd12f6255c4708a0311aa21740588765000a0202058d6ed23dd02060098073010a284c4bd88e111ae23140db403f9e563c1c1678e28804b072c1db40219e0e3d0c1b38f7e8027004c0058595132d006e3f58ea88027004c00580b112de205c00289488027002c03980250026008400d80811b7a1dbcb44803e81631e3c13a827907de074c1db40ab98ca2872042c01f100201ce00a8679004a01cc2068013004219ac33e8405054901ce03983ff08120f44030808d04ee09cc7f9808501623e847f1836705a202ac81e40b184ee09cc1e0901e810b09dc13982791f4a3fa4164900a80e7028c1e88061004a008413a807308320f8c77a821b010901ce00a867d0cf2009400980210cd601ca042c27704e600841198d25119604b454e407388020a92032c1cb1e35015600a827711c9009e80c8fef059a41aa00ecc8b00162e3200ac015003a06bc00a805f00ca005600a841f004e015400589a10076096ca918df5049e45b40d4820a80ab009c042842112fe25c40398111233a038c4c3825b1306560c46991392aaa01544cd4073802a1894013897112fe0214319841f0aca108406a80c90bae0bb40e380b10eca16ec127878100e6096a064c0150c4a03ca058c0d5002a1894013897112fe0214319841f0aca10842eb82ed038e1d942dd85950f02266c039916d04b5009e00a8027023a02c40648df5026d02c6005801502d6340400a86250dba37d40ba89f70162096a08ec027002a189406480f38dba37d40ba898312a6096a064cd010029009e079802712fe5c4c4ba402781e61e141148211023a05ac01380c91532096a064c00b002a0214338866907f605cc2d589fb0dae27dc06486cf1c41009e00580150c4a021420f802704be099493482ed2a460fec20b8765030a593c0ca89f71a5e20e208ec00b01e61e1411480150c4a107c071806d1e7227dc131825b05da185440940f3942e002c4cd40e3802a0ab4042402387a201840798411081e0cea00ec759002b0054005801f003a096c50389570096278200ec015030204740a44015803e))) (q (ReplayFast.packedGroup 6 0xc9c29387630736406207ec3eb008d03de3e187b50f7e007402592f90132183408e8d7506ce361205dd3c92111020e00f8255022e059401580bb02ca057403380fd01ee146400f82550a7e14b40e7808305fe2fe20e7c00b003e28fc5d840bb82ca057400580fd017505960b2815d001603f40c5416581fa03dc28c801f02ca42f408f8a9b02b1059608b815d00ce03f407b826b05fe1504540415d84aa007c07b80fd024305940ae812082cb14d429c8ab482bb05940b882ff02b9059665c82ff02e103f607e825f01fa03dc00f82550986073c00580670a3e14c40b2810f1762589c5d141658a32007c0b295cb17f1073e07e801f04aa073c2988cb0839f03f407b8519003e095428f95cb197d03f607b85190096004c12a80730f76073c29a853b002e09c40898495173903de12a871d01fa045c133807301ee09c6005803b19762a640b540f797262eb43a980f684d7150429d8a7e84cf045c12fc01f04aa01cc0154117822e03f429a85390a62007c12a814901762e645d180672612097c0ea411781fa01cc12a8267002f14d42948017022d099e00f802b0292147c5d841b380ce2e620d0c01f02e2019c04185410a522a0a07ec7bb01f9062600f8bc500ce30d20b8c171197e14b455a41718a8214a45584083819e14b40414165812a147c06741178a6a14a465a40fd8162012c009817081f7007c0a38067003e03ec067852517f103ee29d852917e9035e0ba810d02d9033e00f8c0500ce32fa04ac01f17fe019c65c4083803e2a1c55a806780ce205c04a4067819e08541ec806704520fcc733816480cf033c10a83d900160fcc2e4968322925c6c36480830b02184ca22800500cd025604a80cf8016007cb8f40bb803e29ca04ac00b07e6007c2e481370036292203bc0e1030500a60d08028803b01dc00f804b012a007203bc095017602b402580d7170a18541338c8d0f4a08542e489db13be007c47088d311aa2364919885d21a2486446d82232c8e1c7439a8c870a52140c5508137000a307c0c986d10e9a11240c48035042a03ec07e80cf0366045c9c287050f46116c03b426781ae012c54c8b848177012c06b80bb00762e12117c01f1031035e025801f01ae08bc2ca829a845f012c3d280d70b92002c0e983ef26a20d543dc87bd0036299cbae822f171654541a18b64845f2b642b18953170e17548cb9461042e0f0a06bc00b009602ecb9a8b8f07b2205c8a48ad9000a2e2a05dc04b0176012c00f805f17c502ee5ec800b16a50136056804b00d6086405d85fb0c125b6a001c267213a09c43138267024618dc261804d001608bc039806b0466012c09c912309e6035c139834300063f8c81c9023102a1ff413540d780d618dc26184f30c02182413980d71fc640043a3873d1ffa48c480140d78016048c001880d09ea028406b94ff20f909ce30486011c9e39e43a3873d1cea48c473d40d78c1218040918637000600e440688150ffa09ac81c80d7212a4384360810f1faa197c74d426b8d1e1fc2117c62704d5013602692a102922e62026c04b0c4e099c026804b254200ec5cd862700e601ac1198b950a52448c11784f3172212acac542718c4e0394135c26700960132133d2a104b509861308bb10a4a2e8a130c53b0a522e7a12fc6090175096612c8b9917362e5430894b084b7007c3f44259972e00ec66142578cda12e40d741c99caa383c1b48e7c80cf007c0158b93175a07241fb4061858e019a026c2c70099005600a8060841b0834030425587a20182101c20300c1094e163829884a3329403041d783ae01820e7c1cf00c1093e2318060849b0b1c1744241858e2012119d73b00c108be693806080b3016403040c7818e0182116c2c71b5508ae16392c2844f0b1c7854225858e57320ddc1bb00c108861639364831f063c030421b8e1e018210cc2f700c105d6178806082730bac030410d85f60182085c2f500c103ce172806081e30bbc03040e781ce0182077c2e700c10396170806081c30b0403040df85be018206dc0df00c10356163828c81930bf403040b18e2a0182056c2c70219023606d8060810b038403040738e320182035c0e500c1019e99681030d52188c057404da21651dca4780f0802300cc05183d100c209ac046801102ea012c03383e500be0f4403081491e0e09f411740118096028c019806707a2018413583e500be0044046801f009a0ef412c84c501e5019e1e8806128ee523c4f78756809b028c1e8806700c100ce20480c88023028c02583e713e201cc051801100660f4495080ef0c4e012c009810b00920134a47806104d61efc350806b011501ce051801100660f44025948f010900ce1e880ad25424cb419740118022028c204804b0802278a008c3d100c202340258033221651dc147828d2e7252444f7826f0cce0044045914d00e606b406a80b117ba0da41658e0a8067028c01983d100c204e41e883e70bd900ce0518032841f2a5401d8a6280ff085403f4015802a1c42106c01528dd042e00a810a820f00540834203802a200a0fbc0151a69078e00a8ea083bf005410c40c5802a03120ebc0150481073e00a87dc818f005406341cd802a4b2a0e0c015122d06ee00a95ee836f005486141af802a4d0a0d4c01524e5066600a91f2832b005448a418f802a42a20c1c0150d0100a600a80288303) (q (ReplayFast.packedGroup 6 0x244c8c58887214a072690f82668357057400e801f1732170cb458611276905760cf801c81ab103402583bf00fb007c3f4800503262e5c0ac80672eba04ea032c20b10ea095a012c0d50822007c3f487a529ce057489e81cb00ca1b7c01281ab2afa01f20d5c5dd0f4a072c00f96850392081492694b92be605c40d541c980961e94b8a8667003e02b48a68177215a0992012c04b003e10443f487a5227a199cabe81e3004901963d2806482bb104400f83ed0fd103560ae83eb01a90576025821901aa05740d881c8843310441df41c988221a6c34f8667003a012c00f8293229a44f462395d682bb23a436f40d58dbe007c20882630d361a7c025801d077e23a40d88128809f359c027815d045a0722027c2d90596400400e822d212e03540278f4f0479035602580d48393007402580d5145e3d3c0e441718316002c0b8408b803a1dbc04541f9a06e3b2c1b4900883c32e5c852876f0512235a0efc4fd003906be00e801f17de2d544ab813a82b3007c5da8b97117624f2099c6312a3102de3af87d680df02dc87b4051802202b43e087b90f7e0e348c8839504fe07d40fc81e100a215ac2bf8037018601bc7bc8f2b1b723c1c7148f73056e3962037c0f104d501461c68011232209fc0fa81e1072a02b43dc80130eca014402480f103be04ca028c3950f821ee43df801f019205dc02883c51bd6157c0ac40518f7e0e5406481770f7211b40288f791e5638a40378f6280a31ee400991410d4e01448a390df0efe4f440ef817b034219bc7b58d3909b606ba0f0c7b30f7245bc1ca80ad0f7e004c06f80f301c2060c0f089d9062e0c740e281690431060e3bb8773006e060a060c1691b220304033821e82b305647b542199b220862135cf071ec65a046dc84151ee504ceb40813284cf30d40058b70837b29a455a805f02b629f40de804b00be1c7c550425f84ca095e0b28c34848703e465f423f986e01fc5df423da09a0da477440c181822ada012c025077d087e0608a888437007c132421981822a5a101c0c1156e002c53a40ff8c6a1e9427b405f9492002c529801f00be2972060c2030182007c2ca815a8183080c06080ff0b2a29f207fc7a101fe019c15f8a688407017c07fc01f0f8e052453940579ebe04ac02b80ff10c907deb2387e883df064cb598b9680df1ba403741eb97320d1c53941e386f2453a0c5c1e3031614b45d841e78a32020424a815883c7062c53941db97464b245da41d78cca095a0e7c2cf0be1070e37592da82cf1c4c0b341c1828631ea0ddc9330191068e13c875d0305063e31981e282eb2d5409d819f17b1059601d8b6682bb390c1668e7880c3018447e415b956a00ec5344115803e045209ac2110c2a2aec00e4133803a031c0c4800b1b6630ca08ec16102aa032208bc1fb01ed04560f782688227213444a411188e21a24099410d833a0072082cf951d8e0dac80240fd873a34b41cc824281df3e84767836b2079035e07b801c818f2d3c0338b6681773d441a28f3e80e709541df400980e6002205ac04b077d02c600f950681570e6c1cc83288123070c76740838172007203ec78f076d011e0558fa5022a413a004c0bb008e020c0778219021a05d40258013003a007c12a87bf01621eec62b90490376080c15180090e66155c2ad807d064e0e8c048816904c607c408b81ff0222319468a92ae812302441df407d803a086402387bf0f76012c009808320920c940a880fd0b5a02d2004c01d043202ec3df87bb0096004c05881bb04060a8c041904901de05d400f800906561b1c23080c68013007410c808301761efc3dd904918ae012c00980b101de04340ba82550012063c3c582028013007c35e815b06560e8c063807d0936126469c92af0012354c6c68d051a9a1a8c67c40c7aa8e157a05dc0bb008e020c077821902ea1eec7a9804b01320e641cd8327065202d605a87bb0f7e007400f8f071ed634e47bf836b28724be47588105285502ee023804b013208640ba8013003a007c12a87bf0f6a1eec10d81bb04ca098c8b781cb01760ea41cc8d7f188607bc0f981350b76452caea83250e6e141406b40bb8f76020c0778175018e0ca419682a302a2452c05d40c78f761efc0e5804b002606ec10d80b1013203bc10c8175003a031c337835f092218cc08983270736310c20b81f32d0e035a063c1cb037609540c780c70d821afc0fd81c529ea07aa07bcc671e0d011e023803b01de08640ba804b0026007412a87bf0f6a1f0c05887bb043603dc1f581d301fa026408e82a30736060c621901906be105c0ae847303622f242ea81db15a90576125914b086a05cc5b3411d86520c9c11b83c2822f315c8278fa503e204561b58ed281ef02c402580130f7607dc10d87bf008e00ec04180ef02ea007c12a83eb03a65584b9780fd287e047c8a6855b0cde1cdc194839b202210d45c98b9b172a087c0f340478c6e020c077821902ea012c009801f04aa1efc05887bb043607dc023810f023e04542ad84c101ee08fc10b823d01fa4534337873706520e6c293901081fb06ec05890db0405011eab0801f04aa03f413480b10096004c3dd81f7003e086c077817504aa0fac40c8047065a0c9c30486c1233e1b6c0a481a311f62e6207ec7b5021a012c00987bb0f7e075c05881f7003e095410d80ef02ea03f41f581bb0382) (ReplayFast.packedGroup 6 0x1ef43dc801d003e061401a811104da162488a9199084a1694001818d001a2bbc59781371532185402f8b3111a25a1459540038f72465c059801f17322b6c5c8802300ea06f4001823882230074088819101c7002c3dc8025003a1dbc0718ad48223002c0578185016600a4005801f0ba2019c5da813b02b2013427f946d11be221c0f783fc80531ee43de9115232e007c05987e900ce002c3dc811100522d7a088c01f01661fa400587bd0f72254c014814e815f02cc3de803915c500d605780348177012c00f8b971986082c05d40b58fd64292057c7b9030a47bc0598025003a02d405780cb83a2007400f876f0b86038c133801b0195038e36883432061032e063975d14c502d60cb8192815f02cc3dc91ef003e00945cb8b9900f22d9c368965b206224443a493f880f3032c00e40358f7201e401a87bb023203247bb81af1ec215bc0e84079806a1eec059804b077e3d3201ac1850f760464064803500f202cc3dd801d0f7202d40714079830a1eec00e87b901c62f740fc80b3003e07ec03c812f015e099421a815a815f1ee40c287bb003a038c0fd824b003a1ee43dd818500f207e405980250096448c057807d02ba15bc06382b9211d0346059825a806b1eec08c80c9006a03443dd87b9030a012c89181ad03a103463dd81b5202900d63dd8119019202cc3de87b9004a007400f817f039a073c1348263030a00d40269114806b048c01a826d00163fac83490650142034440887f5009a4e3c82b81110d0e417c0b18de0839f012c89181ce83a302cc03e41cf8f7206148f787bb20d2415c2b781ee839b1eec08c80c906a6061413d80b30f72007400f81af04de06d40e781cd032e01f20e6cb97039a2e620e7c0b3003a007c03381c900fa073685288d510e21dbc1b641c980162dc45af8341049629ca0dac0b3016906be025912282ff1eec3dc8e771cbe0094739804b01660e6c71b82af0d66209c42c888d02fe448c734417f8d0e365c0bec1fb077d05ee00e81af03be032a0a7c50f00ce2e42096c04b07960bb48ac4119816602b2057d07b1dba0da482340799bee369c1b48dd880ef0aac72c40398f72012c56d806715a600e48cc946102f608ba01ccadb003e1ec43f48ae50b92006c02f80ad00ce2b4c3dd85a50baa2b7401c87df0e3a2574304860715c2229c7768adf11ae01ac27985772ea100e603383ef15a500a600f87bd2332175413784250ad6338c130802929aa254c46f8887243e2da2014c5d1003e076c5d886cf08aa11e444f88870391008e3de801f1732008c8cc85d5029d008e00f8b990f7a1eec2b1802500961e9431a818505e61e3c0118b55034e50ac09b91a9046a18341eb80f50dca12dcadb4023809602b41df856b00964d740be915928c63b441d582190aee2e443678fab20aa377c72e807905f1003656d803b165d001e012801f04aa05fc08c8d7f000e04b401181e503e600a42b1800c8053046434d804b13861dfa011c0251ea5001e025801302fe001c081802502320e0c6bf87c10f6602bc02481cd0d36008c3bf875b1bc9008e02481cd0af2003635c9142800f05fc08c8009004a012c01180df2032001c00681b10ad615fc7d88fcd1f26416c15382f8801b012c0bf8119004a35fc01180df001a001c3d987c10012004c0e380390ac601bc014403982fe04641c1869b00961dfc3ad83b2801b1a6c009800d03a206d49e887730af21ae403b4007800e0462011c119000e012c012817f02320e0c10a80091f6241ac7f78e630d220284374803920b645041e284970986008c0e74215a6ba082a08cc17f004a007462b804b0012453c3b087c50c4a06c40e586671afe04620d3c213042a2d52014c1a7005105fe012801d1886043612a810d0d36012c012875d0efe45340bf823d003e04b4086869b00961d7412a801f1a5a1dfc8a6817f103208f63e08037139a175c87d8208821b0094086407f973601fc5aa4159803a06340c88158845b465c07f4205803a007c102421f977216545cc406f815e01ba10cc21908e500960598025003e1fa488f84b080df01bc064411980961b6436f8119043317742ea81b082330074025866f0d72453c08c416b83aa14d40b541798e6e18cc0bc860c840b2e6c5cb9525173100e601c868f099e23ba05fc0bb16aa2e6ca788b968177007410980bb17da4294865926281770074aa88822804b02cc05d80250d3a1a6c05f815d801609bc06ac1df035d02fe34f80d5003a1a6c05d8293004a199c025820b11d60fbc3d291c9064602fa05dc02501aa1a6c34f8667003a007c0ae820504c6086405d42058096082c10c935c82eb012c0ba415d804a007c36487e9000a05740c94025840a019c06a80250d3a1a6c34c801d003e1b2410f822d047a1fa403e876f0b865a2c834901720b224443a4856d231618f40ea928703d508f606a869b003a3b5c3b7807c845b007c3f4821f01aa199c025914f22e5087e102806701aa199c025801f0fd244f43de821f036223a410c935d0a1e07544a98ad2843f012c3d2869b0d3e199c00e8293043e007400f82630251087e0e9935107de453436990ac8433012c8a74205803a081456d801f17321ef410c8b910a764d044a98b968433007c5cc801d11d22d9c5cb826d1185081600f86c90fd200140d58b9681ab103406a86c90356007400f968b1222)))) (q (q (ReplayFast.packedGroup 6 0x360c480c7001a018a00bc51909de079a006c067026a2c02001c00d000602cc3d8804b0046005c10581d312bd005e059801f0fd2008c00b8110804702cc00b802316ce01f436881aa8047005c006801f01660074025820b007600141838cc2802f005c059807d0166007c012826701a2005c0068023137a05c43d8801d24721c740fb40258166034400b800d003e008c4de817100060ccc03e8b6327c5008e08c81770005005e001811902ee002c00f801715ca000c1998a7307fa220446291af0c922dc200bc003002e0ccca8a40178232000c07880b30f761ef43dc8025003e1724005833307fa220444291af231618fc32186130a32005c27f92a90a522eba00bc5190a76005c2bd802315bd005e00b919704c1008e2bd8b9d0baa377412e9198801b0034005811900ce007c5af80030166172400d81770a450036059801f001a1fa4088800d01661ec400e801f0fd2008c0af87b10166003400f87e90046013413181a70f7210dc03a805f11c206146d888d72ea252d2011c01f003a0754597813703b206f407c9685019d003600f80b3001a02ec3f4400d8166007c5cc80230fd1000e059801f001a00d403c800317320444011c00502f62e5c85288d7118a596c0634003806a003408c800301e602cc3dd87bd0f72009400f806716be172400d85230046007c5af801d04c62b4c4ec92f1063a04ec0b4816f12a6053c2ea8493231901e601a800d00060aec059807f006a00340338108806b02cc12d80030166012c01a81871b5d00d6011800d0166007400f80d31731003600180b30f761ef43dc8025003a012c00f800b006a082c01d821325de330c002801f001600ec00e821325de330c025820b07de01e4134800d027e224c0a885a50335003600f803b0096082c00e800b001a06341f7821325de330c38e831d0e6a42b465f94610baa32c40a386cf08aa4c6c41c88b12eaa2a2a03cc9d9287e0c74a3085a7048d00d600580b3003a012c01a807900e20234057808480f302cc01a800b0f761ef43dc8025003a013406a91990b7a17540628aef031a01e2062c04d003e098c005801d018a185409a863f05022c9a06ac7bb0166007c01a82630016009400e818500f2031409a8074818b002c59781d900da27640de8735048500d605980350177001402640798016007c75d8bee809b002c06a4035801602cc3dc801d0176012c0388615001602cc0d392028007000c01a804d00f202f405980d9018a02cc0d3804b1a8a01c205dc185032e47bc05d40d9817a02cc025801d003e082c01d939301970014661407981b6032c0268035000602cc3dd87b10f7a1ee406c807881b7032cbae804c80f3007c31b8b990096004c0ad820505da47bc2eb84f700f2138c26e9333124a26ec5c840d9806a007c059804d1732034c00e40cb816600d408c801f1732013400187bd0f72007406580d3800a0782065c1cb16aa007c5cc804b00262e6c05f890b29ae158c17691ef0bae184c5c9806b01b61104372942b031d013601a8003017a046405987bb0f7a1ee40688111009a00ec30a81a719f9013605e801d0096007c597818d2726167c10e8cc317de20e41f791af2636077436781b91962175421f822d04a20132057ca9915dd02360af801c810b2cc40af8b9a806b000c011803501a1014e1eb8f57032900e6033800b021100d608c80b30096004c00f8035011a02140db8039009b004c131814307de06541df82a111d500e608c8035010a023400e878f0c6a019c005810b01661eec3d887bd0f720094025801f009a040c98781b1050a183401c810703a900d600e8119021602cc3dc804b003e09a401a804d877e04a201ac119003e02cc134801d00ce002c08587bd0f72012c0249159261e06c46388285007207ac06985228007000c0684029801630ec1fb88852e32462c5d691b5232e2e92001c003001602cc3dc80250196000c014800b01c602ba014c7b90f7a1ec43dd80b30232000c064803501b21e3c31a80250096007c093805300524c3c1798879009a098c083c5c900ce002c02580130036254c291814f13b2465c08390fe809b014c025801305e606dc00f83ef0099049e00e92f1001631d45b740d98f761ee4012801d0096008c06c856b0ede06c476640d98016007c572806716be0fbc0e980b30f621ef43dc804b176a014c014804d809a09a44864023801602cc3dc80250195000e01a87bb0232032413d801d0006008c06880051f3e064a062c00501a9008e059802304b501e65cd95bd018a2d52011c0b3000a007c5cc8b9700f223ca001c0350f76046406480b30f72009402580d915b6000c01181b100f23b32001c1270166007c5cc87bd0f7200740258b9b0f0a216c5cb80530006304c13740038f7a1ee4059801f173200745cd878510b62e5c029804b084a000c6099114824f02cc56d801f17322d540889411173504460598adb003e2e643dc801d00464bc428a40d9806a1eec08c80c904f602cc3d887bd0f72012c00e801f00ea057c0a48f9f1986036408883ef009b014c2b181d326a201341e1930f222904463de87b900a6007c059804b002609a445740d9806a01d400f80b3003a057c0a487bb02320324012826303aa01b44ec859f03b22ad43ea80f5024e583406c832680eb02cc00f800d15de42c459740358f76046406480b30f62) (q (ReplayFast.packedGroup 6 0x419a012c691000600740138033033a310c01a8009002a03c402087c1013601bc07584c309ba1c2c76f8024807b18dc2d98132806b009c00a80330042000c00e8d7f1fde3ec416882c920d640640ab80350f7e310a01ac04b0f6a0182013c01500660084001804b02160404a038026802b005401980031cc5003e01980150006398c12a804b0082003c1268101280e08ac01e803f048223f401a8227011500fe00782550096501c001802102aa03b201ec0210006401484b82cd2079003e00780210006095401e840f01d9003e019800f09d2139c3df8003003a310c0968c56806700fc074803304aa10242058044807b0084001843b007a16c2019c01d007e010c019800301d201340aa80b8809b00fc0218157028200841cc95e0808b00840018f2b008a3c1a021c04b00860efa022c2c91e79010e01f804d008603a40198003003a011407e80b8808b07b4100803f009a03a402080330006007405c8d371a720e7c88c85bb012e117c24581a11ed5010e0218045009b007c352404580060074019803f01d203da021c03f01d200cc0aa804c807f012c01f83bf002a000c0fd8e28802f00840018016807f0084001804b04aa102411081e8806707d40258033077d00ee0aa81148067012c010800304aa102c1108f2b2b7e070a00bc1e9009d0056025803304aa00546228043004200cc004803b002a095400b803f0006007400f82651e563dcc7bc8f0701720e6c03b8f148087005401f804b008a010c0494045802a016400f803304aa00fc35280fd007601d200cc003019a007200ac03304aa00fc01d8003003a0054022819c802b016401080bd0066002401d80c904aa00fc034801f1a5a017c08a805d0c6e09a43e087b3013612ac00a89cd0006012c949820304160ccc00f92b1023e03d40c58259246a04f200ac059009600cc02f8255007e007c13481fd0eba017431b81c701321ac400c92af0f821ecc04d80bd0026000c35384930346418c00a84bd0101017612a821a80b300cc01d8255000600740258059188a045c1df40598066095401f803b000600746218045822a3d4a019c0030076008405e81e9007e00ca00bc03f007602f40108003002e07a4019c03300f5005e01f803b017a0084025801f0012032400b86b72be61b7c188846d093a125c24684ef008a020428885f700b20174061868c80b31b7c047808900b1011600480210006011202ec003001202f426484ef0042007400f8081143614442fb858309fe064475e8ec71dd239fc0d2809e80b3000c0048021017a00ec064801704aa1adc00e804b000e31148a18f6d01ed005e00b8021017a002412a803f000657cc36f846d092e13bc2648059008b01147fc4059803e04840408067023e2a042a08094808b028484390770fee53fa00bc021017a002401f8003003e57cc36f846d092e005c843908920ee10c43fa8ff910c6196474b403f807e002400180450076008408e8f78807f00fc01d80bd0042012c009800303d206040a586990106459419886ef04a61adc8bc90df092100fe01f803b017a0084001805903d20b3c0b08f0680b300fc022803b017a00840018009019201647e090910296421c3458e9b0e7e42541858fd50556197c089404f8012032201fc045007602f40108003200200240f48161007d011601d8021017a1c0c0dd8003030205da01dc0bd0202011401d825500ba012c0be804e80bb000c080804b27ae02f4022803b0012015603c8f788077012c112803a809f0084001804b20323fbc1658009019241ac9eb8086807b0084001843b1ca2310201dc0210006013c81c833d1c9d008603280510042004407280f301be0954001801d003e00ec01e81c51792072c1cd83a700aa0c54060826503fe07c40b69611015e011c24496c680ab019400880df0006039401e807d038900f6010808503f6004403280e501be000c01e839b0fc500f6010808503ea07ec00880c48077008400880090006071c01e808503f6080403f808d07d6071c31b824723aa50fc02e86050076015404796c680fb0c5c046403d80ca0144010801101ca002407980df04aa000c0e28bc9074202741258203007a08dc03e409d8042071c18a824680cb014400882550576029c0088255003e0144025806480ff0c7418d824680a31e94001916e80430084025801100a2095407280090006007400f8819007634b41df819c80a301fc0288084811b004400480df000602ca042c01101ca001c00480df0006027480c407f8022008400482550006007c04640218022039400482550006012c03f81b10c4a021402887c50f4e078c01040858022012c03f81b1010a007c12a826301ca037c15d8007267a029e01c823e810b0044004804b0026000c3d293210eee03840cc80b680ff007c008825504c6000c7a980c7003e004412a82630576000c00e804b07320e7c95f803900fe3ac40df8071031a029c04240c78022095400f8263018b039403a40b38166424c848873d2065004600880ac8043000c00e801f04c6008205dcddb06ca36a2059d44d20721ce43a3903a80fb074c1d08249062a01f2057c003003a35dc6a683651a29023601d88188107100406e407d861206ea03ccf730e8e3cf203ac0030105017e0018f52809b000c06b403b8bf628da01ac2f306021aa2012d2d511d9008e00f81b303a9) (ReplayFast.packedGroup 5 0x3da44769109159a0c8cb954025801e000c6dc80151c52007c0a98f6b026213341bb40198d460c2478a4015801e0084001801f004a006400a80ad01e200247958db91e0e3cf4b408f790d6a213442a84f50ffa3d7c7b48e8d0e7a1d242618f7d003750e47b54019815a042a00ac025003e09940019293004e03c4012801f04ca00540078003003207c45e48257086a406200cc0250406009c0788015003e09940e3800f0006007400d8209005208ec1cc8091003204ac05d8dc48037009c0788025003e099400a800f000616f40ff8bc904ae006c1334029804e00cc01480f1002a009400f8265038e534400780210096082401a856925ae085c3ae803b28821dfc3d986270cc60e7c0bc80aa8077188c4e687b309ba026a01ac025004e00cc073802901e2005400f8265038e012c009820d009600840098003003a1ac476d811b00a500ce014802701e2009400f8265002a000c00e804b1a7600cc01d86b1033a02440ff803f0406082c1028341006a016c76d403f804a00f6001801f2526099201dc025003e09940019293002a009400f82650066175c45b8029004e03c4101803b01521f04b53403b8bae00d42eb8009038e00840258013032a1ea42fd8250806b012c105801f043e0f5c025820b001e071c1048003074207140b28c3b16d500ce69d88b70052009c0788015004a007c13281c7001e012c0098003009207cc0f881c128ea2f240ca857d041e099c12b83d701fe30ecb9984b28053009c0788015004a007c13281c7001e012c0098003006622dc69d803528ea01240f881c121322f240ca9581041e099c12b83d7005100d6019802701e2009400f8265002a000c00e8c43008e03bc01a81ff007600f4949803f0406161c095946b1d1d00fe0078003003a012c949839b0416071453d403d807600d400e8003004e03c40778021020a011c621800906d60acc34a8ee929961ba442684f5057a0e6c14b8ebe807700d400e8003004e03c40108105008e310c004800f1f86425c67986e90d221ad442684f5057a0e6c14b8fd6806b003c001801d1b8a36a41b58dfa8067009c0788025003e0994114801500060074025824f0f4e1e94101820b006607c48a78c568067000c00e801f23de03bc1028341039202d45b74027815a00960518024802b005401280a30029009612a80210006012c07694071ea610240224015803e09a4001804b2d35003e01a80270066001c0078015004a00ec00480f100060152012c0150066000c01281551ea500960128015001e00cc001803c804b000c00e80270066310c01a8009002a03c40108fef1afa3ec480c906b0dd21ecc01282b5021a))) (q (ReplayFast.packedGroup 4 0x2c0088255003a007c0ea861502d64d342cd87850e3e09140028aee80030004006804b002209541df801f002a075430a8019000a59c412240198016004412a86d102e9005600882550002003402583bf002601b405881df009600148f780710eca172439792ac801b012c0088255077e002c009801d003e099c21c88e112ae172405888d7186647bc46280050eca4fb461b40018016004400482550026048c00780210006007400f906b1bc63fbc7d881730d6a018c006826710a621544708957287620243fe88d7186600047b485d70c4a08c2009c019014602b40258019003e099400d820b043e012c00c801f04ca006c105820300262e6c3c2820704bd004e0258019003e099400d820b0406004c05a814c8027002400d82030032007c13494d1002a012c00980030ac6175c3128037004a0ccc09c83fd110a462c29b8ac502ce06a43e2818303ae1edc28c94d4804b008402582870375006e01e80198042000c79580151c52006412a82cb0385006600a80031c52003c6dc80ad00323a3409280510405006600780031b720054714801902723cf409782030f4a590400780031b7204e479e812f00123de401680211e56007c01284c3099a006a012c0a1005d006600180091ef2003c6dc80211e56005471480171e0e00647be80250986) (q (ReplayFast.packedGroup 3 0x12c949820a8003004412a8003000200145aa92950071001600882550002008c0018067000a4a5405f400580220954033801f0002004c09b80230b9200145cd95ff121647ac364861311a62e4ca6a8233288a03ea000c01104aa004c00e804b003e002c000807117de04dc10892ef01950006000800b0022095400e804b11c223548689225001a2fb4312815f050e2bba006c01d11c2235486892250002064c0088255003e004c09b804b0289000600e80010d92067c00880070026064c0068177002d003600882550026007c05e806b001a01b409b8211016247bc3b287951212244442e918b0446238430d802a801b) (ReplayFast.packedGroup 2 0x80132eba000c025801100e5000e00280010026000c11480211fde0044004906b001e378c005810f1d29001600080132eba0014008825500960efc00880130246003c01080031bc63fbc80c80f10272398c0038fb1014200c4833400b814a015a002c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41724 : (runProg 6 (evenMask 217) (s41724,get4 s41724 0) p41724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h28 h29 h30 h56 h60 h64 h78 h84 h87 h91 h93 h94 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s41724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R Z7629 u64 64),(R u1 Z3 1)⟩,⟨Z611,Z4565,Z611,Z611⟩,⟨(R u94 Z1653 94),Z5291,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2322 109),(R Z6901 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z166,Z3616,Z7834,Z166⟩,⟨Z904,Z4776,Z904,Z904⟩,⟨Z1863,Z5502,Z1863,Z1863⟩,⟨(R u113 Z2521 113),(R Z7053 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3847,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1176 87),(R Z4942 u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2021,Z6089,Z2021,Z2021⟩,⟨Z2731,(R Z7303 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z449 65),(R Z4154 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1342,(R Z5097 u78 78),Z1342,Z1342⟩,⟨Z2202,(R Z6628 u64 64),Z2202,Z2202⟩,⟨Z2999,Z7399,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3395,Z7669,(R u65 Z29 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4618,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5343 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6927 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u1 Z200 1),Z3665,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4828,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1885,Z5633,Z1885,Z1885⟩,⟨(R u113 Z2553 113),(R Z7175 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z348,Z3883,Z348,Z348⟩,⟨(R u87 Z1192 87),Z4984,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2053,(R Z6244 u16 16),Z2053,Z2053⟩,⟨(R u56 Z2790 56),(R Z7326 u16 16),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z489,Z4216,Z489,Z489⟩,⟨(R u91 Z1391 91),(R Z5159 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u107 Z2227 107),(R Z6748 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7433 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R Z7695 u28 28),(R u65 Z62 65)⟩,⟨Z772,Z4690,Z772,Z772⟩,⟨Z1774,(R Z5391 u84 84),Z1774,Z1774⟩,⟨(R (R Z2459 u16 16) u64 64),Z6969,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z251,Z3715,Z251,Z251⟩,⟨(R u87 Z1072 87),Z4876,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1939,Z5773,Z1939,Z1939⟩,⟨(R u113 Z2614 113),Z7215,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z4030,Z380,Z380⟩,⟨Z1218,Z5035,Z1218,Z1218⟩,⟨(R u56 Z2069 56),Z6306,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2847 56),(R Z7348 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4292 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u29 Z1477 29),(R Z5199 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u43 Z2244 43),Z6788,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u94 Z3203 94) 126),(R Z7485 u64 64),(R u126 (R u94 Z3203 94) 126),(R u126 (R u94 Z3203 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R Z7757 u28 28),(R u65 Z118 65)⟩,⟨(R Z825 u78 78),(R Z4751 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1818 107),Z5468,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2505 49),(R Z6999 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z285,Z3765,Z285,Z285⟩,⟨(R u94 Z1126 94),(R Z4914 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1981,Z5822,Z1981,Z1981⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7281,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z396,Z4100,Z396,Z396⟩,⟨(R Z1305 u93 93),(R Z5072 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6430,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7379 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4432,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5241,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2299 45),(R Z6844 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3293 126),Z7576,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z7639,(R u1 Z8 1)⟩,⟨Z615,Z4569,Z615,Z615⟩,⟨(R u94 Z1662 94),Z5298,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u109 Z2326 109),(R Z6907 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z176,Z3620,(R Z7841 u64 64),Z176⟩,⟨Z908,Z4783,Z908,Z908⟩,⟨Z1869,Z5611,Z1869,Z1869⟩,⟨(R u49 Z2525 49),(R Z7062 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z331,Z3859,Z331,Z331⟩,⟨(R u87 Z1180 87),(R Z4951 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2034,Z6118,Z2034,Z2034⟩,⟨(R u56 Z2750 56),(R Z7307 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z466,(R Z4162 u78 78),Z466,Z466⟩,⟨(R u94 Z1346 94),(R Z5120 u78 78),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2206,(R Z6700 u64 64),Z2206,Z2206⟩,⟨(R u107 Z3037 107),(R Z7410 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,Z7675,(R u65 Z34 65)⟩,⟨Z724,Z4632,Z724,Z724⟩,⟨Z1745,(R Z5347 u84 84),Z1745,Z1745⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6931 u16 16) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z992,Z4833,Z992,Z992⟩,⟨Z1889,Z5646,Z1889,Z1889⟩,⟨(R u113 Z2557 113),(R Z7183 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z3976,Z357,Z357⟩,⟨(R u87 Z1196 87),Z5013,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u56 Z2057 56),(R Z6270 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2827,(R Z7330 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z501,Z4234,Z501,Z501⟩,⟨(R u91 Z1397 91),(R Z5166 u78 78),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2232 107),(R Z6763 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7446 u28 28),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R Z7722 u64 64),(R u65 Z66 65)⟩,⟨Z776,(R Z4733 u78 78),Z776,Z776⟩,⟨Z1778,(R Z5398 u84 84),Z1778,Z1778⟩,⟨Z2479,Z6977,Z2479,Z2479⟩⟩,⟨⟨Z262,Z3733,Z262,Z262⟩,⟨Z1096,Z4884,Z1096,Z1096⟩,⟨Z1955,Z5789,Z1955,Z1955⟩,⟨Z2628,(R Z7228 u28 28),Z2628,Z2628⟩⟩,⟨⟨Z384,(R Z4050 u78 78),Z384,Z384⟩,⟨(R Z1222 u23 23),Z5042,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2080,Z6328,Z2080,Z2080⟩,⟨(R u56 Z2856 56),(R (R Z7356 u16 16) u28 28),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4337,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u29 Z1490 29) u30 30),Z5209,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6800,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3232 u64 64),(R Z7511 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3545,(R Z7764 u28 28),Z141⟩,⟨(R Z829 u78 78),(R Z4758 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1830 107),Z5475,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2509 113),Z7018,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3774,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1131,(R Z4921 u84 84),Z1131,Z1131⟩,⟨Z1989,Z5838,Z1989,Z1989⟩,⟨(R u49 Z2688 49),(R Z7289 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,⟨Z1317,(R (R Z5079 u78 78) u84 84),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6446 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z2950 60),(R Z7385 u16 16),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z596,Z4450,Z596,Z596⟩,⟨Z1608,Z5269,Z1608,Z1608⟩,⟨(R u45 Z2307 45),Z6863,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7587 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R Z7646 u28 28),(R u65 Z21 65)⟩,⟨(R u45 Z622 45),Z4585,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 Z1666 94),(R Z5317 u84 84),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u45 Z2330 45),(R Z6917 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z185,Z3637,(R Z7845 u64 64),Z185⟩,⟨(R Z932 u84 84),(R Z4792 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1875,Z5618,Z1875,Z1875⟩,⟨(R u49 Z2529 49),(R Z7117 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z335,Z3863,Z335,Z335⟩,⟨(R u87 Z1184 87),Z4958,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2044,Z6176,Z2044,Z2044⟩,⟨Z2770,(R Z7316 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z475,(R Z4170 u78 78),Z475,Z475⟩,⟨(R u94 Z1351 94),(R Z5148 u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u43 Z2216 43),(R Z6715 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7419,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,Z7680,(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4648,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,(R Z5375 u84 84),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6942,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3683,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z999,Z4861,Z999,Z999⟩,⟨(R u45 Z1904 45),Z5756,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2576 49),(R (R Z7187 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z366,Z3989,Z366,Z366⟩,⟨(R u87 Z1200 87),Z5020,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u56 Z2061 56),(R Z6280 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u87 Z2831 87),(R Z7335 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4254 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1409 91),(R Z5173 u78 78),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2236 107),(R (R Z6769 u16 16) u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u94 Z3188 94) 126),(R (R Z7452 u28 28) u64 64),(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R Z7744 u28 28),(R u65 Z70 65)⟩,⟨Z811,Z4738,Z811,Z811⟩,⟨Z1782,(R Z5411 u84 84),Z1782,Z1782⟩,⟨Z2483,(R Z6982 u28 28),Z2483,Z2483⟩⟩,⟨⟨Z268,Z3756,Z268,Z268⟩,⟨Z1102,Z4897,Z1102,Z1102⟩,⟨Z1964,Z5796,Z1964,Z1964⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7238 u28 28),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z388,Z4071,Z388,Z388⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5058 u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2088,Z6350,Z2088,Z2088⟩,⟨(R u56 Z2863 56),(R (R Z7360 u16 16) u28 28),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4350,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u126 (R u94 Z1560 94) 126),Z5215,(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6823,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3237,(R Z7556 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z157,Z3564,(R Z7814 u64 64),Z157⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4762 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,Z5482,Z1849,Z1849⟩,⟨(R u113 Z2513 113),(R Z7026 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3817,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1136 94),Z4928,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1993,(R Z5968 u16 16),Z1993,Z1993⟩,⟨(R u113 Z2712 113),(R Z7294 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z404,(R Z4124 u78 78),Z404,Z404⟩,⟨(R Z1332 u30 30),(R (R Z5083 u78 78) u84 84),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2176,(R Z6492 u64 64),Z2176,Z2176⟩,⟨(R Z2971 u62 62),(R Z7390 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z603,Z4553,Z603,Z603⟩,⟨(R u87 Z1618 87),Z5276,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2312 45),Z6872,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,Z7608,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R (R Z7651 u28 28) u64 64),(R u65 Z25 65)⟩,⟨(R u109 Z659 109),Z4592,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1676,(R Z5321 u84 84),Z1676,Z1676⟩,⟨(R u45 Z2336 45),(R (R Z6922 u16 16) u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3653,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z958 u23 23) u27 27),Z4803,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1880,Z5626,Z1880,Z1880⟩,⟨(R u113 Z2549 113),(R Z7166 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3875,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1188 87),Z4965,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2049,(R Z6234 u16 16),Z2049,Z2049⟩,⟨(R u126 Z2780 126),(R Z7321 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z483,(R Z4187 u78 78),Z483,Z483⟩,⟨(R u91 Z1387 91),(R Z5152 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2223 43),(R Z6730 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7426,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R Z7684 u64 64),(R u1 Z42 1)⟩,⟨Z753,Z4673,Z753,Z753⟩,⟨Z1769,(R Z5382 u84 84),Z1769,Z1769⟩,⟨Z2435,Z6959,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1008,Z4868,Z1008,Z1008⟩,⟨(R u109 Z1924 109),Z5763,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),Z7198,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z376,Z4016,Z376,Z376⟩,⟨(R u56 Z1214 56),Z5024,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2065 56),(R (R Z6292 u16 16) u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2841 56),(R Z7340 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z512,(R Z4276 u84 84),Z512,Z512⟩,⟨(R u91 Z1440 91),(R Z5186 u78 78),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u107 Z2240 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z7474,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R Z7752 u28 28),(R u1 Z91 1)⟩,⟨Z821,Z4744,Z821,Z821⟩,⟨(R u43 Z1793 43),Z5464,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2490 49),(R Z6994 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z273,Z3761,Z273,Z273⟩,⟨Z1111,(R Z4908 u78 78),Z1111,Z1111⟩,⟨Z1969,Z5806,Z1969,Z1969⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7256 u28 28) u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z392,Z4084,Z392,Z392⟩,⟨(R Z1278 u27 27),(R Z5065 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2098 u120 120),Z6406,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u49 Z2902 49),(R Z7373 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4368,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 Z1575 29),Z5237,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u107 Z2273 107),Z6835,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3260,(R Z7568 u28 28),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z161,Z3595,(R Z7826 u64 64),Z161⟩,⟨(R u113 (R u65 Z876 65) 113),Z4769,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1858,Z5489,Z1858,Z1858⟩,⟨(R u113 Z2517 113),(R Z7033 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z309,Z3829,Z309,Z309⟩,⟨Z1140,Z4932,Z1140,Z1140⟩,⟨Z2000,(R Z6026 u64 64),Z2000,Z2000⟩,⟨(R u113 Z2719 113),(R Z7299 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4149 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,(R Z5093 u78 78),Z1336,Z1336⟩,⟨Z2197,(R Z6532 u64 64),Z2197,Z2197⟩,⟨(R u126 Z2990 126),(R (R Z7394 u16 16) u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z607,Z4558,Z607,Z607⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5280,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2316 109),(R Z6880 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3326,(R Z7622 u64 64),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,(R Z7631 u64 64),(R u1 Z4 1)⟩,⟨Z612,Z4566,Z612,Z612⟩,⟨(R u94 Z1654 94),Z5292,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2323 109),Z6902,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z167,Z3617,(R Z7836 u64 64),Z167⟩,⟨Z905,Z4777,Z905,Z905⟩,⟨Z1864,Z5608,Z1864,Z1864⟩,⟨Z2522,(R Z7055 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z328,Z3848,Z328,Z328⟩,⟨(R u87 Z1177 87),(R Z4943 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2022,(R Z6097 u64 64),Z2022,Z2022⟩,⟨Z2734,(R Z7304 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z455,(R Z4156 u78 78),Z455,Z455⟩,⟨Z1343,(R Z5101 u78 78),Z1343,Z1343⟩,⟨Z2203,(R Z6652 u64 64),Z2203,Z2203⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7401 u28 28),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,(R Z7672 u64 64),(R u65 Z30 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4620,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5344 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2360 109),(R Z6928 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3670,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4829,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1886,Z5637,Z1886,Z1886⟩,⟨(R u113 Z2554 113),(R Z7176 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨(R u87 Z1193 87),Z4986,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,(R Z6246 u16 16),Z2054,Z2054⟩,⟨(R u56 Z2792 56),(R Z7327 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z495,Z4224,Z495,Z495⟩,⟨(R u91 Z1392 91),(R Z5160 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u107 Z2228 107),(R Z6754 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7434 u28 28),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R (R Z7696 u28 28) u64 64),(R u65 Z63 65)⟩,⟨Z773,Z4692,Z773,Z773⟩,⟨Z1775,(R Z5392 u84 84),Z1775,Z1775⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6970 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z255,Z3716,Z255,Z255⟩,⟨Z1078,Z4878,Z1078,Z1078⟩,⟨Z1943,Z5774,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z7217 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z381,Z4032,Z381,Z381⟩,⟨(R u56 Z1219 56),Z5036,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2076,(R Z6310 u28 28),Z2076,Z2076⟩,⟨(R u56 Z2850 56),(R (R Z7352 u16 16) u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4296 u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z5202 u84 84),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6789,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u126 (R u94 Z3204 94) 126),(R Z7488 u64 64),(R u126 (R u94 Z3204 94) 126),(R u126 (R u94 Z3204 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R (R Z7758 u28 28) u64 64),(R u65 Z126 65)⟩,⟨(R Z826 u78 78),(R (R Z4752 u78 78) u84 84),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1819 107),Z5472,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2506 113),(R (R Z7000 u28 28) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z286,Z3767,Z286,Z286⟩,⟨Z1128,(R Z4915 u78 78),Z1128,Z1128⟩,⟨Z1982,Z5823,Z1982,Z1982⟩,⟨Z2681,Z7285,Z2681,Z2681⟩⟩,⟨⟨Z397,Z4102,Z397,Z397⟩,⟨Z1307,(R (R Z5073 u78 78) u84 84),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6434,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,(R (R Z7382 u16 16) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4436,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u91 Z1604 91),Z5242,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2300 45),(R (R Z6847 u28 28) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3294 126),(R Z7577 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R Z7642 u64 64),(R u1 Z18 1)⟩,⟨Z616,Z4570,Z616,Z616⟩,⟨(R u94 Z1663 94),Z5302,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 Z2327 109),Z6913,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z178,Z3632,(R Z7842 u64 64),Z178⟩,⟨Z929,(R Z4784 u84 84),Z929,Z929⟩,⟨Z1870,Z5612,Z1870,Z1870⟩,⟨(R u49 Z2526 49),(R Z7063 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3860,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1181 87),Z4953,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2038,(R Z6170 u16 16),Z2038,Z2038⟩,⟨(R Z2759 u62 62),(R Z7308 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z470,(R Z4164 u78 78),Z470,Z470⟩,⟨Z1347,(R Z5121 u78 78),Z1347,Z1347⟩,⟨(R u43 Z2212 43),(R Z6705 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7411,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨Z35,Z3433,(R Z7677 u64 64),Z35⟩,⟨Z741,Z4645,Z741,Z741⟩,⟨Z1746,(R Z5351 u84 84),Z1746,Z1746⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6933,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3677,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z993,Z4837,Z993,Z993⟩,⟨Z1890,Z5753,Z1890,Z1890⟩,⟨(R u113 Z2558 113),(R Z7184 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z359,(R Z3978 u78 78),Z359,Z359⟩,⟨(R u87 Z1197 87),Z5014,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2058,(R Z6274 u16 16),Z2058,Z2058⟩,⟨(R u87 Z2828 87),(R (R Z7331 u16 16) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z505,Z4236,Z505,Z505⟩,⟨(R u91 Z1400 91),(R Z5167 u78 78),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2233 107),(R Z6764 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3143 109),(R Z7448 u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R Z7726 u64 64),(R u65 Z67 65)⟩,⟨Z808,Z4734,Z808,Z808⟩,⟨Z1779,(R Z5402 u84 84),Z1779,Z1779⟩,⟨Z2480,Z6978,Z2480,Z2480⟩⟩,⟨⟨Z263,Z3735,Z263,Z263⟩,⟨Z1098,Z4888,Z1098,Z1098⟩,⟨Z1956,Z5790,Z1956,Z1956⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7234,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z385,(R Z4052 u78 78),Z385,Z385⟩,⟨(R u87 Z1229 87),Z5046,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2082,Z6342,Z2082,Z2082⟩,⟨(R u56 Z2859 56),(R (R Z7357 u16 16) u28 28),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4341,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R u29 Z1491 29) u30 30),Z5212,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u43 Z2249 43),Z6801,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3234 u64 64),(R Z7526 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3553,(R (R Z7765 u28 28) u64 64),Z146⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z5476,Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R Z7021 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3810,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1132 94),Z4922,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1990,Z5842,Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R Z7291 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,⟨Z1327,(R (R Z5080 u78 78) u84 84),Z1327,Z1327⟩,⟨Z2155,(R Z6448 u64 64),Z2155,Z2155⟩,⟨(R u60 Z2960 60),(R (R Z7387 u16 16) u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z597,Z4452,Z597,Z597⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5270,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2309 45),Z6869,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3317,(R Z7593 u28 28),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R Z7647 u28 28),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4586,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u94 Z1667 94),(R Z5318 u84 84),(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R u45 Z2331 45),(R Z6918 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3639,(R Z7847 u64 64),(R Z188 u84 84)⟩,⟨(R Z933 u84 84),(R Z4793 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1876,Z5619,Z1876,Z1876⟩,⟨(R u49 Z2530 49),(R Z7127 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3864,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1185 87),Z4959,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2046,Z6182,Z2046,Z2046⟩,⟨(R u126 Z2777 126),(R Z7317 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z476,(R Z4172 u78 78),Z476,Z476⟩,⟨(R u94 Z1352 94),(R Z5149 u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u43 Z2218 43),Z6716,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7421,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,(R Z7681 u64 64),(R u1 Z39 1)⟩,⟨(R Z749 u16 16),Z4652,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,(R Z5376 u84 84),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6944,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1001,Z4862,Z1001,Z1001⟩,⟨(R u45 Z1905 45),Z5760,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2579 49),Z7189,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z369,Z3998,Z369,Z369⟩,⟨Z1201,Z5021,Z1201,Z1201⟩,⟨Z2062,(R Z6288 u16 16),Z2062,Z2062⟩,⟨(R u87 Z2832 87),(R Z7337 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z509,(R Z4255 u84 84),Z509,Z509⟩,⟨(R u91 Z1410 91),(R Z5177 u78 78),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2237 107),(R Z6773 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u94 Z3191 94) 126),Z7464,(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R (R Z7747 u28 28) u64 64),(R u65 Z71 65)⟩,⟨Z812,Z4741,Z812,Z812⟩,⟨Z1784,Z5433,Z1784,Z1784⟩,⟨Z2484,Z6988,Z2484,Z2484⟩⟩,⟨⟨Z270,Z3758,Z270,Z270⟩,⟨Z1105,(R Z4904 u78 78),Z1105,Z1105⟩,⟨Z1965,Z5797,Z1965,Z1965⟩,⟨(R u56 Z2647 56),(R Z7247 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z389,Z4081,Z389,Z389⟩,⟨Z1254,(R Z5060 u78 78),Z1254,Z1254⟩,⟨Z2090,(R Z6398 u64 64),Z2090,Z2090⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R (R Z7361 u16 16) u28 28) u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4351,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u126 (R u94 Z1563 94) 126),Z5216,(R u126 (R u94 Z1563 94) 126),(R u126 (R u94 Z1563 94) 126)⟩,⟨(R u107 Z2269 107),Z6824,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3239,(R Z7560 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z158,Z3570,(R Z7816 u64 64),Z158⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,Z5483,Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z7027,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3823,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1137,Z4929,Z1137,Z1137⟩,⟨Z1994,Z5978,Z1994,Z1994⟩,⟨(R u113 Z2713 113),(R Z7295 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z405,(R (R Z4126 u78 78) u84 84),Z405,Z405⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z5087 u78 78) u84 84),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2177,(R Z6494 u28 28),Z2177,Z2177⟩,⟨(R u126 Z2978 126),(R (R Z7391 u16 16) u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z604,Z4554,Z604,Z604⟩,⟨Z1625,Z5277,Z1625,Z1625⟩,⟨(R u109 Z2313 109),(R Z6873 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,(R Z7611 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,Z7662,(R u65 Z26 65)⟩,⟨(R (R Z665 u78 78) u93 93),Z4596,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5322 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2338 45),(R Z6924 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3654,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z959 u23 23),Z4804,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1882,Z5627,Z1882,Z1882⟩,⟨(R u113 Z2550 113),(R Z7169 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3880,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1189 87),Z4981,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2050,(R Z6236 u16 16),Z2050,Z2050⟩,⟨(R Z2783 u120 120),(R (R Z7322 u16 16) u28 28),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z484,(R Z4188 u78 78),Z484,Z484⟩,⟨(R u91 Z1388 91),(R Z5156 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2224 43),(R Z6732 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7429,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R Z7686 u64 64),(R u1 Z43 1)⟩,⟨Z758,Z4674,Z758,Z758⟩,⟨Z1770,(R Z5384 u84 84),Z1770,Z1770⟩,⟨(R Z2456 u64 64),(R Z6961 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨Z1042,Z4870,Z1042,Z1042⟩,⟨(R u109 Z1925 109),Z5767,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),Z7200,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4020,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1215,Z5028,Z1215,Z1215⟩,⟨(R u56 Z2066 56),Z6298,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2843 56),(R Z7341 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4280 u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1442 91),(R Z5193 u84 84),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u107 Z2241 107),Z6779,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u94 Z3199 94) 126),(R Z7478 u64 64),(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R (R Z7753 u28 28) u64 64),(R u1 Z100 1)⟩,⟨Z822,Z4745,Z822,Z822⟩,⟨(R u43 Z1801 43),Z5465,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2491 49),(R Z6995 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z276,Z3762,Z276,Z276⟩,⟨Z1114,(R Z4911 u78 78),Z1114,Z1114⟩,⟨Z1970,Z5810,Z1970,Z1970⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7271 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z393,Z4088,Z393,Z393⟩,⟨(R u91 Z1283 91),(R Z5066 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R Z2099 u120 120),(R Z6410 u28 28),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u113 Z2921 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4429,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1576 29),Z5238,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u107 Z2275 107),(R Z6838 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3261,Z7570,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z162,Z3613,Z7828,Z162⟩,⟨Z883,Z4771,Z883,Z883⟩,⟨Z1859,Z5493,Z1859,Z1859⟩,⟨(R u113 Z2518 113),(R Z7035 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z315,Z3830,Z315,Z315⟩,⟨(R u94 Z1141 94),Z4936,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2017,(R Z6028 u64 64),Z2017,Z2017⟩,⟨(R u113 Z2720 113),(R Z7300 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4150 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1338 94),(R Z5094 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2199,(R Z6562 u28 28),Z2199,Z2199⟩,⟨(R u126 Z2991 126),(R Z7395 u16 16),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z608,Z4560,Z608,Z608⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5284,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2317 109),(R Z6883 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3327,Z7625,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R Z7632 u64 64),(R u1 Z5 1)⟩,⟨Z613,Z4567,Z613,Z613⟩,⟨(R u94 Z1655 94),Z5293,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u109 Z2324 109),Z6904,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z172,Z3618,Z7837,Z172⟩,⟨Z906,Z4778,Z906,Z906⟩,⟨Z1866,Z5609,Z1866,Z1866⟩,⟨(R u49 Z2523 49),(R Z7056 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3854,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1178 87),(R Z4946 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2028,(R Z6098 u64 64),Z2028,Z2028⟩,⟨(R u56 Z2737 56),(R Z7305 u16 16),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z459,(R Z4158 u78 78),Z459,Z459⟩,⟨(R u94 Z1344 94),(R Z5117 u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2204,Z6666,Z2204,Z2204⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7405,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,Z7673,(R u65 Z31 65)⟩,⟨(R Z696 u30 30),Z4626,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1731,(R Z5345 u84 84),Z1731,Z1731⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6929 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u1 Z206 1),Z3672,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u91 Z982 91),Z4831,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1887,Z5638,Z1887,Z1887⟩,⟨(R u113 Z2555 113),(R (R Z7178 u16 16) u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨(R u87 Z1194 87),Z4990,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2055 56),(R Z6248 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2793 56),(R Z7328 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z499,Z4228,Z499,Z499⟩,⟨(R u91 Z1394 91),(R Z5164 u78 78),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2229 107),Z6758,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7443 u64 64),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R Z7711 u64 64),(R u65 Z64 65)⟩,⟨Z774,Z4706,Z774,Z774⟩,⟨Z1776,(R Z5396 u84 84),Z1776,Z1776⟩,⟨Z2477,(R Z6972 u28 28),Z2477,Z2477⟩⟩,⟨⟨Z258,Z3719,Z258,Z258⟩,⟨(R Z1093 u93 93),Z4882,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1950,Z5778,Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z7223,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z382,Z4046,Z382,Z382⟩,⟨(R u56 Z1220 56),Z5037,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2077,(R Z6312 u28 28),Z2077,Z2077⟩,⟨(R u56 Z2852 56),(R (R Z7354 u16 16) u28 28),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4330,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5203 u84 84),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u43 Z2246 43),(R Z6792 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3205 126),(R Z7502 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R Z7759 u28 28),(R u65 Z127 65)⟩,⟨(R Z827 u78 78),(R Z4753 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1827 107),Z5473,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2507 113),(R Z7015 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z289,Z3769,Z289,Z289⟩,⟨(R u94 Z1129 94),(R Z4916 u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1987,Z5827,Z1987,Z1987⟩,⟨(R u49 Z2682 49),(R Z7286 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z398,Z4104,Z398,Z398⟩,⟨Z1315,(R (R Z5075 u78 78) u84 84),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6438,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R Z7383 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z592,Z4442,Z592,Z592⟩,⟨(R u91 Z1605 91),Z5246,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2301 45),Z6857,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3300,(R Z7578 u28 28),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R Z7644 u28 28),(R u65 Z19 65)⟩,⟨Z617,Z4571,Z617,Z617⟩,⟨(R u94 Z1664 94),Z5306,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u109 Z2328 109),Z6915,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z180,Z3633,Z7843,Z180⟩,⟨(R Z930 u84 84),(R Z4786 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1873,Z5616,Z1873,Z1873⟩,⟨(R u49 Z2527 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z333,Z3861,Z333,Z333⟩,⟨(R u87 Z1182 87),Z4956,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2041,(R Z6172 u16 16),Z2041,Z2041⟩,⟨(R u126 Z2768 126),(R (R Z7310 u16 16) u28 28),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z471,(R Z4166 u78 78),Z471,Z471⟩,⟨Z1349,(R Z5122 u78 78),Z1349,Z1349⟩,⟨(R u43 Z2213 43),(R Z6706 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),(R Z7413 u28 28),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,Z7678,(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z4646,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1748,(R Z5373 u84 84),Z1748,Z1748⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6934,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z995,Z4859,Z995,Z995⟩,⟨(R u45 Z1892 45),Z5754,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2574,(R Z7185 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z360,(R Z3980 u78 78),Z360,Z360⟩,⟨(R u87 Z1198 87),Z5015,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u56 Z2059 56),(R Z6276 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u87 Z2829 87),(R Z7332 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z506 u78 78),Z4252,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1407 91),(R Z5171 u78 78),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u107 Z2234 107),(R Z6766 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3145 109),(R Z7449 u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R Z7729 u64 64),(R u65 Z68 65)⟩,⟨Z809,(R Z4735 u84 84),Z809,Z809⟩,⟨Z1780,(R Z5403 u84 84),Z1780,Z1780⟩,⟨Z2481,Z6980,Z2481,Z2481⟩⟩,⟨⟨Z264,Z3739,Z264,Z264⟩,⟨Z1099,Z4889,Z1099,Z1099⟩,⟨Z1959,Z5791,Z1959,Z1959⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7236,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z386,(R Z4060 u84 84),Z386,Z386⟩,⟨(R u87 Z1230 87),Z5050,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2084,(R Z6346 u64 64),Z2084,Z2084⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7358 u16 16) u28 28),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4344,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 Z1556 94),Z5213,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6805 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3235 u64 64),(R (R Z7530 u28 28) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z151,Z3555,(R (R Z7767 u28 28) u64 64),Z151⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z5480,Z1837,Z1837⟩,⟨(R u113 Z2511 113),Z7023,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z296,Z3813,Z296,Z296⟩,⟨Z1133,Z4924,Z1133,Z1133⟩,⟨Z1991,Z5856,Z1991,Z1991⟩,⟨(R u49 Z2700 49),(R Z7292 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,⟨(R (R Z1329 u28 28) u30 30),(R (R Z5081 u78 78) u84 84),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨Z2173,(R Z6454 u28 28),Z2173,Z2173⟩,⟨(R u60 Z2961 60),(R Z7388 u16 16),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z599,Z4465,Z599,Z599⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5271,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2310 45),Z6870,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3318,(R Z7595 u28 28),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R Z7648 u28 28),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4587,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1668,(R Z5319 u84 84),Z1668,Z1668⟩,⟨(R u45 Z2333 45),(R Z6919 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z189,Z3641,(R Z7850 u64 64),Z189⟩,⟨Z934,(R Z4794 u84 84),Z934,Z934⟩,⟨Z1877,Z5620,Z1877,Z1877⟩,⟨(R u49 Z2531 49),(R (R Z7136 u28 28) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3866,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1186 87),Z4960,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2047,(R Z6230 u64 64),Z2047,Z2047⟩,⟨(R u126 Z2778 126),(R (R Z7319 u16 16) u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z477,(R Z4185 u78 78),Z477,Z477⟩,⟨Z1353,(R Z5150 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2221 43),Z6725,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7422 u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,Z7682,(R u1 Z40 1)⟩,⟨Z751,Z4656,Z751,Z751⟩,⟨Z1756,(R Z5377 u84 84),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6945 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1002,Z4863,Z1002,Z1002⟩,⟨Z1913,Z5761,Z1913,Z1913⟩,⟨(R u49 Z2588 49),Z7190,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z372,Z4010,Z372,Z372⟩,⟨Z1212,Z5022,Z1212,Z1212⟩,⟨(R u56 Z2063 56),(R (R Z6289 u16 16) u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u87 Z2833 87),(R Z7338 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4256 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1411 91),(R Z5178 u78 78),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u107 Z2238 107),(R Z6774 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u94 Z3193 94) 126),(R Z7467 u64 64),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3496,(R Z7749 u28 28),Z87⟩,⟨Z813,Z4742,Z813,Z813⟩,⟨(R u43 Z1789 43),Z5438,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2485,(R Z6991 u64 64),Z2485,Z2485⟩⟩,⟨⟨Z271,Z3759,Z271,Z271⟩,⟨Z1107,(R (R Z4905 u78 78) u84 84),Z1107,Z1107⟩,⟨Z1966,Z5801,Z1966,Z1966⟩,⟨(R u60 Z2648 60),(R Z7253 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z390,Z4082,Z390,Z390⟩,⟨(R u29 Z1260 29),(R Z5063 u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2093,(R Z6400 u64 64),Z2093,Z2093⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7371 u16 16),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4352,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u94 (R (R Z1566 u78 78) u93 93) 94),Z5217,(R u94 (R (R Z1566 u78 78) u93 93) 94),(R u94 (R (R Z1566 u78 78) u93 93) 94)⟩,⟨(R u107 Z2270 107),(R Z6828 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3246,(R Z7563 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z159,Z3589,Z7818,Z159⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,Z5487,Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R Z7030 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3826,Z300,Z300⟩,⟨(R u94 Z1138 94),Z4930,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1995,Z6006,Z1995,Z1995⟩,⟨(R u113 Z2714 113),(R Z7296 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,(R (R Z4128 u78 78) u84 84),Z406,Z406⟩,⟨(R u94 Z1334 94),(R Z5089 u78 78),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨Z2178,Z6510,Z2178,Z2178⟩,⟨(R u126 Z2979 126),(R Z7392 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z605,Z4555,Z605,Z605⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5278,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2314 109),(R Z6877 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3322,Z7614,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,Z7663,(R u65 Z27 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4600,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5326 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2356 109),(R Z6925 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3656,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z960 u27 27),Z4808,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1883,Z5631,Z1883,Z1883⟩,⟨(R u113 Z2551 113),(R Z7171 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z3881,Z344,Z344⟩,⟨(R u87 Z1190 87),Z4982,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2051,(R Z6240 u16 16),Z2051,Z2051⟩,⟨Z2787,(R Z7324 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z485,Z4193,Z485,Z485⟩,⟨(R u91 Z1389 91),(R Z5157 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2225 43),Z6742,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7430,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R Z7687 u64 64),(R u1 Z44 1)⟩,⟨Z761,Z4675,Z761,Z761⟩,⟨Z1771,(R Z5385 u84 84),Z1771,Z1771⟩,⟨(R Z2457 u16 16),Z6964,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R Z1065 u23 23),Z4871,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1930 109),Z5768,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),(R Z7201 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4026,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1216 56),Z5030,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2067,Z6302,Z2067,Z2067⟩,⟨(R u56 Z2844 56),(R (R Z7342 u16 16) u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4284 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1445 91),(R Z5195 u84 84),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2242,Z6781,Z2242,Z2242⟩,⟨(R u126 (R u94 Z3200 94) 126),(R Z7482 u64 64),(R u126 (R u94 Z3200 94) 126),(R u126 (R u94 Z3200 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R Z7754 u28 28),(R u65 Z115 65)⟩,⟨Z823,Z4746,Z823,Z823⟩,⟨(R u43 Z1802 43),Z5466,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2493 49),(R Z6996 u28 28),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z277,Z3763,Z277,Z277⟩,⟨(R Z1121 u30 30),(R Z4912 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1976,Z5817,Z1976,Z1976⟩,⟨(R (R Z2678 u84 84) u124 124),Z7274,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z394,Z4092,Z394,Z394⟩,⟨(R u91 Z1284 91),(R Z5067 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R Z2100 u120 120),Z6422,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u113 Z2928 113),(R Z7377 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4430,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1582,Z5239,Z1582,Z1582⟩,⟨(R u107 Z2277 107),(R Z6842 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3262,Z7571,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z164,Z3614,(R Z7829 u64 64),Z164⟩,⟨Z894,Z4774,Z894,Z894⟩,⟨Z1861,Z5494,Z1861,Z1861⟩,⟨(R u113 Z2519 113),(R Z7036 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z318,Z3831,Z318,Z318⟩,⟨Z1144,(R Z4937 u84 84),Z1144,Z1144⟩,⟨Z2018,Z6032,Z2018,Z2018⟩,⟨(R u113 Z2725 113),(R Z7301 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4151 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1339 94),(R Z5095 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2200,(R (R Z6566 u28 28) u64 64),Z2200,Z2200⟩,⟨Z2992,(R (R Z7396 u16 16) u64 64),Z2992,Z2992⟩⟩,⟨⟨Z609,Z4562,Z609,Z609⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5286,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2319 109),(R Z6885 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,(R Z7626 u64 64),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,(R Z7633 u28 28),(R u1 Z7 1)⟩,⟨Z614,Z4568,Z614,Z614⟩,⟨Z1659,Z5297,Z1659,Z1659⟩,⟨(R u109 Z2325 109),Z6905,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z174,Z3619,(R Z7839 u64 64),Z174⟩,⟨Z907,Z4779,Z907,Z907⟩,⟨Z1867,Z5610,Z1867,Z1867⟩,⟨(R u49 Z2524 49),(R (R Z7058 u16 16) u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z330,Z3858,Z330,Z330⟩,⟨(R u87 Z1179 87),(R Z4947 u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2032,(R Z6100 u64 64),Z2032,Z2032⟩,⟨(R u56 Z2746 56),(R (R Z7306 u16 16) u64 64),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z465,(R Z4160 u78 78),Z465,Z465⟩,⟨(R u94 Z1345 94),(R Z5118 u78 78),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2205,(R Z6688 u64 64),Z2205,Z2205⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7406,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,Z7674,(R u65 Z32 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4628,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1742,(R Z5346 u84 84),Z1742,Z1742⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6930 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u1 Z207 1),Z3674,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z990,Z4832,Z990,Z990⟩,⟨Z1888,Z5642,Z1888,Z1888⟩,⟨(R u113 Z2556 113),(R Z7182 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,Z3886,Z356,Z356⟩,⟨(R u87 Z1195 87),Z5012,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2056,(R Z6262 u16 16),Z2056,Z2056⟩,⟨(R u56 Z2795 56),(R Z7329 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z500,Z4232,Z500,Z500⟩,⟨(R u91 Z1395 91),(R Z5165 u78 78),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2230 107),Z6760,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7445 u28 28),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,Z7714,(R u65 Z65 65)⟩,⟨Z775,Z4708,Z775,Z775⟩,⟨Z1777,(R Z5397 u84 84),Z1777,Z1777⟩,⟨Z2478,Z6975,Z2478,Z2478⟩⟩,⟨⟨Z261,Z3722,Z261,Z261⟩,⟨Z1095,Z4883,Z1095,Z1095⟩,⟨Z1953,Z5782,Z1953,Z1953⟩,⟨Z2626,(R Z7226 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z383,Z4048,Z383,Z383⟩,⟨(R u56 Z1221 56),Z5041,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2079,Z6326,Z2079,Z2079⟩,⟨(R u56 Z2853 56),(R (R Z7355 u16 16) u28 28),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4333,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z5207 u84 84),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u43 Z2247 43),Z6794,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3211,Z7507,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z139,Z3531,(R (R Z7762 u28 28) u64 64),Z139⟩,⟨Z828,(R Z4755 u78 78),Z828,Z828⟩,⟨(R u107 Z1828 107),Z5474,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2508 113),Z7016,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z292,Z3773,Z292,Z292⟩,⟨(R u94 Z1130 94),(R Z4920 u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1988,Z5831,Z1988,Z1988⟩,⟨(R u49 Z2687 49),Z7288,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z399,Z4117,Z399,Z399⟩,⟨Z1316,(R (R Z5078 u78 78) u84 84),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6442,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2949 60),(R Z7384 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z594,Z4444,Z594,Z594⟩,⟨(R u87 Z1606 87),Z5268,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2306 45),(R Z6862 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z3306 126),Z7584,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R Z7645 u28 28),(R u65 Z20 65)⟩,⟨Z618,Z4572,Z618,Z618⟩,⟨(R u94 Z1665 94),(R Z5314 u84 84),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨Z2329,(R Z6916 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z182,Z3635,Z7844,Z182⟩,⟨(R Z931 u84 84),(R Z4789 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1874,Z5617,Z1874,Z1874⟩,⟨(R u49 Z2528 49),(R Z7081 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3862,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1183 87),Z4957,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2043,Z6174,Z2043,Z2043⟩,⟨(R u126 Z2769 126),(R Z7315 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z472,(R Z4168 u78 78),Z472,Z472⟩,⟨(R u94 Z1350 94),(R Z5126 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u43 Z2214 43),(R Z6708 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7415,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3436,Z7679,(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4647,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1752,(R Z5374 u84 84),Z1752,Z1752⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6936 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z996,Z4860,Z996,Z996⟩,⟨(R u45 Z1899 45),Z5755,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2575,(R Z7186 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z365,Z3982,Z365,Z365⟩,⟨(R u87 Z1199 87),Z5016,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2060,(R Z6278 u16 16),Z2060,Z2060⟩,⟨Z2830,(R (R Z7333 u16 16) u28 28),Z2830,Z2830⟩⟩,⟨⟨(R Z507 u78 78),(R Z4253 u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1408 91),(R Z5172 u78 78),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u107 Z2235 107),(R Z6767 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3186 126),(R Z7451 u28 28),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R Z7732 u64 64),(R u65 Z69 65)⟩,⟨Z810,Z4736,Z810,Z810⟩,⟨Z1781,(R Z5407 u84 84),Z1781,Z1781⟩,⟨Z2482,(R Z6981 u64 64),Z2482,Z2482⟩⟩,⟨⟨Z267,Z3741,Z267,Z267⟩,⟨Z1101,Z4893,Z1101,Z1101⟩,⟨Z1962,Z5795,Z1962,Z1962⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7237 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z387,Z4069,Z387,Z387⟩,⟨(R u87 Z1235 87),(R (R Z5057 u78 78) u84 84),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2086,(R Z6348 u64 64),Z2086,Z2086⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7359 u16 16) u28 28),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4349,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u126 (R u94 Z1558 94) 126),Z5214,(R u126 (R u94 Z1558 94) 126),(R u126 (R u94 Z1558 94) 126)⟩,⟨(R u43 Z2251 43),Z6812,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3236 u64 64),Z7552,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z152,Z3560,(R (R Z7768 u28 28) u64 64),Z152⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1838,Z5481,Z1838,Z1838⟩,⟨(R u113 Z2512 113),Z7024,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3816,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1135 94),Z4927,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1992,Z5956,Z1992,Z1992⟩,⟨(R u113 Z2708 113),(R Z7293 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z403,(R Z4122 u78 78),Z403,Z403⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5082 u78 78) u84 84),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2175,(R Z6490 u64 64),Z2175,Z2175⟩,⟨(R u60 Z2962 60),(R Z7389 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z602,Z4468,Z602,Z602⟩,⟨(R u91 Z1617 91),Z5272,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2311 45),Z6871,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3319,(R (R Z7596 u28 28) u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R Z7650 u28 28),(R u65 Z24 65)⟩,⟨(R u109 Z657 109),Z4588,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1669,(R Z5320 u84 84),Z1669,Z1669⟩,⟨(R u45 Z2334 45),(R Z6920 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3652,(R Z7851 u64 64),(R Z190 u84 84)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z4798 u84 84),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1879,Z5624,Z1879,Z1879⟩,⟨(R u49 Z2532 49),(R Z7162 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z341,Z3868,Z341,Z341⟩,⟨(R u87 Z1187 87),Z4961,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2048,(R Z6232 u64 64),Z2048,Z2048⟩,⟨Z2779,(R Z7320 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z478,(R Z4186 u78 78),Z478,Z478⟩,⟨Z1357,(R Z5151 u78 78),Z1357,Z1357⟩,⟨(R u43 Z2222 43),Z6727,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7424 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z7683,(R u1 Z41 1)⟩,⟨Z752,Z4672,Z752,Z752⟩,⟨Z1768,(R Z5381 u84 84),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6955,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3688,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1005,Z4867,Z1005,Z1005⟩,⟨(R u109 Z1918 109),Z5762,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),(R Z7192 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4012,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1213,Z5023,Z1213,Z1213⟩,⟨Z2064,(R (R Z6290 u16 16) u64 64),Z2064,Z2064⟩,⟨(R Z2834 u120 120),(R Z7339 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4274 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1412 91),(R Z5182 u78 78),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u107 Z2239 107),(R Z6775 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3195 126),(R Z7473 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R Z7750 u28 28),(R u1 Z89 1)⟩,⟨Z820,Z4743,Z820,Z820⟩,⟨(R u43 Z1792 43),Z5442,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2486,(R Z6993 u28 28),Z2486,Z2486⟩⟩,⟨⟨Z272,Z3760,Z272,Z272⟩,⟨Z1108,(R Z4906 u78 78),Z1108,Z1108⟩,⟨Z1967,Z5802,Z1967,Z1967⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7255 u28 28),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z391,Z4083,Z391,Z391⟩,⟨(R u29 Z1261 29),(R Z5064 u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2096 u120 120),Z6402,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7372 u16 16),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z565,Z4365,Z565,Z565⟩,⟨Z1572,Z5221,Z1572,Z1572⟩,⟨(R u107 Z2272 107),Z6833,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3258,(R Z7566 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z160,Z3591,(R Z7822 u64 64),Z160⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4768 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,Z5488,Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z7032,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z304,Z3828,Z304,Z304⟩,⟨(R u94 Z1139 94),Z4931,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1996,Z6008,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R (R Z7297 u16 16) u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4138 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,(R Z5092 u78 78),Z1335,Z1335⟩,⟨Z2196,(R Z6530 u64 64),Z2196,Z2196⟩,⟨(R u126 Z2989 126),(R Z7393 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z606,Z4556,Z606,Z606⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5279,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2315 109),Z6879,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7617 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3394,(R Z7666 u64 64),(R u65 Z28 65)⟩,⟨(R Z693 u16 16),Z4604,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5342 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2357 109),(R Z6926 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3660,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z962 u23 23) u27 27),Z4812,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1884,Z5632,Z1884,Z1884⟩,⟨(R u113 Z2552 113),(R Z7173 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3882,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1191 87),Z4983,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u56 Z2052 56),(R Z6242 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2789 56),(R Z7325 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z488,Z4214,Z488,Z488⟩,⟨(R u91 Z1390 91),(R Z5158 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2226 107),(R Z6747 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3105,Z7432,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R Z7693 u28 28),(R u1 Z45 1)⟩,⟨Z764,Z4676,Z764,Z764⟩,⟨Z1772,(R Z5389 u84 84),Z1772,Z1772⟩,⟨(R (R Z2458 u16 16) u64 64),Z6967,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z249,Z3712,Z249,Z249⟩,⟨(R u87 Z1071 87),Z4875,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1931 109),Z5769,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R Z7214 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4028,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1217 56),Z5031,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2068 56),Z6304,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2846 56),(R (R Z7343 u16 16) u28 28),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4288 u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5198 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2243 43),Z6787,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u94 Z3202 94) 126),Z7484,(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R Z7755 u28 28),(R u65 Z117 65)⟩,⟨(R Z824 u78 78),Z4750,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1815 107),Z5467,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2495 49),(R Z6997 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z283,Z3764,Z283,Z283⟩,⟨(R u94 Z1123 94),(R Z4913 u78 78),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1979,Z5818,Z1979,Z1979⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7277 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z395,Z4096,Z395,Z395⟩,⟨(R u91 Z1296 91),(R Z5068 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R Z2101 u120 120),Z6426,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u113 Z2934 113),(R Z7378 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z589 u28 28),Z4431,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u29 Z1588 29),Z5240,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R Z2294 u124 124),(R Z6843 u28 28),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3263,Z7574,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z165,Z3615,Z7833,Z165⟩,⟨Z896,Z4775,Z896,Z896⟩,⟨Z1862,Z5498,Z1862,Z1862⟩,⟨(R u113 Z2520 113),(R Z7052 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3832,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1175 87),(R Z4939 u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2020,Z6050,Z2020,Z2020⟩,⟨(R u113 Z2726 113),(R Z7302 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4152 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1340 94),(R Z5096 u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2201,(R (R Z6568 u28 28) u64 64),Z2201,Z2201⟩,⟨(R Z2996 u124 124),(R (R Z7397 u16 16) u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z610,Z4564,Z610,Z610⟩,⟨(R u94 Z1652 94),Z5287,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2320 109),(R Z6900 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,Z7628,Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41724 ok41724)
