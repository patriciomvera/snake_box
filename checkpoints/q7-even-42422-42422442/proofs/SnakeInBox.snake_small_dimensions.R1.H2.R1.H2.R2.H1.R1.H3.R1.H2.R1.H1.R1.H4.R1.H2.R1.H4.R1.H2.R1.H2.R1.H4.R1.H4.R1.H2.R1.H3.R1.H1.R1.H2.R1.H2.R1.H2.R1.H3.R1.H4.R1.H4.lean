import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s38430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 8707691958588081111082) (lf 57349)) (node (lf 1044936279962468488) (lf 123158389555296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 42336097181701) (lf 954863184882860086) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892581) (lf 8707601867903835865096) (lf 1892581) (lf 1892581))) (node (node (lf 109962438189190) (lf 3490133) (lf 8560226102284798001212) (lf 109962438189190)) (node (lf 25841409253391) (lf 9371846796239801221150) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 1144019866925105216) (lf 15772246155) (lf 15772246155)) (node (lf 15638241449) (lf 7231790286609372577804) (lf 15638241449) (lf 15638241449))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8855392010868080934952) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223437) (lf 950360685840629772) (lf 6510223437) (lf 6510223437)) (node (lf 1144046262788374734) (lf 7674512145478718750734) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 303139) (lf 927848738104918074) (lf 303139) (lf 303139)) (node (lf 68723570860077) (lf 900822184887795758) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288981) (lf 950367285460631602) (lf 6510288981) (lf 6510288981)) (node (lf 1108019664322756792) (lf 8707800032884510294036) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1597579) (lf 3178801) (lf 8707800044979138199594) (lf 1597579)) (node (lf 1417261) (lf 9371702681051725103134) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 7822320309438543102010) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 6936777487219280986120) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167751181) (lf 3342691) (lf 9002947964452679057476) (lf 5167751181)) (node (lf 925737) (lf 7084324435803647606824) (lf 925737) (lf 925737)) (node (lf 130305886871693) (lf 927853681746493516) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 6272640659568023879692) (lf 16040943819) (lf 16040943819))) (node (node (lf 1261038683465875464) (lf 878301994438541356) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9076653868811560468630) (lf 94566321864748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898670284) (lf 950349691261059092) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194345) (lf 8560226076996030562318) (lf 16175194345) (lf 16175194345))) (node (node (lf 1026915284316102818) (lf 954868685058244672) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356211759) (lf 927851479636181038) (lf 35738356211759) (lf 35738356211759)) (node (lf 614427) (lf 1062972120223285308) (lf 614427) (lf 614427)) (node (lf 14020088513050138345532) (lf 9002776810074652622884) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221568645) (lf 3195197) (lf 9002866889763781591090) (lf 13221568645)) (node (lf 7315234829) (lf 918821190502826014) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874249) (lf 1008908579434659898) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 8707709954294892953608) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124955787) (lf 3424627) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094107699) (lf 6863008542915004121128) (lf 4094107699) (lf 4094107699)) (node (lf 1695823) (lf 1080977168588996686) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 7010564465713276665868) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12550660251) (lf 107214866432046) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399027) (lf 7600959372857044434988) (lf 34638710399027) (lf 34638710399027)) (node (lf 119311307415701) (lf 950357388916310052) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 6567806583544469602324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8486322021408760414342) (lf 1008916280780783688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96114251527134608856891438) (lf 1008922871206674478) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 9224371956932425629850) (lf 6272523563778688778248) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089201) (lf 8707709969688055742500) (lf 2089201) (lf 2089201)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 9002866893062316474424) (lf 10134610055)) (node (lf 1062952877763674276) (lf 7527109338470707314718) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668971721) (lf 918839885421969472) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 5460875833932270125068) (lf 15503777959) (lf 15503777959))) (node (node (lf 663565) (lf 3506559) (lf 663565) (lf 663565)) (node (lf 4093943829) (lf 9371810772940340330536) (lf 4093943829) (lf 4093943829)) (node (lf 8781650092566125265038) (lf 1004400582565707784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324303) (lf 8781496932788888633356) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 990895282450497676) (lf 878307492667850806) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911211163) (lf 1008900882853265452) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777875) (lf 1004407181648838694) (lf 1777875) (lf 1777875)) (node (lf 2023607) (lf 7010591491709087449108) (lf 2023607) (lf 2023607))) (node (node (lf 7046897705) (lf 1080977167783411779) (lf 7046897705) (lf 7046897705)) (node (lf 4362592313) (lf 7527136373262611120182) (lf 4362592313) (lf 4362592313)) (node (lf 1040479) (lf 6051198663690790535176) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 7231970444888118886438) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 7674692304856976687146) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622626) (lf 131949717749827) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681115943859833552900) (lf 1080963974449463350) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 6936723444023752441864) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3318163) (lf 8707908141265799938108) (lf 9597722763)) (node (lf 7583686701) (lf 8855364983772758523934) (lf 7583686701) (lf 7583686701)) (node (lf 59928551661581) (lf 9371873840927309676616) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 8781316788803793485836) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 450583) (lf 1080971123556745246) (lf 450583) (lf 450583)) (node (lf 135802102669479) (lf 9371954888128416448552) (lf 135802102669479) (lf 135802102669479)) (node (lf 7583965257) (lf 950373879980359692) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 7674593210272011567118) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351843) (lf 1080966172667043898) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 1008908577555300398) (lf 8389107757) (lf 8389107757)) (node (lf 794713) (lf 1004407182856798264) (lf 794713) (lf 794713)) (node (lf 8523833403) (lf 9003056024455457079316) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 6936804531906789441586) (lf 1409359877)) (node (lf 7315234859) (lf 7379472335485979164702) (lf 7315234859) (lf 7315234859)) (node (lf 4899528711) (lf 9371846811632964010042) (lf 4899528711) (lf 4899528711)) (node (lf 7852630117) (lf 6936804508817045258248) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 3309929) (lf 9003056057440805912656) (lf 112711552835723)) (node (lf 3959873587) (lf 9371720700947792756776) (lf 3959873587) (lf 3959873587)) (node (lf 121510062301325) (lf 9371900864724097204300) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023324234301610) (lf 8707610877302113878028) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1261056277933637640) (lf 864785690951942188) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362543159) (lf 7527091331768779194412) (lf 4362543159) (lf 4362543159)) (node (lf 942163) (lf 950362885400789012) (lf 942163) (lf 942163)) (node (lf 132507057856721) (lf 6567779561946705330196) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1368103) (lf 1080969471201902627) (lf 1368103) (lf 1368103)) (node (lf 69823350956079) (lf 109959484866606) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810635) (lf 1062965523690389572) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529118) (lf 7674647265562168016932) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 8781695112063214223410) (lf 11074183301)) (node (lf 59927477723149) (lf 1080950779504082974) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455614661) (lf 1144016568390221882) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041038983332) (lf 7674701293364533772296) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113259295359110) (lf 3219847) (lf 113259295359110) (lf 113259295359110)) (node (lf 4094058533) (lf 9371765736944066543656) (lf 4094058533) (lf 4094058533)) (node (lf 100949364644900102929432590) (lf 9371954912317672259668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 8707664920497642422284) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269901) (lf 113262784528430) (lf 1269901) (lf 1269901)) (node (lf 94902964506261946789871642) (lf 9371846803936382615596) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9003002018649834406084) (lf 1004406082002976804) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566565) (lf 7231889370199221420052) (lf 8389566565) (lf 8389566565))) (node (node (lf 22542605918217) (lf 1144024269602144328) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866551) (lf 1080987063388209198) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389402717) (lf 7010393326728413020168) (lf 8389402717) (lf 8389402717)) (node (lf 1974465) (lf 9002866882067200196644) (lf 1974465) (lf 1974465)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 8707908139066776682552) (lf 13356032135)) (node (lf 1062952877763625100) (lf 837756400431480862) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7969930299079227113608) (lf 8855365002464456196160) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960349040680) (lf 6936615359831718608908) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950966112292) (lf 900812292772921384) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 53331750412365) (lf 1004406080123928584) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834670) (lf 9002866868873060663308) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10551960982613777399822) (lf 1008913531129298998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7010609527555859234970) (lf 1144008871808827436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777815) (lf 950360687853895722) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 9002839851673342902292) (lf 17114783927) (lf 17114783927))) (node (node (lf 128104447402149) (lf 1008922875703066708) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575613) (lf 8855301946572114755638) (lf 12953575613) (lf 12953575613)) (node (lf 2089183) (lf 6789068426640514777096) (lf 2089183) (lf 2089183)) (node (lf 3293453) (lf 8781496947082539794470) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 9002857878166480322602) (lf 1335429)) (node (lf 129205167038635) (lf 139648916504700) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111478853765) (lf 7527136375461634375738) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 6567806576947399835656) (lf 1892515) (lf 1892515))) (node (node (lf 10403045515) (lf 3473761) (lf 9003074060844199149628) (lf 10403045515)) (node (lf 7583834159) (lf 9371900839435329765406) (lf 7583834159) (lf 7583834159)) (node (lf 100344827939109294114947084) (lf 8855446071655795523656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546503) (lf 1144021518340046878) (lf 10671546503) (lf 10671546503)) (node (lf 135801968418983) (lf 819749693805674540) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178595533) (lf 950340894765252622) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211025) (lf 7674674275065304383502) (lf 7584211025) (lf 7584211025))) (node (node (lf 1351717) (lf 1144016570873266234) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 900825483422728238) (lf 12685107373) (lf 12685107373)) (node (lf 1777877) (lf 1071972722139840568) (lf 1777877) (lf 1777877)) (node (lf 16846315707) (lf 6789149506826970382372) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 9002839868166017318962) (lf 2483134469)) (node (lf 33538124898317) (lf 8264916051025648255006) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503843527) (lf 8265069188806141919290) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 8560117987306438590472) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758734477) (lf 3244397) (lf 9003074085033454960744) (lf 13758734477)) (node (lf 102816619585683) (lf 900812289283047464) (lf 102816619585683) (lf 102816619585683)) (node (lf 130305886822541) (lf 9372026965513663807564) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 7010528436916257636364) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080595979) (lf 1080958476085461027) (lf 2080595979) (lf 2080595979)) (node (lf 466985) (lf 7379562415175108132908) (lf 466985) (lf 466985)) (node (lf 1728659) (lf 950373880517230612) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 7231862348601457147924) (lf 1990771) (lf 1990771))) (node (node (lf 88859811084653856798556166) (lf 105561438289955) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705591) (lf 1008918473160097838) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 1098994321514725456) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 7010591500505180471332) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3547567) (lf 7674692312553558081592) (lf 1105927)) (node (lf 103915460059277) (lf 7084369466302363254814) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912455614601) (lf 8265042170506912530496) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 7674728314962298044424) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739465) (lf 3441021) (lf 1006739465) (lf 1006739465)) (node (lf 7852154917) (lf 9371783751342576058408) (lf 7852154917) (lf 7852154917)) (node (lf 114912858267791) (lf 1080987064193646688) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152620) (lf 7674674273965792755724) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1548437) (lf 131952334995502) (lf 1548437) (lf 1548437)) (node (lf 105016045559979) (lf 8855364991469339918380) (lf 105016045559979) (lf 105016045559979)) (node (lf 729159) (lf 1062965521542905892) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 9002776801278559600660) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7046766631) (lf 1080976068271767619) (lf 7046766631) (lf 7046766631)) (node (lf 1144019871287689398) (lf 1144046255204073518) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305045) (lf 9002641686692668473352) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 9003056033251550101540) (lf 3187075) (lf 3187075)))) (node (node (node (lf 335881) (lf 3359055) (lf 7674701321951836094524) (lf 335881)) (node (lf 7449468971) (lf 7600923336363444011038) (lf 7449468971) (lf 7449468971)) (node (lf 8560262142083443753096) (lf 8855392024062220468288) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145191) (lf 9002650696090946486284) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 837759151492251678) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 8855355982071061905448) (lf 34638441930791) (lf 34638441930791)) (node (lf 62127843434569) (lf 1044957718224109576) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 8707800028486463782924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12819095703) (lf 107214598537270) (lf 12819095703) (lf 12819095703)) (node (lf 9224218816401005428890) (lf 918834384642424878) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827015) (lf 950367284923760682) (lf 1827015) (lf 1827015)) (node (lf 2023609) (lf 8707709960891962720276) (lf 2023609) (lf 2023609))) (node (node (lf 101716168319113) (lf 1080980471888609364) (lf 101716168319113) (lf 101716168319113)) (node (lf 1581241) (lf 9371846809433940754486) (lf 1581241) (lf 1581241)) (node (lf 12986944728738600517712) (lf 8707529810309797806088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408153) (lf 6789203553321033809962) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 7674728333653995716650) (lf 1335431)) (node (lf 1053944578930204834) (lf 6715371534432717832222) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8412670172896167502018) (lf 8855301948771138011194) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 7674611221371986198536) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3162467) (lf 8560226103384309628990) (lf 13624500363)) (node (lf 532525) (lf 1080950780309930014) (lf 532525) (lf 532525)) (node (lf 130306155323595) (lf 9372026963314640552008) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 7674584201973245181964) (lf 16846266603) (lf 16846266603))) (node (node (lf 3825393685) (lf 1008898686447255592) (lf 3825393685) (lf 3825393685)) (node (lf 9076653869361651925158) (lf 927836086473179180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178579145) (lf 950373880114577422) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584161873) (lf 8707709957593427836942) (lf 7584161873) (lf 7584161873))) (node (node (lf 95119098552453) (lf 918839888039215168) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356244535) (lf 1008911876090232878) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 1004417078730031164) (lf 761931) (lf 761931)) (node (lf 68727329366077) (lf 6789167521225479897124) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 9002857882564526833714) (lf 4630814725)) (node (lf 3020201997) (lf 819741997224280094) (lf 3020201997) (lf 3020201997)) (node (lf 1646665) (lf 8855392020763685584954) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 7010609499510527197192) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301854223) (lf 3211631) (lf 5301854223) (lf 5301854223)) (node (lf 1089973376620322978) (lf 1008898681950552104) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8707800064226900869260) (lf 9371900865823608832078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630956) (lf 8707628891700623392780) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269899) (lf 1144021519279570988) (lf 1269899) (lf 1269899)) (node (lf 12416639145) (lf 8265006130714777223212) (lf 12416639145) (lf 12416639145)) (node (lf 102762089264516544363790356) (lf 950350791846445092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 8781388850795878055956) (lf 16443662515) (lf 16443662515))) (node (node (lf 127005875298439) (lf 1144019869408149568) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638307647519) (lf 954876376337989678) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728667) (lf 1099008065611399276) (lf 1728667) (lf 1728667)) (node (lf 17114783935) (lf 9002839860469435924516) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 7231979461982978293816) (lf 9597689991)) (node (lf 130304812884133) (lf 819742001921966110) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 7600977398250670227520) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 8781587002582412951560) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435940873) (lf 3383707) (lf 5435940873) (lf 5435940873)) (node (lf 7852236857) (lf 7822284270745919422504) (lf 7852236857) (lf 7852236857)) (node (lf 131405532684431) (lf 1004384089891045384) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 7231970430594467725324) (lf 1957999) (lf 1957999))) (node (node (lf 1810621) (lf 139651063988270) (lf 1810621) (lf 1810621)) (node (lf 103916399583387) (lf 8855392013067104190508) (lf 103916399583387) (lf 103916399583387)) (node (lf 974919) (lf 950352991003951142) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 7674647256766074994708) (lf 8523800631) (lf 8523800631))) (node (node (lf 7046766629) (lf 1144026468625399884) (lf 7046766629) (lf 7046766629)) (node (lf 1144019321196298398) (lf 8264979114614571089974) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810645) (lf 7010402333927667777544) (lf 1810645) (lf 1810645)) (node (lf 3260675) (lf 8707628905994274553894) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92368171745412) (lf 3375445) (lf 7674728343549600366652) (lf 92368171745412)) (node (lf 4228243471) (lf 864777998195752990) (lf 4228243471) (lf 4228243471)) (node (lf 15772262603) (lf 1008911877969543232) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 6567707499954620760076) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 696341) (lf 900827138461597726) (lf 696341) (lf 696341)) (node (lf 105015777091763) (lf 8855364989270316662824) (lf 105015777091763) (lf 105015777091763)) (node (lf 7583965263) (lf 1004392886252634124) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452495) (lf 8781713105571002810380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1581215) (lf 864793387533336634) (lf 1581215) (lf 1581215)) (node (lf 35738222026797) (lf 1080963973643681838) (lf 35738222026797) (lf 35738222026797)) (node (lf 1630359) (lf 1071972721200316458) (lf 1630359) (lf 1630359)) (node (lf 16443580601) (lf 8781505944386189901844) (lf 16443580601) (lf 16443580601))) (node (node (lf 828755251310133384) (lf 1144030866671910996) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630403) (lf 927841587118587958) (lf 1630403) (lf 1630403)) (node (lf 1843409) (lf 6789140484234552836104) (lf 1843409) (lf 1843409)) (node (lf 3359007) (lf 6936804527508742930474) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 9002839863767970807850) (lf 90119)) (node (lf 1044936279962452104) (lf 1144037461594194016) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 55531042054213) (lf 8855446061760190873654) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925349) (lf 9002749773083725561864) (lf 1925349) (lf 1925349))) (node (node (lf 109962438189188) (lf 3539285) (lf 8707800054874742849596) (lf 109962438189188)) (node (lf 61026049810471) (lf 7822338308443889827870) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634004080183119200394) (lf 8265060189303468556360) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 7674512144379207122956) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 188435) (lf 1080950779503992862) (lf 188435) (lf 188435)) (node (lf 105015777091735) (lf 954855488301465640) (lf 105015777091735) (lf 105015777091735)) (node (lf 7583965261) (lf 950362884863918092) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788341966) (lf 6936714440123032567822) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 319523) (lf 954865386523361338) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 918836583665713198) (lf 4362575917) (lf 4362575917)) (node (lf 5973385289) (lf 950373882530496562) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 9002947938064399990804) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3211569) (lf 8707908131370195288106) (lf 1597587)) (node (lf 3020251173) (lf 774706000413687838) (lf 3020251173) (lf 3020251173)) (node (lf 1630279) (lf 8265042167208377647162) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 7674647250169005228040) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 9003074065242245660740) (lf 9887797121270128132100)) (node (lf 925761) (lf 8264916056523206393896) (lf 925761) (lf 925761)) (node (lf 130306155323589) (lf 8265096220299510841420) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 6936723446222775697420) (lf 16040943787) (lf 16040943787))) (node (node (lf 1261056275651919880) (lf 878304193461829676) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1515577) (lf 1144008871808188460) (lf 1515577) (lf 1515577)) (node (lf 1080987069898670280) (lf 950350790772703252) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 8707800029585975410702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8412490009117514285188) (lf 954870336271843392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211743) (lf 954873077803057198) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 1098994320172548156) (lf 1007643) (lf 1007643)) (node (lf 114852565098911132447113276) (lf 6789203550022498926628) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3162431) (lf 8707746006181656166450) (lf 10000375941)) (node (lf 33538124849165) (lf 927828389891784734) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135164195684672269221896) (lf 9371954898024021098554) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 8781496930589865377800) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124955783) (lf 3252619) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825623077) (lf 7084369471799921393704) (lf 3825623077) (lf 3825623077)) (node (lf 100949364644900102929465414) (lf 9372026966613175435342) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 7231925394598193938444) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12550627475) (lf 107215269134382) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399019) (lf 7822320301741961707564) (lf 34638710399019) (lf 34638710399019)) (node (lf 134704738771093) (lf 950360687451242532) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 6789167512429386874900) (lf 2007157) (lf 2007157))) (node (node (lf 1035927981061849222) (lf 1080973869248479267) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691405495) (lf 1080980466318344238) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810525) (lf 6567671468958578475016) (lf 1810525) (lf 1810525)) (node (lf 2089185) (lf 8781496945983028166692) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 8560226100085774745656) (lf 11208351879)) (node (lf 1062944631225090188) (lf 7822257243650597011486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311039013001) (lf 9371864829330008408128) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 6051171644292049518604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 663561) (lf 3539327) (lf 663561) (lf 663561)) (node (lf 7852236837) (lf 7527172394363048755240) (lf 7852236837) (lf 7852236837)) (node (lf 8781650092016033906830) (lf 950360685572194312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324271) (lf 9002857861673805905932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302559) (lf 900827140072210486) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 9371954890327439704108) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827033) (lf 1062965521677123622) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 7231952420594004721684) (lf 17114783987) (lf 17114783987))) (node (node (lf 7046766601) (lf 1080977173353726030) (lf 7046766601) (lf 7046766601)) (node (lf 4362575929) (lf 7600923349557583544374) (lf 4362575929) (lf 4362575929)) (node (lf 778271) (lf 6124985639985762959368) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 7674692302657953431590) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 8560136020396645777450) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 131954482577520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747322053) (lf 9372026953419035902006) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 7010510420318724866056) (lf 1925351) (lf 1925351))) (node (node (lf 10403029131) (lf 3375457) (lf 8781695117560772362300) (lf 10403029131)) (node (lf 4362461225) (lf 8265096195010743402526) (lf 4362461225) (lf 4362461225)) (node (lf 100344827939109294114947140) (lf 8265096218100487585864) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 9002677717688710758412) (lf 15638012073) (lf 15638012073))) (node (node (lf 3691241495) (lf 89620801880094) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 1080956277868068904) (lf 105015642841255) (lf 105015642841255)) (node (lf 7584096337) (lf 1062965519932293132) (lf 7584096337) (lf 7584096337)) (node (lf 7584211053) (lf 6936741461720796839950) (lf 7584211053) (lf 7584211053))) (node (node (lf 1368227) (lf 1080971125435793466) (lf 1368227) (lf 1368227)) (node (lf 11658900736126696767532) (lf 1080966172666970158) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 729161) (lf 1044951124375568440) (lf 729161) (lf 729161)) (node (lf 17114816755) (lf 8781713109969049321492) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 7010591508201761865778) (lf 2483101701)) (node (lf 33538124898341) (lf 7527046288075924013086) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 7600977394952135344186) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 7010591485112017682440) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988677) (lf 3342697) (lf 8781713142954398154832) (lf 11610988677)) (node (lf 7717969971) (lf 819747494782418984) (lf 7717969971) (lf 7717969971)) (node (lf 130306155323533) (lf 8855446073854818779212) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 6567806579146423091212) (lf 1941613) (lf 1941613))) (node (node (lf 1261056277933621256) (lf 878307491996762156) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 3825655849) (lf 9371765739143089799212) (lf 3825655849) (lf 3825655849)) (node (lf 1745107) (lf 1004406080929234964) (lf 1745107) (lf 1745107)) (node (lf 16175177937) (lf 6789140490831622602772) (lf 16175177937) (lf 16175177937))) (node (node (lf 30239724216359) (lf 1080969474624847936) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956063) (lf 1144024264971190318) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 1098994320709419076) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 8707664933691781955620) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 8781713126461723738162) (lf 13221666949)) (node (lf 103915460059301) (lf 86869740470302) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147973) (lf 7527172407557188288576) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 8560145008904202862600) (lf 1892455) (lf 1892455))) (node (node (lf 113260302033034) (lf 3375485) (lf 113260302033034) (lf 113260302033034)) (node (lf 4094058517) (lf 7084387486198430908456) (lf 4094058517) (lf 4094058517)) (node (lf 100949364644899552838074382) (lf 1080980467123880020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 9002812825677532119052) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1548443) (lf 116561319460910) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550665770) (lf 918828890305691692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8117540287063797563540) (lf 1004407181514620964) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566549) (lf 7674611227969055965204) (lf 8389566549) (lf 8389566549))) (node (node (lf 57727112241189) (lf 927853686511222860) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551866527) (lf 123153624596526) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820749) (lf 7674476113383164837896) (lf 6241820749) (lf 6241820749)) (node (lf 1843393) (lf 8707800041680603316260) (lf 1843393) (lf 1843393)))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 8781695115361749106744) (lf 7305658333200028598407)) (node (lf 3154468903) (lf 9371783745845017919518) (lf 3154468903) (lf 3154468903)) (node (lf 8560226109437932765320) (lf 927847084676726848) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807456308923179341512744) (lf 7010402336126691033100) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950966112276) (lf 9371846801737359360040) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 62127843434573) (lf 950373879711924232) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 7674728317161321299980) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551960982613777367054) (lf 1080963977066709046) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150620029098) (lf 837769590141796398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728711) (lf 950362886877184042) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 7010609506107596963860) (lf 16577781943) (lf 16577781943))) (node (node (lf 101716168335497) (lf 1008922877850550356) (lf 101716168335497) (lf 101716168335497)) (node (lf 1581247) (lf 864791192335286326) (lf 1581247) (lf 1581247)) (node (lf 1826975) (lf 7010429355525432049672) (lf 1826975) (lf 1826975)) (node (lf 3293455) (lf 9002947947960004640806) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 7674701312056231444522) (lf 1597573)) (node (lf 129204227498123) (lf 139651063988348) (lf 129204227498123) (lf 129204227498123)) (node (lf 125907571875973) (lf 7600923351756606799930) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990891) (lf 6789167505832317108232) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3490145) (lf 7674728344649111994430) (lf 11476787339)) (node (lf 925743) (lf 8855446048566051340318) (lf 925743) (lf 925743)) (node (lf 100344827939107644646129676) (lf 1008916276016054344) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742763) (lf 6936714439023520940044) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282224791) (lf 878304193193394216) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 837764092583591980) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085573321) (lf 950352989393338382) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 7231970431693979353102) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3020234789) (lf 1144021520219095098) (lf 3020234789) (lf 3020234789)) (node (lf 12953559213) (lf 918839882200645678) (lf 12953559213) (lf 12953559213)) (node (lf 15101272265) (lf 1098994319904112696) (lf 15101272265) (lf 15101272265)) (node (lf 16846250171) (lf 6936723459416915230756) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 7010609522600271380530) (lf 4630618117)) (node (lf 59927477723179) (lf 8855211861385427648542) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165191) (lf 8855364999165921312826) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 8707691939896383438856) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891447050372) (lf 3309933) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133603213631667) (lf 918826688060964904) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306960629901) (lf 1144026463994871884) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 7231889365801174908940) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3959676955) (lf 1080958476085649452) (lf 3959676955) (lf 3959676955)) (node (lf 4362543145) (lf 7527136367765052981292) (lf 4362543145) (lf 4362543145)) (node (lf 1744981) (lf 1044957719029415956) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 7674584206371291693076) (lf 7852679219) (lf 7852679219))) (node (node (lf 88859811120682653817520134) (lf 105564056027200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576082975) (lf 1080976068271767598) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826971) (lf 1062977069569114216) (lf 1826971) (lf 1826971)) (node (lf 17114816759) (lf 7674674287159932289060) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 8560136028093227171896) (lf 1006706695)) (node (lf 130304812884139) (lf 7379517371482252951582) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595147913) (lf 8855337980866691924032) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 9002893888271801679880) (lf 16040927463) (lf 16040927463))) (node (node (lf 122893) (lf 3506557) (lf 122893) (lf 122893)) (node (lf 7852154901) (lf 7379562412976084877352) (lf 7852154901) (lf 7852154901)) (node (lf 131405666967695) (lf 9372026976508780085344) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218401956012) (lf 8707691942095406694412) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1810581) (lf 131954482479150) (lf 1810581) (lf 1810581)) (node (lf 103916399648939) (lf 927836089560449068) (lf 103916399648939) (lf 103916399648939)) (node (lf 974937) (lf 1062972118612672548) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 6789203541226405904404) (lf 2023543) (lf 2023543))) (node (node (lf 57727112241161) (lf 1080976073842098252) (lf 57727112241161) (lf 57727112241161)) (node (lf 9371810785588751548574) (lf 139646433460270) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101305037) (lf 6567680476157833232392) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 8781713118765142343716) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598025) (lf 3440975) (lf 8560145037491505184828) (lf 598025)) (node (lf 4228243495) (lf 7822284265248361283614) (lf 4228243495) (lf 4228243495)) (node (lf 1663051) (lf 954868682440998976) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 6051198665889813790732) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5704425491) (lf 878304192522305566) (lf 5704425491) (lf 5704425491)) (node (lf 34638307680295) (lf 918826691282436136) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436465225) (lf 1098994316682887176) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 8781587004781436207116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12819095695) (lf 1144021519950659638) (lf 12819095695) (lf 12819095695)) (node (lf 9224227823600260169882) (lf 927841584031383598) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023647) (lf 950373881993625642) (lf 2023647) (lf 2023647)) (node (lf 2007273) (lf 9002857866071852417044) (lf 2007273) (lf 2007273))) (node (node (lf 128105521160357) (lf 116559172304980) (lf 128105521160357) (lf 128105521160357)) (node (lf 1597507) (lf 8855355989767643299894) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 9002677715489687502856) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424537) (lf 6936777505910978658346) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 8707746001783609655338) (lf 1597575)) (node (lf 1053936882281627786) (lf 7084306415907579953182) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7822338331541218279556) (lf 864793391358541882) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 8707628889501600137224) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 8707800055974254477374) (lf 7453250302387237781643)) (node (lf 925741) (lf 9372026940224896368670) (lf 925741) (lf 925741)) (node (lf 114912724082829) (lf 1144024264971616328) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 8560027917512914272268) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825393673) (lf 1144021519011135528) (lf 3825393673) (lf 3825393673)) (node (lf 9076653869361651925142) (lf 954857684640055340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353741) (lf 1004417075643023374) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 8781496933888400261134) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125905692598437) (lf 918841539252813888) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244527) (lf 1080969471201902638) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007709) (lf 1044951124644003900) (lf 1007709) (lf 1007709)) (node (lf 14020088513050675347548) (lf 6936741473815424745508) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 7674701316454277955634) (lf 9463472261)) (node (lf 7315234853) (lf 837756396002197534) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874309) (lf 954865383906115642) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 7231970428395444469768) (lf 15638241445) (lf 15638241445))) (node (node (lf 5301985295) (lf 3244399) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 1080956277062221864) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8707854109071898132620) (lf 8855446074954330406990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 9002776796880513089548) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1532059) (lf 100066497314862) (lf 1532059) (lf 1532059)) (node (lf 12953526441) (lf 8855301941074556616748) (lf 12953526441) (lf 12953526441)) (node (lf 102762974726248130400632852) (lf 1004393987374891044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846348531) (lf 9002749779680795328532) (lf 16846348531) (lf 16846348531))) (node (node (lf 819747502366670982) (lf 1144021520621748288) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216672815) (lf 1008919572671741998) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 5239505895649074839560) (lf 2056395) (lf 2056395)) (node (lf 17114718399) (lf 7010609514903689986084) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 7674701319752812838968) (lf 10134560903)) (node (lf 130303739076749) (lf 9371765731446508404766) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 7822338327135587500096) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 9002947931467330224136) (lf 16577847527) (lf 16577847527))) (node (node (lf 663567) (lf 3408255) (lf 663567) (lf 663567)) (node (lf 3825508373) (lf 8265006128515753967656) (lf 3825508373) (lf 3825508373)) (node (lf 8781650092566125297862) (lf 950349690455752712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 7674692288364302270476) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12684796045) (lf 837769597188259894) (lf 12684796045) (lf 12684796045)) (node (lf 138001394393259) (lf 954857687324721196) (lf 138001394393259) (lf 138001394393259)) (node (lf 581655) (lf 1004403883113906214) (lf 581655) (lf 581655)) (node (lf 2023667) (lf 8707664924895688933396) (lf 2023667) (lf 2023667))) (node (node (lf 57728185999397) (lf 954876383787122766) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 837769594571014198) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 7674485120582419595272) (lf 1810637) (lf 1810637)) (node (lf 3285391) (lf 9002776811174164250662) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109960357789828) (lf 3391829) (lf 8560172059089269456956) (lf 109960357789828)) (node (lf 7449600047) (lf 9371810767442782191646) (lf 7449600047) (lf 7449600047)) (node (lf 13758980235) (lf 9371954901322555981888) (lf 13758980235) (lf 13758980235)) (node (lf 16175145189) (lf 6789068428839538032652) (lf 16175145189) (lf 16175145189))) (node (node (lf 14295408787) (lf 918841536971112478) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 927833890537193512) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395977) (lf 950352989259120652) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 9003074034455920082956) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1843359) (lf 878307492936286266) (lf 1843359) (lf 1843359)) (node (lf 68723839311931) (lf 100063880069166) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023575) (lf 1098994318964588586) (lf 2023575) (lf 2023575)) (node (lf 1908953) (lf 9002866873271107174420) (lf 1908953) (lf 1908953))) (node (node (lf 1044936279962468516) (lf 1080987066810892384) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663171) (lf 9371873831031705026614) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 6936714436824497684488) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 7010591503803715354666) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548871) (lf 3178789) (lf 7010609518202224869418) (lf 548871)) (node (lf 1400875) (lf 1144037463741677664) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 1008906380411404342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 6272640657369000624136) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3359063) (lf 8781587031169715273788) (lf 2885787659)) (node (lf 61026049777679) (lf 8855355976573503766558) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 8855355999663247949896) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 8559955859918876213260) (lf 16175145161) (lf 16175145161))) (node (node (lf 253975) (lf 1080953531370700830) (lf 253975) (lf 253975)) (node (lf 135802505339063) (lf 8855446054063609479208) (lf 135802505339063) (lf 135802505339063)) (node (lf 62128917192777) (lf 1004406080392364044) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 7674584203072756809742) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 352291) (lf 1008913531397734458) (lf 352291) (lf 352291)) (node (lf 8389140541) (lf 927843783054671918) (lf 8389140541) (lf 8389140541)) (node (lf 729173) (lf 1062965522482430002) (lf 729173) (lf 729173)) (node (lf 8523849851) (lf 8707908119275567382548) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 9003074050948594499626) (lf 7158066364012550996100)) (node (lf 4094009387) (lf 6715389548831227346974) (lf 4094009387) (lf 4094009387)) (node (lf 5302198343) (lf 8855337977568157040698) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 8707664918298619166728) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988683) (lf 3211625) (lf 8707908152260916215888) (lf 11610988683)) (node (lf 11216124835161132335144) (lf 8855211866882985787432) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 114912724033677) (lf 8855392030659290234956) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 7674593209172499939340) (lf 16846250155) (lf 16846250155))) (node (node (lf 1261056277933637652) (lf 864785690750451747) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362543159) (lf 6863008545114027376684) (lf 4362543159) (lf 4362543159)) (node (lf 1080987069898653896) (lf 950352989795991572) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194321) (lf 8781587005880947834894) (lf 16175194321) (lf 16175194321))) (node (node (lf 1026913085091496068) (lf 1008911880586788928) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823350956087) (lf 1008916274136809518) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827037) (lf 1071979319612260414) (lf 1827037) (lf 1827037)) (node (lf 14020088509751603462204) (lf 6936777502612443775012) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 9002947954557074407474) (lf 11074117765)) (node (lf 59927477723173) (lf 954849988058660894) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877768) (lf 1080966173472718906) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 9002857859474782650376) (lf 16443547813) (lf 16443547813))) (node (node (lf 86871016292486) (lf 3449251) (lf 86871016292486) (lf 86871016292486)) (node (lf 3825623061) (lf 7600878305864728363048) (lf 3825623061) (lf 3825623061)) (node (lf 100948774286038799349235726) (lf 1144027563506499662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 7674647252368028483596) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12550627467) (lf 109964249595950) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 8265042159511796252716) (lf 33539064487979) (lf 33539064487979)) (node (lf 134705007206549) (lf 1004403882979688484) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566579) (lf 6936741465019331723284) (lf 8389566579) (lf 8389566579))) (node (node (lf 1384489) (lf 1080973869248479299) (lf 1384489) (lf 1384489)) (node (lf 140200686117051) (lf 116556554731566) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321749) (lf 6789032397843495747592) (lf 6510321749) (lf 6510321749)) (node (lf 2089153) (lf 9002857874867945439268) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13355835527) (lf 3490121) (lf 8707800052675719594040) (lf 13355835527)) (node (lf 1062952877763674252) (lf 8264979101420431556638) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107132035209) (lf 7822347334334842257472) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 6567680478356856487948) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080049508360) (lf 13086605347) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 7852236821) (lf 7822320299542938452008) (lf 7852236821) (lf 7852236821)) (node (lf 1712209) (lf 1004403881100640264) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 7674701295563557027852) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10551960965571011592206) (lf 918841538581725238) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 102816351084699) (lf 1080958476891324460) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777863) (lf 1098994318696153126) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 7674674278363839266836) (lf 16577880247) (lf 16577880247))) (node (node (lf 101716168335525) (lf 113262784905294) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047702584) (lf 7822284278442500816950) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 6272559592575707807752) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 8560136018197622521894) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 8707709972986590625834) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 1144046257687216240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 112713432342661) (lf 1144014369366966326) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 7674593206973476683784) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3408225) (lf 9003056046445689634876) (lf 11476770955)) (node (lf 385065) (lf 8855392005370522796062) (lf 385065) (lf 385065)) (node (lf 100344237589254090412032012) (lf 8855392028460266979400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 6272631652368769122316) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546515) (lf 107212987924510) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 9372026945722454507560) (lf 105015642841239) (lf 105015642841239)) (node (lf 114912858317001) (lf 1062972117002059788) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 7010528438015769264142) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1400995) (lf 102265521143866) (lf 1400995) (lf 1400995)) (node (lf 106115557187757) (lf 102262903357486) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101272277) (lf 1044957721445335096) (lf 15101272277) (lf 15101272277)) (node (lf 17114816747) (lf 9003074038853966594068) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 7674674294856513683506) (lf 4630585349)) (node (lf 24741897609229) (lf 7600833264370896437278) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 918836586887086138) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 7231952413996934955016) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472325) (lf 3178861) (lf 9003074071839315427408) (lf 13758472325)) (node (lf 7718002739) (lf 837761893560336424) (lf 7718002739) (lf 7718002739)) (node (lf 130306960629957) (lf 9371954907919625748556) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 6789167508031340363788) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1269787) (lf 918828892922937388) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 7527109346167288709164) (lf 4362543145) (lf 4362543145)) (node (lf 1728707) (lf 950367283447365652) (lf 1728707) (lf 1728707)) (node (lf 16175145169) (lf 6936714443421567451156) (lf 16175145169) (lf 16175145169))) (node (node (lf 88858040197222780681601030) (lf 1080969471201927232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 927853678659469358) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810587) (lf 1044951125986181200) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 9002812838871671652388) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 9003074055346641010738) (lf 13221798021)) (node (lf 95119232770189) (lf 1144001175226794014) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 7600959383852160712768) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 8707718961494147710984) (lf 7449944167) (lf 7449944167))) (node (node (lf 113260302033030) (lf 3391869) (lf 113260302033030) (lf 113260302033030)) (node (lf 7852236851) (lf 7600896320263237877800) (lf 7852236851) (lf 7852236851)) (node (lf 131405666967755) (lf 9372026969911710318676) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307497500845) (lf 6936804511016068513804) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403094669) (lf 123156241842222) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665754) (lf 9371864818334892130348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003002018649834406036) (lf 1044951123033391140) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 8560054943508725055508) (lf 16443662549) (lf 16443662549))) (node (node (lf 3825541159) (lf 1008918479804039244) (lf 3825541159) (lf 3825541159)) (node (lf 140200551833759) (lf 1144037459110920238) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369941) (lf 8559919828922833928200) (lf 8389369941) (lf 8389369941)) (node (lf 139654084690112) (lf 9002947946860493013028) (lf 139654084690112) (lf 139654084690112)))) (node (node (node (lf 1122313) (lf 3457357) (lf 8781713129760258621496) (lf 1122313)) (node (lf 4228243499) (lf 7379562407478526738462) (lf 4228243499) (lf 4228243499)) (node (lf 8560262138234951729288) (lf 9371873836529263165504) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960348811304) (lf 7674485122781442850828) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013756563) (lf 89620801241118) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7822338313941447966760) (lf 1499191) (lf 1499191)) (node (lf 5436465229) (lf 1004417075240370184) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735787) (lf 8707745985290935238668) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86441664369572064459407374) (lf 1080971125167358006) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 864791188308672558) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023635) (lf 1004406082405629994) (lf 2023635) (lf 2023635)) (node (lf 2023669) (lf 7674692292762348781588) (lf 2023669) (lf 2023669))) (node (node (lf 128105521160359) (lf 1080980466318344227) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953559225) (lf 9371810780636921724982) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 7231790284410349322248) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 9003074048749571244070) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 8707718980185845383210) (lf 1138823)) (node (lf 129205167022219) (lf 6346436652957855711262) (lf 129205167022219) (lf 129205167022219)) (node (lf 125908377247941) (lf 7822284280641524072506) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 6936741458422261956616) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3514795) (lf 8560172060188781084734) (lf 13624270987)) (node (lf 4362444841) (lf 1008893186271871006) (lf 4362444841) (lf 4362444841)) (node (lf 100344827939109294114897932) (lf 9371954905720602493000) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960491) (lf 7010501415318493364236) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159239) (lf 864783498371137576) (lf 12282159239) (lf 12282159239)) (node (lf 135802505322663) (lf 864785690750468140) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178595529) (lf 950362884998135822) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194665) (lf 7674692289463813898254) (lf 7584194665) (lf 7584194665))) (node (node (lf 6778363941) (lf 900825489529700416) (lf 6778363941) (lf 6778363941)) (node (lf 105565801365676) (lf 927847081589604398) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843417) (lf 950367286131720252) (lf 1843417) (lf 1843417)) (node (lf 1144052310303654074) (lf 8560036937906308562980) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 8560136024794692288562) (lf 2483200005)) (node (lf 59926403964941) (lf 774706005648179230) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 927843786141843514) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 8781478916191355863048) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 927833887449923624) (lf 133603213598867) (lf 133603213598867)) (node (lf 8707854109071898132676) (lf 8265096221399022469198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429645) (lf 7674611223571009454092) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1302683) (lf 94568939749420) (lf 1302683) (lf 1302683)) (node (lf 106115288719529) (lf 7600923344060025405484) (lf 106115288719529) (lf 106115288719529)) (node (lf 64327135043605) (lf 1062965520469164052) (lf 64327135043605) (lf 64327135043605)) (node (lf 111830139851395719213236274) (lf 8560027921910960783380) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 100616656707719) (lf 105561438314560) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705583) (lf 112158508154926) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728715) (lf 1062977070374420584) (lf 1728715) (lf 1728715)) (node (lf 17114816751) (lf 8560118002699601379364) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 8707709980683172020280) (lf 2617319431)) (node (lf 130303739125901) (lf 8264961087021922041886) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 900825486912454720) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577798375) (lf 8560226073697495678984) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435940877) (lf 3539325) (lf 5435940877) (lf 5435940877)) (node (lf 4094107685) (lf 7527136365566029725736) (lf 4094107685) (lf 4094107685)) (node (lf 113813078204559) (lf 1144037459111149664) (lf 113813078204559) (lf 113813078204559)) (node (lf 1067481769849749676) (lf 9002839847275296391180) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1548429) (lf 10939760686) (lf 1548429) (lf 1548429)) (node (lf 103916399648923) (lf 9371873825534146887724) (lf 103916399648923) (lf 103916399648923)) (node (lf 729111) (lf 1071972720797663268) (lf 729111) (lf 729111)) (node (lf 8523800691) (lf 6936777493816350752788) (lf 8523800691) (lf 8523800691))) (node (node (lf 3825541157) (lf 112161125793868) (lf 3825541157) (lf 3825541157)) (node (lf 1144019871287689374) (lf 7084387493895012302902) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843421) (lf 6789041405042750504968) (lf 1843421) (lf 1843421)) (node (lf 3219847) (lf 9003074047650059616292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261111943) (lf 3457359) (lf 8707718990081450033212) (lf 110512261111943)) (node (lf 3154436111) (lf 8265006123018195828766) (lf 3154436111) (lf 3154436111)) (node (lf 5302231115) (lf 9371900858127027437632) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 6124985642184786214924) (lf 15638257865) (lf 15638257865))) (node (node (lf 172037) (lf 864780749256523806) (lf 172037) (lf 172037)) (node (lf 93696104730989123407855638) (lf 7822347321140702724136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192783) (lf 950340894631034892) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 9002947933666353479692) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 105014031999119) (lf 864793387331960867) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 954863182198259758) (lf 1548349) (lf 1548349)) (node (lf 1826967) (lf 1044951123436044330) (lf 1826967) (lf 1826967)) (node (lf 2007257) (lf 7231979442191768993812) (lf 2007257) (lf 2007257))) (node (node (lf 128104447385737) (lf 116561319788628) (lf 128104447385737) (lf 128104447385737)) (node (lf 565315) (lf 918834387863830582) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 6125057697579801018376) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490073) (lf 8707664936990316838954) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 8781532978078582079530) (lf 1204363)) (node (lf 8633913990596238000266) (lf 8264898036627138740254) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412634141899923931268) (lf 9371810782835944980538) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 8781415865796572561416) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3228003) (lf 9003074061943710777406) (lf 1155085)) (node (lf 532521) (lf 1144001175227432990) (lf 532521) (lf 532521)) (node (lf 130305886871749) (lf 8265069198701746569292) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8707601870102859120652) (lf 15906726059) (lf 15906726059))) (node (node (lf 3825377289) (lf 94561087356963) (lf 3825377289) (lf 3825377289)) (node (lf 9076626847213796245654) (lf 1008900880973807660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353737) (lf 1071979316391034894) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194349) (lf 8781505941087655018510) (lf 16175194349) (lf 16175194349))) (node (node (lf 125905424130181) (lf 927847087293972544) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356244511) (lf 105561438289966) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 1044957721713770556) (lf 761883) (lf 761883)) (node (lf 14020088513050675347516) (lf 7674611236765148987428) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 8707718984583891894322) (lf 10000343173)) (node (lf 4094009357) (lf 864777994169073694) (lf 4094009357) (lf 4094009357)) (node (lf 44535120437257) (lf 9371900854828492554298) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 7674692286165279014920) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 3342703) (lf 43433863667727) (lf 43433863667727)) (node (lf 1089973376418857106) (lf 92367298609192) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8707854107422429315212) (lf 1008919574550937678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824868412175078228012) (lf 6789203536828359393292) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671579283) (lf 107214597963822) (lf 10671579283) (lf 10671579283)) (node (lf 105565532897448) (lf 864785694777147436) (lf 105565532897448) (lf 105565532897448)) (node (lf 102762974708232082422267924) (lf 950352990869733412) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 6936723450620822208532) (lf 16577880243) (lf 16577880243))) (node (node (lf 1035927981128999074) (lf 927851487487967304) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823216672799) (lf 1080977167783411758) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 5460866824533992112136) (lf 1663131) (lf 1663131)) (node (lf 140204578889919) (lf 7674692301558441803812) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208302727) (lf 3375433) (lf 8707718987882426777656) (lf 11208302727)) (node (lf 130304812884109) (lf 7084387480700872769566) (lf 130304812884109) (lf 130304812884109)) (node (lf 119310502109321) (lf 8265060184905422045248) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 9003074032256896827400) (lf 16040911047) (lf 16040911047))) (node (node (lf 106505) (lf 3441023) (lf 106505) (lf 106505)) (node (lf 7852204069) (lf 8855301938875533361192) (lf 7852204069) (lf 7852204069)) (node (lf 8191291231262545068174) (lf 1004392885984198664) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 8560136003903971360780) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14832279693) (lf 878304194132918326) (lf 14832279693) (lf 14832279693)) (node (lf 105015911276715) (lf 9371900847131911159852) (lf 105015911276715) (lf 105015911276715)) (node (lf 974871) (lf 950362886608748582) (lf 974871) (lf 974871)) (node (lf 2089207) (lf 9002812830075578630164) (lf 2089207) (lf 2089207))) (node (node (lf 57727112224777) (lf 1008919579315667022) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356260921) (lf 9371783759039157452854) (lf 35738356260921) (lf 35738356260921)) (node (lf 794719) (lf 8781289765007005958152) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 8707664934791293583398) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900812293645844612) (lf 3424597) (lf 8707746011679214305340) (lf 900812293645844612)) (node (lf 7449468943) (lf 8855337962174994251806) (lf 7449468943) (lf 7449468943)) (node (lf 15772278987) (lf 1080969472007602240) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 6936642381429482881036) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14295408773) (lf 927848736225869854) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 9371873823335123632168) (lf 101717107957911) (lf 101717107957911)) (node (lf 5436448841) (lf 1004396184787566604) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788374758) (lf 6789068429939049660430) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1843393) (lf 900827140340645946) (lf 1843393) (lf 1843393)) (node (lf 4094124077) (lf 1144014369366392878) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002143725928598) (lf 950360688390766642) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1908921) (lf 8707745989688981749780) (lf 1908921) (lf 1908921))) (node (node (lf 1044928033423917192) (lf 1080987068958376032) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1613893) (lf 8265096208204882935862) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 7674584199774221926408) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 7231952432688632627242) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548875) (lf 3195173) (lf 7231970447087142141994) (lf 548875)) (node (lf 90067113590792198824411146) (lf 131949717749795) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115941660810297348) (lf 9371954895824997842998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 6789149491433807593480) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3424599) (lf 9002947960054632546364) (lf 2885804043)) (node (lf 385069) (lf 9371864810638310735902) (lf 385069) (lf 385069)) (node (lf 44535388872717) (lf 7822347338732888768584) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145129) (lf 8707529812508821061644) (lf 16175145129) (lf 16175145129))) (node (node (lf 188423) (lf 1080950779504255006) (lf 188423) (lf 188423)) (node (lf 101717107859607) (lf 1008898683830009896) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223433) (lf 1004407179904008204) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 7010510423617259749390) (lf 1974385) (lf 1974385))) (node (node (lf 417827) (lf 1080966172666970147) (lf 417827) (lf 417827)) (node (lf 68723839311917) (lf 954865381221548078) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510288969) (lf 1098994319501459506) (lf 6510288969) (lf 6510288969)) (node (lf 8389615675) (lf 8781695095570539806740) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1089541) (lf 3326257) (lf 9003083058147849257002) (lf 1089541)) (node (lf 3020251149) (lf 6862963501421172195358) (lf 3020251149) (lf 3020251149)) (node (lf 6912811079) (lf 900822188377571386) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 9002812823478508863496) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758472331) (lf 3228009) (lf 8781695128555888640080) (lf 13758472331)) (node (lf 1466419) (lf 774711503206318120) (lf 1466419) (lf 1466419)) (node (lf 130306960662733) (lf 954875279510765644) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 8560036924712169029644) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573028832359645192) (lf 864785697394393132) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 466999) (lf 7084369473998944649260) (lf 466999) (lf 466999)) (node (lf 696403) (lf 950357387842568212) (lf 696403) (lf 696403)) (node (lf 16175177961) (lf 6272631656766815633428) (lf 16175177961) (lf 16175177961))) (node (node (lf 1026915284114751620) (lf 1008913531800387648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356146207) (lf 1080973869248479278) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810643) (lf 1099000917376532542) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 7010564478907416199204) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 8707908135768241799218) (lf 13221601413)) (node (lf 59926403915789) (lf 1008893184392413214) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485861384) (lf 9372026955618059157562) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 7231979435594699227144) (lf 15369543845) (lf 15369543845))) (node (node (lf 927828394254614662) (lf 3187075) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852204083) (lf 819747499480105000) (lf 7852204083) (lf 7852204083)) (node (lf 100949364644900102929465358) (lf 8855446078252865290324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 8560090967907697573900) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269909) (lf 112163272884270) (lf 1269909) (lf 1269909)) (node (lf 34638576115755) (lf 900814491796176940) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704470204565) (lf 950362886474530852) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300565) (lf 7010528441314304147476) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2751782949) (lf 109964250021960) (lf 2751782949) (lf 2751782949)) (node (lf 105015911309471) (lf 1144030862041055278) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 6936606350433440595976) (lf 6510321741) (lf 6510321741)) (node (lf 1974497) (lf 8781505953182282924068) (lf 1974497) (lf 1974497)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 9002947957855609290808) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 8855274911780210950174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769540) (lf 8265069192104676802624) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040712) (lf 6789041407241773760524) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 107214597963811) (lf 10134659219) (lf 10134659219)) (node (lf 7852040213) (lf 8265042157312772997160) (lf 7852040213) (lf 7852040213)) (node (lf 44535523156041) (lf 950362884595482632) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 8707718963693170966540) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10551960982613777399830) (lf 927848737836482614) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001260109995) (lf 9372026947921477763116) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023641) (lf 950357389318963242) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 8707691946493453205524) (lf 17114783975) (lf 17114783975))) (node (node (lf 92919941079177) (lf 1144027568137027662) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421881) (lf 8265006136212335362102) (lf 106115691421881) (lf 106115691421881)) (node (lf 1827023) (lf 6567707497755597504520) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 8707709970787567370278) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 8781496949281563050026) (lf 1204357)) (node (lf 102815948431499) (lf 1144046259834699888) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377215173) (lf 7379562422871689527354) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3440993) (lf 8781713131959281877052) (lf 13624254603)) (node (lf 532527) (lf 954849990743326750) (lf 532527) (lf 532527)) (node (lf 100344827885064449117683724) (lf 9371900862525073948744) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 6567779557548658819084) (lf 1925227) (lf 1925227))) (node (node (lf 12282159251) (lf 1144003926154002462) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322675) (lf 1144006672785571880) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085573325) (lf 1098994316951322636) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211049) (lf 7674611224670521081870) (lf 7584211049) (lf 7584211049))) (node (node (lf 1466531) (lf 107214866972730) (lf 1466531) (lf 1466531)) (node (lf 12953559227) (lf 1144016568389681198) (lf 12953559227) (lf 12953559227)) (node (lf 14564368585) (lf 1062965522885083192) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 9003083046053221351444) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 8707691962986127622194) (lf 1409392645)) (node (lf 59926403964965) (lf 7822194193255813709854) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 9371864826031473524794) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 7674674271766769500168) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3195245) (lf 8781713156148537688168) (lf 112711552835717)) (node (lf 92487031319406406267060242) (lf 864783491727212584) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 121509793800333) (lf 1080976069077368908) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 6936741460621285212172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080595987) (lf 927848737165393964) (lf 2080595987) (lf 2080595987)) (node (lf 532537) (lf 9371783753541599313964) (lf 532537) (lf 532537)) (node (lf 1990867) (lf 1004410478975811604) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587536) (lf 7010501419716539875348) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88859811120685952419553314) (lf 1080971125838446656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576148511) (lf 954875276826345518) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 1062965524495695952) (lf 1827019) (lf 1827019)) (node (lf 14093884494345342271550) (lf 6936804524210208047140) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 7010609525898806263864) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 6863008537417445982238) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 7822320312737077985344) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 8781505937789120135176) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394254614662) (lf 3416479) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3422855189) (lf 837761897989619752) (lf 3422855189) (lf 3422855189)) (node (lf 114912858300559) (lf 1144030862041382996) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994218402152652) (lf 7010591487311040937996) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1220749) (lf 123158389325870) (lf 1220749) (lf 1220749)) (node (lf 105016045559987) (lf 8265069181109560524844) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002017000365523092) (lf 1044957720103157796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 8707628896098669903892) (lf 16443547861) (lf 16443547861))) (node (node (lf 2751782921) (lf 1080976068271767587) (lf 2751782921) (lf 2751782921)) (node (lf 864796144299327646) (lf 131949717749806) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389369933) (lf 8707493781512778776584) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 8707908128071660404772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4899020807) (lf 3490125) (lf 9003074058645175894072) (lf 4899020807)) (node (lf 3154468879) (lf 7527136360068471586846) (lf 3154468879) (lf 3154468879)) (node (lf 8560262142083443769480) (lf 8265096213702441074752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960214593576) (lf 8781289767206029213708) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7748434236364146507923) (lf 107212987285534) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 8265060171711282511912) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750412361) (lf 1044951121154342920) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090831) (lf 8560226075896518934540) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546511) (lf 100066497888310) (lf 10671546511) (lf 10671546511)) (node (lf 9224227824150619963546) (lf 900819985864507438) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728663) (lf 950363986388828202) (lf 1728663) (lf 1728663)) (node (lf 2023657) (lf 8560136008302017871892) (lf 2023657) (lf 2023657))) (node (node (lf 128104447402121) (lf 1080980466318344259) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581245) (lf 900819989354315830) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 7674512142180183867400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375385) (lf 9003083055948826001446) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 9002866885365735079978) (lf 1204359)) (node (lf 837764100167843978) (lf 756691601904173086) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117111747289221) (lf 8265006138411358617658) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 7010528434717234380808) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3539297) (lf 9002893917958615629886) (lf 11476885643)) (node (lf 368681) (lf 9371954882630858309662) (lf 368681) (lf 368681)) (node (lf 114912724082885) (lf 1080973870054113352) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 7231862344203410636812) (lf 16040960235) (lf 16040960235))) (node (node (lf 819742003734659206) (lf 927848736896958504) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 918828887084220460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556937) (lf 1004407180038225934) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194641) (lf 8560136005003482988558) (lf 7584194641) (lf 7584194641))) (node (node (lf 88255274378863047984037892) (lf 900827140743299136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 954868679756480558) (lf 1564735) (lf 1564735)) (node (lf 1777865) (lf 950373883201585212) (lf 1777865) (lf 1777865)) (node (lf 68727732084845) (lf 6567806592340562624548) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 8707709977384637136946) (lf 4630683653)) (node (lf 4094009381) (lf 9371720695450234617886) (lf 4094009381) (lf 4094009381)) (node (lf 8486430125394151096454) (lf 9371873833230728282170) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 9002839845076273135624) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154370575) (lf 3162479) (lf 3154370575) (lf 3154370575)) (node (lf 837769598262853778) (lf 954855485616799784) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8117504253868195217548) (lf 8855392031758801862734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 8560054939110678544396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1269907) (lf 1144008874291871788) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 7822284272944942678060) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632900) (lf 1098994317488193556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 8707601874500905631764) (lf 16846332147) (lf 16846332147))) (node (node (lf 127005875314855) (lf 107215269625920) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705567) (lf 1144026463994478638) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 1099005866588143720) (lf 2056403) (lf 2056403)) (node (lf 17114816703) (lf 8707691955289546227748) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 9002857885863061717048) (lf 2617368583)) (node (lf 103915460010125) (lf 8855256897381701435422) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 9371846814931498893376) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 8707800026287440527368) (lf 15638257863) (lf 15638257863))) (node (node (lf 122889) (lf 3359103) (lf 122889) (lf 122889)) (node (lf 4094107669) (lf 7600923341861002149928) (lf 4094107669) (lf 4094107669)) (node (lf 131405532717199) (lf 1144046255204171888) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994217999302828) (lf 7010609501709550452748) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1810573) (lf 13087244334) (lf 1810573) (lf 1810573)) (node (lf 138001394393267) (lf 8265096202707324796972) (lf 138001394393267) (lf 138001394393267)) (node (lf 778263) (lf 1098994318561935396) (lf 778263) (lf 778263)) (node (lf 8523800679) (lf 7010564470111323176980) (lf 8523800679) (lf 8523800679))) (node (node (lf 2751766537) (lf 112163273277516) (lf 2751766537) (lf 2751766537)) (node (lf 1144019871287656606) (lf 7379535399074901999670) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832804045) (lf 6936615357632695353352) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 6936741474914936373286) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261111941) (lf 3539279) (lf 9002866895261339729980) (lf 110512261111941)) (node (lf 7449468967) (lf 8855301933377975222302) (lf 7449468967) (lf 7449468967)) (node (lf 13893214411) (lf 8855446067257749012544) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 6272559594774731063308) (lf 15638257833) (lf 15638257833))) (node (node (lf 5704425477) (lf 878307491057238046) (lf 5704425477) (lf 5704425477)) (node (lf 93696104730989123407757334) (lf 8265069178910537269288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223439) (lf 950349690724188172) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485263) (lf 8707908114877520871436) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8191210140077751713934) (lf 864793393975787578) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575931) (lf 1008906378532012078) (lf 4362575931) (lf 4362575931)) (node (lf 2023623) (lf 1062965521945559082) (lf 2023623) (lf 2023623)) (node (lf 2007225) (lf 8707718968091217477652) (lf 2007225) (lf 2007225))) (node (node (lf 128105521160329) (lf 1144030864524427348) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 9371864823832450269238) (lf 1614019) (lf 1614019)) (node (lf 1843417) (lf 6567779555349635563528) (lf 1843417) (lf 1843417)) (node (lf 3522841) (lf 9002812842170206535722) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335435) (lf 3326251) (lf 8560226092389193351210) (lf 1335435)) (node (lf 1053944578863022218) (lf 8855193846986918133790) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670170696942895236) (lf 7600959380553625829434) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 6789203534629336137736) (lf 1876069) (lf 1876069))) (node (node (lf 5167489035) (lf 3309923) (lf 9003083069142965534782) (lf 5167489035)) (node (lf 7583834153) (lf 774711497971826728) (lf 7583834153) (lf 7583834153)) (node (lf 112713566560397) (lf 8855365009061525962828) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 9002749775282748817420) (lf 16846282987) (lf 16846282987))) (node (node (lf 5973155861) (lf 94562496659500) (lf 5973155861) (lf 5973155861)) (node (lf 9076653869361651826838) (lf 1080958476085477420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008921229322191048) (lf 1098994317085540366) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507192107217) (lf 7674728318260832927758) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 774711505958748292) (lf 927848738507571264) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823350956091) (lf 1144019866924613678) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 1062965523153518652) (lf 1007691) (lf 1007691)) (node (lf 14020088513050675216444) (lf 8707628904894762926116) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 8781505960878864318514) (lf 11074084997)) (node (lf 7315365933) (lf 900806791724908574) (lf 7315365933) (lf 7315365933)) (node (lf 57729259970569) (lf 8855446063959214129210) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 8560136001704948105224) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723245044522893318) (lf 3482023) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8929061901273685835922) (lf 1144006672784932904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8707854109071898083468) (lf 9371954909019137376334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623227781164) (lf 6936777489418304241676) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10671579275) (lf 102265520603182) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 9371810775139363586092) (lf 1531963) (lf 1531963)) (node (lf 134704738771141) (lf 1004396186398179364) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 7010510426915794632724) (lf 16846315699) (lf 16846315699))) (node (node (lf 1035920284480454790) (lf 954873085252239432) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216607263) (lf 1144027563506122798) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 6124949611188743929864) (lf 2056347) (lf 2056347)) (node (lf 9408965512754617893054) (lf 8560136017098110894116) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3408201) (lf 8781505964177399201848) (lf 13355786375)) (node (lf 846771849111306380) (lf 7379535385880762466334) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 8855355995265201438784) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 9003083039456151584776) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435924489) (lf 3473791) (lf 5435924489) (lf 5435924489)) (node (lf 7852204053) (lf 864783495753891880) (lf 7852204053) (lf 7852204053)) (node (lf 8781650092566125297806) (lf 950352988990685192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 8707709956493916209164) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14832607381) (lf 864791194952532022) (lf 14832607381) (lf 14832607381)) (node (lf 138001528610995) (lf 8855446056262632734764) (lf 138001528610995) (lf 138001528610995)) (node (lf 103367511432038938879508502) (lf 1004406082137194534) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023655) (lf 6936804515414115024916) (lf 2023655) (lf 2023655))) (node (node (lf 3825541129) (lf 1080977167783411747) (lf 3825541129) (lf 3825541129)) (node (lf 4362592317) (lf 7379562420672666271798) (lf 4362592317) (lf 4362592317)) (node (lf 778319) (lf 9002650693891923230728) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8560118003799113007142) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812293645844612) (lf 3473749) (lf 8781532987974186729532) (lf 900812293645844612)) (node (lf 34637770743847) (lf 900806795214782494) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893197963) (lf 9372026958916594040896) (lf 13893197963) (lf 13893197963)) (node (lf 15638241481) (lf 7010429357724455305228) (lf 15638241481) (lf 15638241481))) (node (node (lf 116558232961156) (lf 954870333990141982) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669491) (lf 8265096200508301541416) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192781) (lf 950357387305697292) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796814) (lf 6936642382528994508814) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 15033958558) (lf 918841538850160698) (lf 15033958558) (lf 15033958558)) (node (lf 8389107771) (lf 864793387331960878) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 950362887414054962) (lf 1777753) (lf 1777753)) (node (lf 1777849) (lf 9002893894868871446548) (lf 1777849) (lf 1777849))) (node (node (lf 8560118005452542083208) (lf 123156242071648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412161093) (lf 8855392018564662329398) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 8560027915313891016712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 7674674290458467172394) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p38430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x714048815f83d20c2c72a8e490e2a0f84152409185da33ac6768e0d035a014402b80251bb60254048815f0b8145a670c8221038a45a28bad1151bde03a40c4824b049e38f472b9175226a0adc72d82d90f3238bc19a82f91c920f7c60d5175849e395c1258e3d033608840748049038a06241ae836706ca083c1088e4907be45d430c8739004a396c02882d91c5e07940f98e0d1caa09cc3278715036245e61529177901a231c41051759c7a39241ef8e57031242d48b68e5b05b21e6471781e5066a38341398b9ca2db062485a8e4901d201246758ced22da06e41fd85c10a8a1d420dcc61d004a06e430e80250ed645ce08a831ea2db062485a80e9009233ac67681e5066a0bf417f8e0d01fe09cc2a189430afa187421a8024a22b071488a8e19224e0884125824f1c7a395c16b82e51c5e396c0f281f31c1a395432786210e2a45b41ae8e4904e60f7c15288250fae229c334516d8e72062419c82b8a2cb007410782bca24f062489386030c0a191472d82e51c7a0d4c15e801d0439449e0c481a7001a003c89382bd0c260872893c189224e38bc1a98e3d05ca396c19c916ca29b01146e5800d031208f41208e3d1cae45161a9914ca22b06248b29115223f089c1148dcb1cae01148a25115a23e0bb48b2916d1cb60b7c71781f31caa08140f291011c1a07140c491730c0a1904323819d222a0aec72b8e51090a007424480b31b9545ce3278189034e003c0138045009a0aec6e58e510c26448424284890daa395a8b6c1890c8a1ce40d3800f0575459610281c50442459471781e503e638348808e550c9e45b472b86930c421c541049171902e45be3e888a30cd145b612c8e3d05ca45ae3bb8e5aa23f08140e2911f04424594717916983ca07cc70691011caa193c0d7880f0faa20648b3d14b0412372c349825b1cad459611081c505ae0b7c71e8e5b04ae09646e58e57010a1a4c10688170fa2228c456916303d2395431087150d7612142448e5122a610e4336516386461dcc100511fa2c238bc16b82df1c7a447c72d5161840a07140c481e503e638348808e550c9e06bc40787d51032452c6e58045034e190472b8693045208228a5c085044e081a88fc1c50312191439c81a7001e004c0138045009a44d46e58e51069e02141138e4904da081c40b88190fa21f54410880f22be38340f281e91c5e39541f082a5223e1c1c38a84852295457e0d7864b0ca2447c30e8e5909121a5c72b515d901e456e4648818a26744bc7288189034244cc0cf51598d3a086a414c189001a069a3edc7db1051455e09d836ca2ab06240d3515387ee0134323841ca2a30fdc0268647083d453e1ae8702a29b1a7410e514b8da6395a8a4c1890c7606828a3c8c7102d451632081a6897f053c6e544b9897e16a425c514387ee108401285db08f612ea8a0c01701fd22ce87681608d7b1af43f4c0a3116622243f4513f8b1e44f62ec854ca277083489bd137102d44e63f388c310ad44de3e8911ea26b1ce415e5133809237bc0228dcb004e00341fa81890c06187c32086451cae396c24485350812215c3eb87e7043638640428235014544c60c4819ea25f06240268647034544b64618808925b24b416282cf1c5e37f40d081e5223944ae3538099043944a61a98e3ca24f0b5c16282df1c7a388c72d8353224b191439c82bd001e069a891c093125a069c301821aa243021488f87d1101a205c0d7820705da0aa419f82b71c45447e3f280a2a23b38344968b172237440413a82771bb6396488cc093222f1a8c10d51158c3e190472b86930e2a0824889c6bb102e231c4565111856e0ae40078605034d1b5e6e580d31bb51b4e36986030dad443e0c28057050206c2066c8d90ff1032e0658015019944366fe8e3d05c237ba727c18f026e04ec15e4e1d9c3a3cd41728fbe9c3b0b8c1738f6e9c2f015432781b09c17382c138826d1c9d382e70e827b1c2d38167058e0504e6385a705c26b04da382a885c139221302642e051078ac615840489105812a1702881c0930d3a087a431c8bf10c54406706826b1c312cee1498287167543fe2f2852b0b1a15f287ec1d1038e37fa6f0cde11be60b3c7014de185a60b446f050dd8bca143c23b84dc88b7179c86e444b88b6112c2be50fb8d461bfa87cc18f06ba0af43098218a1ef1a9410d50f58e321c5c83450f386e211c63c987910c3904fe8638177027e0092235c4710aca11aa878c3f70a8e190c21050ef8312191c0d3469f8d421a7c2e050ed826e04e401250eb911a19be467887a8cdb19bc2fd866ca1d304fc04d50e7919e2232872c4750919438e23f84e2a1c317a42be87b30b811ef62f4857d0f7a17022abc55d0aae1eaa86fc5e7085611dc28684dca1bb10ac27050db8856179428984dca1b311dc25a50d78f1e1cfc15e47038d46087a380c7030c161c0286ac7f911b21fba869c7ab21a3200444a88e0a19f1dac30e436b842e086c09d86a50d4e17021acc359012e08721b4c36b0b7e0da2866c6930d71432e006821aa193193434a86eaa18f043409e8176a18b066c34181faa1870c941cc82a905e9049e08480f9024d4306154837705d542fe2ee85810b8a17ca85ec10b02cd42ee2ee850b0b1217d22f7c5c70bba1404047c5890bdd022e045808f0b8142e630b8603216f01240d350b581d20aea859c181032d) (ReplayFast.packedGroup 6 0x20321c5c189030606140c38e0d1c32388c1c581e51c5e1ccc0cd824b1c7a0b5c16c83e31bde396c07491350e72083c108835d06ce0d948b64733830638341c581e51c5e061c71181851c3206248938def009203a40d386050c8a0af472d835305b238f21c5c1851c3206241c5820d0c82093c0d0438b830e388c0c28e19031208848a6819e841b0674399838b1cb500160c48005041a08840d0819f0c82011472b82411b95083600287d71ca2062410686410342069412c825b049e003c0098027009238f46e58e191bde021417282d70596396c7178e230e720aec176917b05f6459c706881710321f443ea880f22be07443f2c7791ca9083600287d71ca2062472b819d1cb61a3c399838b1c3208340d28027008a372c042848922750836002819d1cb61ccc1c58e190d1e395c31487d71ca20624302863b1caa1c541068dcb04ae38f416682e50f32388c6f790cd216a22b48bd87d1102e459a106c0850912444c10647d78312013432381a48e67067472d8e57031244bc0d0819f1ca2180400580450092372c25c8def09120b4c16f911d1c4638bc17d81c28d1f067472d8e5703121a3c3498e190716432c0cf438b9cae0624125824d1c7a372c16c82cd05ca38bc7118def00920694302863b0c8e42d472a8e5109720bec17c84891c1a1ccc724419d9cae062432281a1034a003c0098027008a01340248dcb1ca212e46f784890716067434786910d26396470c824b1c7a0b5c1658e2f1c461ce489a82bb0c3a0d7417d86531c92383472a873383a209cc559438ba302395a0cece570c5612241fa86bb11621f5c42b80f9081100160e2838b1c46446c0028e2f05820b14163917d225238f46f78e5b1c3208840cc825704b2459c6e58e57102e206434987d10faa2084456880f230a460415286bb064a17ec31081af1caa07a470640058716388c0ce80050496460a155c8ad0d7500160ce911f03e639540f28e0d0c9e446c1c58e23038a38648b49167055620643ea880f036200143998e570c4245aa399c1e51c1a07cc72a864f038a446c0ce8e1922ce20643ea880f03620014001800110361f5c44e88170fa21f941c58e2322d20aac0cc819b223e096412d8e3d1b960b2c1668def1cb61ccc72890f1090a028a399c7e50c4a17fc34786951cb21c7405184850d9d067688f81f31caa0794706864f22360e2c71181c503121ccc006800f004e0114026819d0092372c7288def07ea18941658e3d22ea38648b0914b22420aac40d848509121f5c72b889d0bfe1a3c36a51759ca21894327892d0d3a087436883510e0e392417981af22df45bc406492d9ca2372c72b84b9091224b2399d11f03e639540f28e0d0c9e446c1c58e230312069c30f86410c8e191472b8e511cb60fd439982cd05a638f46f7916b1c32056c8914825904a06bc408c7d71021448e0c481a70c8e39443208e571b9612e424491230dad45ae8ba8693103e22862ff87e11141447e0c4822122d6447c70c516b844207cc72a81e51c1a193c88d838b1c4607140c4918b231a39648b581a70c06187c32086470c8a087472b8e511cb608fc34883f50e6638f42ff8351113639243ea82f3101e06ba8b5c38b1c4601246f782d322d546368c582210312445a8c5c2210312003404681a71b9619041208e56a2370e2c7118189231608848948e2f03ca446c706512983120b141638def2252396a8c5c38b1c4606242a28e19220207940f48e2f1caa0b0416282c71c7a37bc72d80490c8a069c12b82591b96395c04286210e2a1a4c10688170fa222b435d9185890a12248788e508a8b06242a28e4922fa38bc0f28e0d04ee09d472c8ddb0d46024c10f8351230738f4166916aa2fb062416082c5058e38f46f78e5b049644a60248645034d445626b85c0a1f3150c2a3857d08d61cc61fc806509b2197421b4545831209ec13982791cb238346ed86a303ca024c717821b0582092c71e438b831244546f7804901d2151485c81a70c0a18ec3208645216a0af472a8e571cb61c543989129071645ec10d90f90126392413c8ddaa25308a411f8841a25238621c5c1c5054a208441187d10faa205c42091751c320d4c71e8799071545d634982088e6344546f78189009215140d38605216a0bb43228e5b01d20af43988e3d06a60d3c70c8e4922c20f84717473185b20f7c71782f91c91151688a8def01d201240e2818922ea38648be85451c5e07940f991691c1a440472a82ed22ce193c85a88171032206c30686130c321cc439c87910fa21f543eb8e5b1146203c44e86230362001402885ff004a1a5434981451cb2395c12c836f0cd21c1c3dd86fc8a8b45f488a8def0312151485a87391cb60b648c24545a2fa45d470c819b044244546f780e9009207146758ced22f6459c40b87d10fca20848c1825904b638f46e582d907c6021472d82a50e0e03fc2a385450276394401980a3090a462636791878d321a6c2e05183a2ea38648bd9167102e1f44410917d230646161c88e3ca307395c11081c505b20f8c72d82a523031c543b98e54a2cf08848b3517f8d2e1bf28bdd17b1c3145f68ba8e19044244546f780e9031244d415b8e5b05da45a471782d91c7a095c12c8dcb1cae0214349820d102e20643e887d51042203c048917ba20209b41858e48812338bc0748189057a1cfc30c82b70092)) (q (ReplayFast.packedGroup 6 0x70c0f6865f1caa3964313870f097e38641a9835d1c7a392411b827b041912fe0c780051bfa060411182710d2a082440d88c31012065c01a90b51bdd108617d818f002e0aea103c33f05f6063c30687390386396c0318ddb040e38641a9892c840f00146fe8631030209bc1118087040e206c46188090842065c71e82e7097d17ee0d682fb031e17ec30690f9038517ee0c782fb0571083621083df100e083415241ad831e38340d68275220209dc1398ddb1cb23924049914e835b00146fe8181035a231c40284211c7a20343f285fb032d1f960028dfd0c621f9472d480d831e00146fe82210472088c11d8dcb1c32395c04691448fcb00146fe86270fc917ee01a84bf806237bc0ad8dca884300146fe818106ea08dc1718e5b0842395c3168197221a00c425f4421831e1ce487880051bfa06046758ced0c7a10840cb910d0c66189c85a8e511caa0bfc1fb804b0a8e112c20f44218c7a00146fe8027007200d40188e511bde372c1fb8547084106b670681ad10810f0634886b8835b210c40b880d031e00146fe818105da444417c81ad0c9617ec2fe86511c92000400180571cb2376c88d81970416201c70c88c90d46024c411821f067e0d4c71e83df054a0f0438387a70df9446e0c780051bfa088411c82370446372c71e8e19011a0d4c10b48419c1a063c0028dfd22360adc15d87391cb621040028dfd067e060488e8e1906a60b8c71e511d902e203410482070bfa000c0d8511b902e063c0028dfd01d237bc88e911b000a37f488f8841846e088c420511f867e00146fe81810412448288ec0051bfa03a440b880d1c1a06042fe81b10006447419f911f224338641a9910ca23f06041118206a23b00146fe80e91bde063c88dc2b90e720b9c72d51138e0e1b3a888c0051bfa060417682fb1c1a071c0d750f9802e0ada878c2fd01d60aea865c58f0af942e6330857ca16f012c878492d831600146fe8e3d221a0b241718e231cb60bec39c90b4914f230c45348b58d2e1b42456c1450286009244ec81b1022443a3e7c7cf0011215e031821b0c16070a3e9c7d30011209632086d082eb05d406248198c9a1fde38786688fd31a942e047e387ee1086258842088130fd4317853508111f560c490b68fa312b424e85c08e6704a435fc7e30fed1a3e2dd84ba834b062431d81a48a8b190426cc18903490f9e032857c87170fdc210433580d215f20cfc189008a095c0cf40918d260614042848901210ab603181be841b232441141a7837a196472a41a18c8a06760c481a08123444c105400583120e2c002833f0122069c110820d034a003c1568e5b033a44d412782591c4638641a28e3c855b02440c4820d034a01246f780451b96009c00781a704421f5c728838b000a0cfc16982e51c4638f415b824b04b245ec70c8e570d1e02142449137041508360d3822101220e2c00281890c8219141068e5b1c320ab46e582571c7a0d1416c8e230d7e38ba156c1a704420244320820d1c3218ec72a8e570e2a1a3c30f87d71ca200cc04284890fd21aea0d3d13301230e2c002833f031202440d38e2f2252388c1568e5b05be1512156c1892249069e048838b000a0cfc0c482ad0c8a069c0078049226a37bc71182cb1c7a0cd470c83471c920f9c1ca433583120e2c002833f0c8a069c00791351c4601246f780451b960134006821d0d3a395c120892c855b02441c580050312396c1568e23066a38f435f82e51c3213646f742ad83e6395431181e51c1a193c04881c5071600140c482ad05520b4c6f78049034e19043238e571ca20fd426c8e1922021a4c0d785ff101e232444d44d9a17201241c58005067e062410e808d2316448a19ac0910716001419f833509b115166f7804901d2069c30282bc866b02441c58005067e0cd41ca44d983124442048c1c5071600140c482210a8a386426c8e23012238bc0f281f31c1a440472a864f0d7e38f412b82591b96395c04286930c421c548b8820a8d7f0cfc1a18e4905f20ae415b873901d2396c1728dee81231364711838b000a0cfc0c480911cae096471e82d705b237bc72d815f81d244d2048c32309b2388c2a28e1904420e2c002833f03121a4c3998e3d04ae372c042815f1cb60b7c6f780e9056e45ec105881710321f443ea8821101e02420afc5451c32088426c8e230e6638f412b8dcb010a1a4c0e2838b000a0cfc0c48739057245ec10588170fa220840af916289b3151470c82210716001415483451c7a095c12c8dcb1cae021434986bf1c5e0b1c72d82c51bde0e2c1108545000a0aa470c83451c7a095c6e5808504b2395c34986bf1c5e0d1c7248199033606246758ced230a458c0f48e550c421c5435d88ad0fa2205c105826f04e2376c72c80630cbe070c189831521f21d446758ced0c261eec382877509b215f235fce19038a07940f98e0d2202395432781af22ba082a2a2c199044207141c58005049e092c1268e571c7a372c1bf87331c460b2c8be8545059a0aa46f78e2f1cb607940f991851c1a395432781af0c421c5440a86bf0fc31f8445a4733871600141bb81c5067e062441280e91bde0b9416b8e5b1c5e1ce40f281f30572383472a82ed05f21cca412c38b000a0ddc0e2833f031244d415b8e5b05da0b6471781e503e60be47068e550e673924327871504e6209415243e3918e) (q (ReplayFast.packedGroup 6 0x62c0dd454f8a56153a2a5c52b0a95120e1fd848288370fdc20d441d87ee107226ec5e709b910de1fc8436843f063410f4219831a086210ec18d0439086e0c6821a89bf179c26f44db8bce136a270c5e709c1138e2f384e28f7f17a43df4dfd800a37f2711c1a71c450af60c782bc857f063c15f42bb831e0aea15bc18f056d0ae60c782b8a16b063c85a51d7878e475a8dac763236944ae0c6912aa18f17ac863521d8b2e1a143c041778bd605da8f3c6ab07fa027424491e7166547d68fa8a14a3f347e4092521b81f20492440c5e911014866216857ca42f0ffc221521582ca1684262521388ea122a908cb27241f0424047c5890bba04a48e2808ea41b11dc25d47338e66225a905c0710241482601d8078a40f179c215857ca40b1e9c3c287cd0f3e1a14901c7430f01480616f82e71f5d47fe8888780a3fb114c2be51fb878e044c18d51f982122c9a437c89510dd47de42888d28d1b18ec3464aa58b06111422384230ab210941ff87a9166a2ccc36c8511154947d61468b148be717742f951f38bc604140b351e989de47a28f8d1c3025121864628860a3df471409047f38fe6231442583e491af23642f088d70f5547b63c485e107621d643d5511fa23e15542a990d28a73149c29c51eb8b6a15f28f4c42508891f7600488890fb9459e2f19166a22f063488b5159820a049285ec07102512a9e2f183bd2179220627284f70a022cd45538b3290a3225444047ed90a21fb2438c8d910e104ae0c69158824304ac2aa812083570eec0d551e78a3212e28f2c12523c7470c42551e18aaa154c17b45498a56152286dc52b21b52a863b48aa1236506ae0d582f6a3bf145422d510d8bc644328eec39d020a44061f291012289476e466884895431e3c1e481411542475a8ecc3b721a7178486951638bc2458a8ebc5eb022605040bb51d58af215dc18d51d388ee1702551c0ad02c10c662ee85c90f0a2a8a18bc3170af60c62869d0d302cd47462d585ad06d947361bd83e4a27f14ac89f483d919e20f28e5c03b016520ce46c8832910b2364442855ea33f1d8c3b3861ca27b14ac89e51838b4645aa427c851109d224e449837b2305453e46f8875917e21d288cc07302512aa62f183bd233d2a9e37a842b154b11dc26d4aa38f5645f42f94aa1a2320dba50aca1515461f1c552817d23952a7e07c8122942b453c5548aa10f922a9455387850b9246b444588d911ae473450a8a9f232f17841df9196a39f0b7c09151cd82f22a828cec52f0b812a868ce8aa0a3970a8c55051c98a6214ac07f51bb80e6048a8cfc785237642f23fcc847109a236444a87f91126467c0b35167a2ce041444b8167100721444014835918a20d28e3c125238b223c8e1c8c50fe547063af875b0c3946fe2ca91bd8baa46ba8ddd0d122d544368868166a307460c1f251b9908e213446c88950ff2224c0b3859d0be545861d2916122e1453e8a787c5154146462ee81330be2222c46c8105076646428c9d1930ff146de3c6878b0c3946d6297878b0e8146ce2f4878f07961efa2a6c52b0bae15328d8c74b224946be295854c8a93102c2a451ad8bba459a8d5c6350da146a62958548a34f225444951a581d20ada86ad0d50249020e217857c810302040058082a3471e3c1ca51a18a0e023a8cfc5550be546761478a9ea337149c07c853aa277171429381050b12178c89d51998f0e0dec3cf512f870a44ba8cbc6dd0f59465619382f4a23f178488f519391b2222a8c8c7f902cd463e1bf879ea23f17cc44588d90ff2235c88f487b865e21ea891c5850a4e448a41cc8511071463685f918b87ca46164499183912a21328c0c38521f121ee2938585020a03e409287ef0fe2236446787f910f6059c2ce853aa2fb222c8bdc8d911ad45d63a19124a2e317843ac83a50f5545b609482d7024545ae2f08759077a1eaa8b4c59d0f3d453e3e0914f1549459e2c485f2a2c71eac8b0c8d711b2211c1f2515f82661e1c2f1810b05520ebc1a6883d119e1fec0b3514f85222a7a8a6c42b08dd452e873879e919b233c46651258b0a149c2e29124a28b178c1ce813302cd44ee29d887b119e1fec3f8888d02ca048c06c85f0a24b03e4892513785520baa899c881112a234c3cf485f90f6233c42f512f8f3e439c85f512985520d3243ec8c510f9449e2938581224b14ec87590bea24714ec092912190f6233c3f8511f82ce15743d550e7a1ce233288ec52b0e9e1a7c30e511b864a0f92888c7430f3d200644a8800a21b0f94880c7f911b2211a87cc7850f3d065e01c8196a1e3163c2ec854aa1b7175c205854aa17311fc86d4e55811a445a411c18b1caa0c242be8661104539560c581bd1ca31d7c85c4e0d8c26185c07682bc8feb22543fa4def8c7a1b5204bc0970b81069e0d38ced9c5e101e0028dfd05aa38f40028dfd05b6101a675c69d043124b630986d082bf063c0af48c380c215f2140c0870502082a42cc173079d210e3b088418b2e1a2c3c0482380d206fa40dc0930435205e0c78739057520360c7873f0575202644488588fcb0f8c40245fb831e181415d44bf894212cc2e0442185c60b9c71e840782a237ba1e0c709078108362178024840f021405141ad87ea14d420341a7800a37f40d681c71c1a071417d818f03b2069a0d6c1ad0bf60cfc17d818f000a37f410384210376) (ReplayFast.packedGroup 6 0x7140798b370a5617642c88e1723ea1a1c2e485890a0217c444791c3111a21a444588710bd603dc93f840302ee02d42138b270ec24a12213c109064e04a2201c5c90be2222c43885eb072e100c903857d166a108c3e0892a88071d4c3ae888081ef47d4036922d08de0ff4211842b166a11d487280d1098903ce8fa85c90b122ccc28085f1112e1fb44478861111a19bc38381c5125224942ee8b3100e60ffc29c8537088e110c07980f70e8e10a421386690806228c05a87cf013e03922eecb330a02493c29991f50d0e17242c485f1111a19bc44588710b2e4a1c03b80750bba249c0bb80b52182119c211842b25054306343838b0c02190c3238843038607ea493c5970b9216242f8888d0cde0e5c8cd892692572cfc23a90c0924f1e043e0875311030c6459f45dd8b2e15e42bd84670f02190c1c5455f8f562ce459e85c90b1247d4493892b0abe141c27b8b31166a1a242ee888108ee10ac59b8b3f09b61e1436c85f3111622348bd866f0f521d64593859724f6210a2eec5db0d12102c2c785dd08d52a9623d84b68abf05fc3d5855f166e2ce459e85c90b1217c444791c30bb647d40e2892712562a9470bcb3100e6385c9408173223945968fa83230672484288ecb3d0b9217c44478861111645ec38387c1167e1e148b284450886189458a4e179c4637f420382cf02412a962c885db081648c42eed0db00ee01d40a792288abf2ce459e85c90b1217c444b87ed111621c42ed813523ea1a1c927855f016a1774598807301ca0274552805900f6010425b847308ee2cd421284c4954b001410145dda49e47d434385c90b1217c444b87ed111a2334337859724f24a1c59f806d0f0a03942ee83fd23ce119c3cd857724051776446866f2371157e92791f50b9216242f881c51c2e2cc403984038a4e17242f8888f10c2222c8bd87070bd617743e08b3f0f0a2a948b2844308062c540bb81010226157c3ac8b26962b1e144948925072e0c643d68b150eae1d5437187df8cd21f7c4524e17a3ea1a1c446866f111645ec2e4858921be49e459a8b3f0f0a4a1c03b80751c2e4472943c597245a11bc1fe8577240614da942c57d240e108c941d25b16694a065988073026a164493f817700b2450c03d527f8202044c0948327164d1eae3d58b14a4fb18f4368527b8e86119c1fe8536a4f3165c3ae878123371d0c8cd527788f21702675c11519d549d64709273900205aa938c0cd111617ca875d0eb0a6d45f68be85f2a4df14e4936c66f111a17ca935c4c9229e1eb2934c5390cde22342f85267821a0092932c7850bc1498e2c482aea477165c345923b08d94986321841ca4bf11dc26d525d8f120ebc869525b88ea131292cc5a10989495e31390b2a4ab17c4875853aa4a7043407752518d3e1bfa927c5890b8a03e42f891c523f1493634888878fba221a925c639083949268908122a2e706d48b9521b820a486a923d247025143be02690eea48f470c922c88f055d490e066924191160aba91fc475098548f63328202a47715dc3c051f9a3ea0c8c19c91f8a473167c3d052378096107291ad155040548ce36e83bb0f5d48c6205922ca45f12642e0522d8d1611aa915c785232d48a625b80fb08f6009290ac2d51f9548063b08780a37303e429c51a18856119a8c8c32b241d45962118559084a1ea459a86d909c1450e01e80410a9544be02f857ca24f10548d4511d924e24ac3d687a9072e1d6409f8113164d43f63a186ab0f3543062618e178dce2c52675c10f00492cee2058549097212dc31e84790da1236627586af0916130c4388866919f012c8a148c98e9a4472463c5df242923162e4912e918317748dc47f98bba1fe209fc5eb027d0dae0c6836a83571d640d548bf8b12464243dc5c5224d178e2f1887a812308d404848bd864a4302093c585024d22de1729200915f17748d041978c66065a42bc18d10ad0f0631083c091570634675428183060a0244fc1cf21f9225600f91648f570a3c59d45f583a6385a0b4c5e302d10abe2ee85f4830f061c15741b1830606c20d7c183035d082e0c2820a84130614104440587ea101229ec5270a7913162ef84c48a77149c29d45378a4e14da2f0c5e10f5505b62f1816c82cb178c0b2416b8bc605aa3d6c5e10f591ea62f087a88f6317843d844cb8bbe132a264c5df0991130e2ef84c2898f177c2634865912a21923efc8c90fbd1f4e46487d290ab232442a48079192201a44dc8c9115d21b645f886c8e6b231439a455f918a157a417c8c5105d21a64678868905b233c416483b91b220ea422c8451179222642288aa90b7211442d47eb91121faa2ffc8c70bfd1f3e46387ce9133231c45b473591821cd22ffc8990bfd221e44f85fe8fbf226c2ff455f910e157a004c7df00111f663ec8008a3b31e2409991d8a44f193c0d9c1830365489608581678bc6059a911c5890be317742f85221803a0af22a4c58f0bae15223d7c5e10f5d46960c791a4a1e314ac8784409806e102240dc18d1035210e19c8842855b062c1564e55831a3952881c18d220544d60c79134a43f197c87d50f7831a43da871c5e721c5435e0c790d68e070634381441987ee106220fc3f7083d1d06297874086b306341ac40ef8a6203ba0d1c189034507060c581c08387062c0e14217831a085a0dfc18b037d06f60c581bc8377)))) (q (q (ReplayFast.packedGroup 6 0x4c2e07c930aa44b04dc24185c0906f200441b51238b9a448a86ac10b21aa4892899d1330a754ca63c687be85d714ec99482eaa6c7085c9ab47e7a25a1f9a9b0c5850b9a1d2c59f935f90fa23448c7535d8d6e1e82881c25f220609a29add329226d4d5e9ab8223047208dc7575357a6ae3a3411e8f9aa6b3088c11d823720194d5e11382251d254d5611182391d754d4e0738116a283002c8a0535180924d3e3229154a69b003400e80fea63b4c74092416d816a05b29a5c10521aa47ca9a4c04b07154d1e039808ea68b166c2f944618b9614ea227c461089e15f232ac6570caa15f29a1c5c50a75235e46b85f0a683190412d9154a67f471c2f7533d8212049299dc3ff0a7147de8fb90f8a6731cf485a53378e7242d299ac36d21ee0da2999c00d04354c2e2e6930aa6630954095532f8b3a166c869532d84221872995c04301fd20e641c88e2a6532144418513786fe44da3fac7f502494c9e215851508dd4c9609d92e8a647104407e90f0a6431f8435d48d791ae222a98fc07114294c768e1888f217d4c6e2cb868508cd4c2e084874b26154c6632c81c2a62f0acc3a85315801a01ea989c8cd0f3d4c46049802490af024c42b530f8d5e1242986c4d30a45209634e8824945f03cc0be8a2ea6170c9c89153098f120ed42f05307a52e04cc1db87890ff61ff441e91c3260b048c8b68129058a0d32981c0f926030c9c09252ffa23a222a97ec51109bd4bee02e9208a5ef42d415d8161003a003c0594b5987f61702517d2f701e605e451787c916b22d7c51981050f9242fc5b3888b019a2c7c97cc3bf25e54b6e3e48b5ea50317142f851658dea136a517c0f302fa28ba5abd0d10f5d2a7e0398a9e945f28bc07992db16ae2d848b28b4500e605e49408a30a5571d2c8c74b5da5562c4a5a1c57b02ed28be8b292db01e605e497b92f916b628bc5a18b5d0b92142c85d810500e62234447808f119a470c09182df22da43e297cc0f302f242fc446866f25f22cfc51a5231876a48c297cd0bf111a19bc44791c3020a03e459f812300e62d1a97bc7c501e54bd61dc92f3816e05aa978c3af0266222c0669224a5df17041b792ed8d4e026410d4aa7906e20d440088dd154d447e09983b70f12447a975c04522a94b9e03b80248d0719e4341861ca5bf1a5c30e516581e645945ab8179145e2d6c85d888b22f61f145ae922b1635459607992db07e245945b085c5217e05e4446888f146a19bc8e1810501f214ec09281230e860cc496f8a14a2cb4b6c8b2518f8f0e463a8b2c0f322ca05e459f8a3110f245ec3e292e716c54b9600692e4a5d31e3c1b652e7a4562c72972c5db014e22ca952c0b9254a131a971c0e502ca02740968160a5c302e40b252df80da0474950923aa5bb176c2e0529782664a5a96dc5850b122d5a8b2d165217d4646038919090b7216c40546f78df21bdc30e52d98c7e107296bc4370af94976085925ca55b4ab40b252d588f612f2969d1a70be54b463c787bea59f4a540b052cd8aee11ba965c42b09b54b262cf8490a3eb1abc8fa848aa58f469c91152c58eb61d02961c04708354b062de84baa57f190c20f52bd817205a2934c5c50b0213ec1ff9268a4db49b429d52bb883e18fc25d527b884a49ea86cc51121b10aae2ff82aaa573464c2f852b785661d0295ac75924c94ace340861ca56311dc27152af8c8e0e2a448c87511214ab62ad84c4a5570ebc0999224a5531b6c953c4c9098e156c952c5a102c94a8e2158520a5430ff429c529f80ba07ea94ec39722e54a6e1fe848ca533194c37f5297876e47ca94ac04708394a4e39f90b4a51f47dc3cd4aa5954a237a946d14304051f3e8e187cea517022405944038a2a100a924d2490a754a06082927f81f2492459f523590c2110a8fcc49123eb167c3cd5165911a19bc59fc5cd25152cf60898769079a0c6a59cc3fd01e2152a59bc55b02512cc62dd84bc964f06dc3b58662962b125c28f47ab808201ea079d1f9166201cc07985f916722cf42e4928d166e176429584e50b120abc44791c310c22234466888b22f605fc2f587ab0e5a1c1c8fa81c50f8216448b28b3f0f0a109c93f8b270ec215f43c084230e861d3c22284430f360ff4315854b162a03f49409234a3f34a3459b858f01e617e42ec852b09ca2ce42c482af111e470c0bf85eb0f561cb48fa928f01e203f48fc929122aa080c036845108b249fc8d4876d0af94a462c7874f081e46a2947c58f0bb243c48d78643082211643bb9234a51b2cf407985f9167217142728589055e2234337928b81f21d2c29d52898ed20f343df52878d161a0420e525d82664972942c05900f54a0e082927b8172231a93cc8750ffd020e0308082a49f03e489152318dba1eb2914c7850f51484605a80e4a407448409051e78b3e1ea28dcc5a30bc1466e04580b2a3071fbc88ec0cd22f62a9e8c18aa6a183187470bc47d0dde136a59ac6910c4219ac35d8b3391362292552c875098d03ce07987c70f5524ae1b385c0925302dc1df816b21a21782493c14102ed249601e807a90bf00ec25b4447888e217c29b4881814e2a92439c093222d1f3e3fe8873118d1d1e2c28a9e8bbb0ef493a916a8abf156c22144298d3e135c24144038856137207bc6df01763c92079cb39167a17242c4855f166614042f8888f23861eac0bf813523ea) (q (ReplayFast.packedGroup 6 0x42c97a45298a521cd2093c327024d0d2e321834aa8f31e148b853db88fe4f6a59fc093042d22062ed8880832f161459f41818302065aa34c73d0c26183437f873f0f7d4ace2c692b2907f0d3441f883d1002236ca34538989c2137c2199388a19714ac86554778a561764a3ac5c10853025421448d988ea173c46c54738b1216144f5535fa6be51cc16c82e31f6d51ce82a909105ba3f029afd06f1faa0b5484851338e9644ca29dc5c50b021d2c9af853aa8e316449ca546f8b1a17448d450a78f2a1702852d0a50e16429aa36d3af1ed20b0c79d546b8dfa138a6facdf5141e1b9c4a94df58dbe1b6c4ac489f9bea227c7ca81d71c1d51a60999467876e51962f081678aba059aa31c071011d51860c893bd048a08c21b0c3610b81517e111823b20014af61db92bca8bb3b4c1148eaca8b70fec1fc9164a6370fdc1fc931aa8b31644a2bc5d90a95417e2c8854aa07f044c18f4fc7a0be3f1c161903ea8ab27644e483ff13f14a3e2e6928f0a75514e28a91a0a56717442a5434b8a8e107a1a4c34b0b460d223d2c67725651e763ce859b0f492d3e2f385eb168a28b405d8a22968b02e405b8b189683179c2f28b41169e13cc5a24b4189ee141c5a05243a48605aaa28c59b0b46459aa23d4471ada08dc69f5447844a511aa22c00b002a02ca6a9d445046e08fc6a9543ba87633723f1c0470c7e1f8aa27c4fd18a14f162f385e5278925564aa89570c3934361d98a3699e333c46828cf9048a3432998c18f031a0dc265fc08d266132262f385e90bca32fc2838c88a89b1aa430e45f5830617d2a25c05d00f151269bb8668a88f088c6a454459b4208ec6a453c3808a4f0a0d1c6030345510e0468216a88318eca1fc045034550f634a8208a87719640de5439a872341411b8cf8a87308e411e8d48a86f17ac0bf5435826647caa19c6870f9950c631d81f5007e068a678ccf1048e090c6d04d4f9132228a678cd490492354a66eccdd19e2075c6a74cdd83b23372261c4750f0a130aa17c46500f9506ea0d8a7aa85b0edc5ea40918c560242a15c693041533760f18cdca8532e74a13cc810dce31aa92ec3bf1839363605c8b949ab71a4435d4d3b9b1a356c6c681c51a8a07340ef8d3b24ba33726adc1c5038e07540eb8d5b24ba3392a12c05d0375497602e8da58cb206fa510c6dd0db62ad250cca1914420ee45644a19877e0eec50c4d618eb2497268ec70f054909e613c827b1ac109e668e82791b49508e1d583a5073e293aa10c5e90bca1f32a0fc3bd07622972a0ec0552821506e1d78c1c9ac309f413b8d1727e63582a0cc2f1035d06ce02a81b2a82f1a5410554158e1e504e326866a850b015c14294118ca206c2a07c5e70bd217ac52680b9177d503638393e0a8171b1430e54058d465012a04c0930e05501e27b850b15f14a062c09280a80b197c382540395b62b5c2748ad4a80319ac9ffc88910294ff602c80c6a7f7179c2f493f98e0e1c029fbc65f05594fce2f385eb0126018c0674d8da7e636340ec8d44a7eb0b5c16d8fc4a7e707540f08d4ea7e30ed41df8a26a13f4fc484f8271202d4fc6136827b204d4fbe01590b2a7db190412786d4a7d700c485953e988b2454a7a9d3e91ea60b847d153e985960b2479553e78dce1eb29f2c6df09ea131a816d3e51eca3ecc167902ca7cb4f947ac82db1f514f9616182c51e654f8e9f182db058a3eaa9f1cfb7059e40ba9f0c6970d9d4f7e379843109b54f762eb84770a221b1c20a84b4a7b7030487453d98db2138a9ebc45f0c72010420f53d58b0e13bc2f853918b0e4e429e9c587055d48c63c49230a7a3018c3b353cf8aa2156c2f8919302cd22462ed80b102c1130e27a86db279a1ea42a985590be2224426153cd91be238443a91a7098615442f853cb8432087c0468268a793419438a90629beb07640e881e31be94f1e9e38fbf04723b729e3c23d046e3a6a9ded3c7277a3abc1178e92a77b08d49de53c79dbe3f04116900c84634f1c11882431f3d4f1e75c822b1d394f162558520a78719040d153c1806a00e40188e80a4ab160492a53bf9f7a08e476d53bd848e3e6a9ddc24120293ff629a8ffca773088c11482271f4640bc9a08ebca76f3e841148fd4a76b3a7c1208fd49f2f3e5c11482231f553e5e7fa823b1f2d4ece32087d4a75f4ebc9d88fad05be3ca29d8c2dd05b63d729d7d0311ea60b9c7d153ad844e088c74753ab9d5608e47cb53a98c8206729d3c46703ee11a29d2c4c7274716642f853278d124c9a9cec579021a04449ce84dca743171c2f8539f81864e760608024a7370124026854aa733183c30a86fea72f180c37f476783861d9c32f87bea72b17648d4532fa65e4bfe97f85f2a727163c99353918b9217c29c7ce5103854e3629190db0a414e2e863938b02ee04fc2de843309b94e2e2bc811109ba4e2623f8024a1b7163c86d53878d36120a9c2c58f08dd4e0e0778024a703010c023854aa5270dbc9498368a68301149a0537f8f0e1e7a9bec08901914c3e281930ea68f141c9a3537b8f36028496453798c0a0ae29bbc88910154dd63c488d6a6e716ec25a53718eb20c628afc37f22bd4dbe3a5887aa4db17149365253859a0bd242dc85b080904f609e9252a6db134c290536b89d24da623a84c6a24703e489152678222499a9b3c6af0f0e1e829b2c06d08d1) (ReplayFast.packedGroup 6 0x4f5615880eea46b13bc91a93d4abc31414af055eb89ea3132af4c6e71735579e218857cabcb083c26c825ea9db171ca7655e3a3864562af0c4ef18d1577e31f838aa66304ec99855dd87560e9c5e855db80da0802aecc4bd0697012c1a555d7836a01aaa52c505055d4d2e9a591590b3a5292aeac845102949862a59261235d574e969884caba3461485f55cf831e062c19055b3874656caa11c3ab284557363a191beab97073ca0e55c9831e06341b455c78092536aae2c63f0c7a46a243bc87710060592ae1c63f0da1570662b83bf17214a6e23a929aab7f0ebc8b355bd8c161b4260fcc1f0a0a13bc6194c1f983e13d46124c87990e14142778cb6990f323427a8c8686b31a741ac55bb8c2e1b42adcc6ab04825172ad6c3892b5944ce2e691329187019446151678b92459aa53c5c9294d56de02c8024a3eb173c8fa52bba57612daab3c28f2acd4b0e25292c2ab6b0a4414f8abc83470114046824d0346086aad9c3a716d556c620a854eaaff55fc446550b8d5e542aad7c08b090556b6358879cab57018c062555f8916557c3cd55a98ad61702a91c40b21b62204a915235a46a223aa91d3232a465252ad3c3952b4b1b2c05884baab4717242f955a1820a0592acfc7310af9496e274925aab3b1bd4ac8542d877a50b2ac6d58d0b81566e3b59218ab330a8c5e45585817211d4ac25597849a539aacac28f053a2ae2ac9c39102c156463b483c925a1563e31f8418ab0b05ac93c9584ab1b1e3ca59836f2b171a9c24150e589da4392ac4c4710b81561e36c92d0ab0b13b4262558385fa15f2ac0c559247d08361fc820caaff23343ce557d85322c8aabdc073175547e643488cd23f155e62fc8f24aaef0ff42475575841e0992ab9c87908c155c62c6956f82a244f2ab6c63f0c6a119aab5c6d909b555a6078913caacf0a8c5e75565814a33aaab1c6af0f3555861d98b9eaabf0ff43a1946eaabb1ed42e0555b80e62e42899c0f9226555663c2878718394426884836aa6bb173c9ae5557aaae2f2414f8ab8aaaf0a2c1488b04aa9b16acaa65555a4f24da2aa9c5bd02c1554621a8662a93f13ac05e949eaa9f1c0ca928831827217023fac7f5106155362df8160aa970114a6d552399d6548aaa4cf531f5e40a41678f5eaa8f16d427141c19ca20702a88c6012a2155167c687151f11429e30c861507f6429aa35c60f07f218541fd946aaa87138c39284dcaa830224a9e54d7a9ae301aa9fc2cf208154f602c80c4aa770c7c18b876505794abe02692aeaa73012426c4aa7954e0ef417a5537816e0592a9ac089018954ce30186050f2954c607482bca59f17642a7913f29e24b3aa97d29f00ea080a0dec105125106ee0dd81bd2a5b019c728552ba12208dc7ea51bd8b1a46f493092b2aa5306fc033831aaa4f05342e055258132087aa91c42f2195548634e821caa3f06240c6825eaa3b0b247dc4495831e0ac40dc448f891e166424a551baa2a18fc2e087930d9d492e22b924aaa3303a418d551782761e3c1b755158c7e1a6c36755138d3a1b3aa88c60b0d9d543e34e821eaa1b012407f550b8d6e2d9aa84c5690635541e39b8794aa0b10bc03a846caa0702e4262550180b201e2a7fc7870f0a2b42a7ed05705c23ee2a7dc317063e043c15e506da0d21c3c83654ab83f652ac10154f98c86011c1c553e3a7c63d9c79b82c31eb553de187830d0af953d63c38785188553ce2b185c0a9e318f431f854ea9df181430986cea9db11d427486e7279a1ebaa75c6e701764da2a74c64122a943561de90d4a9cf023405954e381f603f413482650336084410794e329295396107836ea9c706e43b29172a9c31adc1c4879ca9bf180426c54dd836e0802a6dc64509b1533ea6783b7077e2e22a67d4cf188553662ec94a9a27e52a2a6bc3b91799535621984e2a9a717642e054d18bce10ac86554cf87662f32a66c5d90a9d4a7e94f8202a9970ecc5e954c9876650d2a63c07317dd2fc60398bf0a98b01cc5eb54c3a1ce463a9aec78726b95306361861ca53f4a7c03d535d87024d72a5fc06d011d52f635b80a109214bce08292f292db042499f496b92d625b401252a388da4a8c23554bb8f0a235aa5cc63f269152de02e807ca1d713ec1ff90eb0be152d69f093290d9d52ce2f4878f22120dbaa58c3fd0a9d52be1df8bc2a95b03c48ac54ab80ba070a9bdc8cd10d2173c35b937aa953454c2a752e3820a03c408e92e2a94f4564a52d1c52359528e2d18168a94304148ec542387460e745ee53c9a8464f24535549f8dbe4da2a4ec5930a264532a4dc5f920e1416e2fc905aa9330a7414c8a14a3bb0ddc8ee5497875644342d19162a1ab042409290d50fde168c8bd916aa593166c964549581f603f401254938bf2420aa48c5f920c9523e10e860322a952361fc852d0af9489600e853124494ede9db823b04464092a45c241044e406aa44c13908fe026aa43ce87047639caa42c18f03160c72a41c2bd06394eee11393baa7930e749e454818c720e2aa3fc7af229e4da2a3ec90b121a0092a3dc7690ec60aeaa0fc6af0d6e28ca99dc5cb26754f261cc839f14b543d687a93c8a2471d2c89153678b9e4d9a93fc58524fd10a62d484288bbb042c2ee48c58e9623129fac3a5283d48ce3ac9232a4ab171492a53ed8d3a4fb29d8c2df27e94bd616193b08e6b))) (q (ReplayFast.packedGroup 6 0x2ad45a28397078605ac5be80bd17e12d1607d80fd0b1203c4a538323020a568c44791c302460e3c44688cd111603342e4813b2b922bf435586cd0d8a1e6c2d1878302ca0dbc1b680b5041e4ab45f882b32cb606e257ec14f020a176c5a28b5519e22fc4b408bfb15fa58440398aea97f70e3cae494e297e32fecb088bf099e321c406680bd02ca16849f24b55871e57245868c0b141e538a5a2c38f2b922afc4ac94e316f92ad62c495a3111a23342e487850f36288635583eb0b1203c4a538323020a568c44791c30246053c4458871019a288497c8105168a2ad4039961115612d161c795c90b2214ac0a7813b0bb609a40cd8b450bce11dcb0885c1097a56241fb8b50968b57244a494e32cd928862609667168a2aec51092a4968b0e3c5a286db25492d16ae4895329c62de258cc0fd0b1203c4a538331020a568c44791c30246053c0b185ed02fe0e3c44688cd111603342e48b19168a28545aa90f90f3e2c8c2d1953696ab16442958323071e04ec2ed8743058e0b74a3883f7082a45547d28d4907d6063c5a892ee968b058c2f6817f071e053c2c480f1294e0414ad1888f2386048c07e8b19111a233444580cd0b9204ec5a295d90b461e0ca288165072e02d41b795e10bce503c3808278968b03f409d878521f21e843a182c705ba1aaca38841522aa33c49de8fa506ce578258cc33106461624ad1888d119a222c8bd8871019a0e2416c82c105aa285458c8b2316ce142c03995fd169258445aa4b198b2214ac2e4813b0bb61e145a2879b0d562c642f384772c22170425e958907ee10548aa8b51031e3eb25a8c7910f261e94238875f0f012c6658c922b16a132260b185ed02fe0e3c2c495a3111a19bc0cb88cd0b9259bc09d8891191228bc1c4931f1a564a7c1438bc6a53f1624ad1888d119a222c8bd85c9265e1e145ff87a107860cdc35894af209d34ae1c485db02c2029c44885892b4622343378197119a222c06685c9020a4a7c16f8bb91a5611dc971531f871256b487c8ccca5c734a41b585c11e8a1e0c11487a0a53f1624ad188970fda222c06681630982032c05c84f725c63bfa644c5db0276058c2f6817f071e058405688910b12568c44688cd0b9214ac86d929f20be1534252849f0e864c7c87c879f0f0617046448d98a63f4d3c0b185ed02fe1624ad1888f238604141c4916d00da4c7c19d9658a53f436c2ed813b02c617b40bf838f02c202b4053889109824e342a6934f09ee59cc1f583f10ee64cd494f82a7010259d47114b458982172487c966707122d1458f84f5255157663cf87a10e861ac42a495d8ad030fec1fb84bcacff1aacb3ec79b05b21e82b3dc2b3092959e63c287a0acef10c492f5675823a58341708fb2ace71624a538f6d05aa3cca8e7d34f06460cc450a8773253d32e68e7812897732ee497c8cb8ace303747365667877e599ab37c1630bda1f240bf566d96e64be45fd566b8a6214bc15d56698bd21e3c5ac84bb096e18fc8ce4bff96ea48ac5ff5647817a591ab33c78527ce49cc47085552cc3469cad15273a7ce238405e9272abff1fbc8e180cd111e5982af5c43109b906ae19581aaa9ab11dca6a53a5a74a05aaaf0c5db221214c429585b5269a03fc10d804b2bfd141628295e118a5141628295eaacab01c4b2a5665877e1b74a2887ad11c2598e8d388012cc346b42ce91f2a65f162408283bd0eb24cba902c597240915362c8854cacbf1624a5352c7a58e2382b2ed27d0979596ea3589e6acb31dcc1015657ab4658dab2ac32b025157e608288970fda223c8e1888b019a57e40945653817213dc44580cd020a59442ce8164aca3162408288970fda223c8e1888b019a01c4afc9462ac9f006c01083f9018a137292cc871019a02e40b581690ab64962b26c10502d5592e2c495a2ab0313a4ac056498a0e312a8c2d185055d158e2b085632211590e2bc831e8cfb19f4b215597808a565ab23c3a702d50ece1d98bd4ac8b1e3c09d85e906de442472a856d25a149c62e392712991363605b8d8cac8719cc30e564188f6026ab1fc6cb097611e4a928264ac7b0a8cb1dc28f17152d662968b58ac7302dc5c35637a17e0abc2858ccaac6b142c64b563389ee3132b18c5070a16314ab17c65d0dfd58b625e84b908ee148ab15d09104524042b14c37d1835589e2e490f8ac4b190c25e56238276058226fc47709bd588628582aeac3f17b40bf55938276564aa52d5a3294a2fbab0ec7872c371724ad19619a1ce1e82ad9c39d2b6556a623b95a909c5585e0b1817ea5fb11dc97e53dd8a56179c23b851127be4f728e9c5e723a54ab627b80b910e203342d1859f2559585620b854aac271cd45ee561188ee1434af952478a0e01cc923560f81724aa2b06c3f120a1581eb038c48ac171cd45e95609976e532461756058bb65812b03d29729922f4ab02c5bd029212f2afdd5fb2549580e33584052c03215445252a589ee4a92953c0b9254d57fe34e84bcabfb02dc36f92a6abf7156c26455f9a5c6048aafbc5db01621b341348647097957d623b850d259557660398c98a7471ffc066887511164e8c26255898b7e16ecaec8160a7bb4f74ac4519d8c3a11c48ce55f38bb6102c86d814f096d57c643895ef9116488aaf6c1332b414e963ff80cd10ea222c9d24c3b81f230ea8b2c4770a224592aa9d553096d) (q (ReplayFast.packedGroup 6 0x1d341fb83fd082e53ec221818b084613742be84a5022a22ca9a1c5c90b12223c8e1888d119a1e6c3d0967d05ca456299ac589111e470c44688cd298a32e48b6962717b549ee066810525f2307c5c28871019a583c93d8c24a17b0cc485e531f9842065c61353138b9232e48c752e3826645ec066878928cd49e605c95ec958f03349718ac6a39f02e427b91cf055e16742cc855102d249e4a8152ef812656aa43bc55510ed4b8e05b94a2a55b16749114877817221dc26352a9817213dc8e79223072e222c3df80cd10e21b64afd526d8b020b5c16c926ca54b1b2c25e52a196561cd4591529f8cf61e0292ad3d70082107c32187808aaf05a40b585a30aad48ee28393d2a39f13dc9119259111545863968727097143f6365851909753dae09d839111213a4e21684669a5703e492a4cf18b1204141df8cf09a370cbc1938bea99db141c0398cec99e31b9c05e93a4918f222c9d18871118d326e8e382ae991314c407f4c098b464c4c4244bfba1b610da10ac21517e317b40b187c502fd08562f68163042a1ebe1ed817e82cf03348bd87ad0f5e168c0b34b658c8a1d42460c3ab108e2134460917b234e4d142ab4b538f0a0e145a8c32522c12d1619c8780961f09942a2825e95fb43f45a84ac7a2f603341df855725f128861208e928d031d2cad644958046004c07f427981d2543210ac68101e22884b3782150b12041466b90bb11162234447866f238645640918327066201cc6068b0f1936210c3a1934317a6333c6789611198908563408a212cde085413c81050b1203c4b1b888f2386048c036915906620c8c446866f111603349a6932f02c617b40bf8151029e04ec2ed83eb2b9212545638761168a16ec3c987912bee2bf45a9825f06ce0c5c18d8569021e1e0407f8659002618725a9c049049e03fc1588368968b1d84ae4836d06de4adc074821101fe004c02489f525f22af24fac7a50405125607887430eda12549a1804929b6066c4fa8c0119d64c5c18d427984f228ba5a0c07315c909e699781630bda05fc0788589020a58dc44791c304f2456259dc63b0fa909e62c480f12c6e223c8e1812300da0cc4191888d0cde05440a785db07d6572413c85bb0f262cec563876115fa4ecc36893570c6a0d9ca848780958f1624b1b888f2386048c036888d0cde300456385c525412cee0789351092909e609d836d06de03a407f804904f12b1e563923b168112563a187732686080c5814279a872578210ac1630bda05fc0a880f10b1204142ed80fd01f608542c88279024a4d2c8e18397111e572415784e5168a57cc948840b0a920fec23d84790e9a1874106867508cd09e619183310b2203ec07e852b265e05440a780f1020a04ec2ed816307d6572424a854928e20fdc20a8b410ec209e43c9879116a257940dc4279a56e09e224ac52b265e03c42c4810502c6151c3a7874d0ee609e43c185bb0f2612f425b84e5055e222c44780cd22f6470c091806d092a2cec8cb8abd040206dc4aa4b3ba5f22f3a24acac72526093c1014279ab920db41b790b5041e08445b284950bce006c4ab9399018e09e210ad32f02c617b40bf814f01e2162408285db042a04948e1888f055e139459d8b44842b0cc419182149683322460442158b2203f40a8814f01e2041409d85db07d6572410a8b410b6216ec3c98bf10a9251c464483f7082a1d848ce915516a21e0432c8a15062e0d9c9ab4b41ab9203ec07e852b01e2041409d85db0bda0db41b78bfb0a9251c420a915519121d841598b650aea179ca1c831f16a6148c5a093f30172346a644c589298e52945ffd1c502452fee29585470e9e1d3440b8b650b5e12f434e86d096cb2d642e0847b08f206e210ad5c90b2214ac09d85db16ca30245858a0b0ec245cca4a847b042a1e4c3c887a50f022fc62a3965c842b1d84ae4836d06de1704159821528721e949a887808d031a04510966f16312d5607c8cce9633335c1498bd28d032884b378589020a04ec2f6816302fe0e3c4488b19145e1a045aa80f92c6e222c06692f917892d562c491592386223cb2b46818d0203e414d8cca8d030e3c3408b551e5a0b741618f731eaa08ec39c8f71177318f43a84b5585b20b0416a8f3b1e521ce43a8823f0c7a3cda340c5db02760e3c0b080ad112244c49a7934122aa2d547b886811ede0fac7b583bf0e2a2f3a5aac2d9047e3e3258cc5db0276058c2f6817f071e05840568891020a436c55a8b1920be12945a2960d07e23ecc1708f64968b162492396349633176c09d81630bda05fc1c7889102c202b455a90db0646417c2a684b116320b5c08e82db1bf601ec04087732a5d2c6658c8b451e5a08ec8e74b45847e473a58ccf3705aa3dc255ad34f2b624552510c5892b4622343378197119a222c8bd8871019a59bc08285db0bda058c0bf838f191203c40a794a7064e288455a8bc70526333255ac3230b921e145ff83c30ec2572455a8bb908ee59fc57ed34d2d0212f402580ff19d60ac418d4ab5acce02e427b92a9178528862c480f1294e0cc419381630bda05fc58c8ab50e860b6416e947114420fac295858901e2529c19181052b46223c8e18123071e2234466888b0b9204ec57e86ab0f421e0c1b787d1049e3522510c5892b46223446685c90f0a28843d04ab5820a1624ad1888f238603c4091888b019a) (ReplayFast.packedGroup 6 0x1ea291fc87122f648fc2ac87a8abfb0cdc3b0831aabf7162418c55f98c021964afbc7510f014d76b3088d2a1cf161c27d935d21ce4e8241fc78902660edc41f55f38dce11d49e693e6a5a7154c96955ed8b92247e2c485f3112e213c48f55e5873e0f92af0d2770c39576603481bea39b17242c495d3239944061bb91009183211c46087f922f646e62a991b8a30b0cbc2c4918507c948d607380fe96872d0c3df46c78d8e18728dec587084a48d2057c5d1228646f2054c0a9015e0092ae1d1e70ed24fdc190489d913a0a02a26c659055940e624086a90b7e026a7d6c52d0a5e16d42db944c968301c45a04823860e208a7aecfad2072570c17182c91eb93eb6aec8fad1f8a0b4c7d24fad85960b947d655d99e523cb41668f3aab8740e47aa82d11ee540e617382e1059e40e29dec015001a01e2118d3bd046209241198e8c9ab71c2c6ad481d8fd62072ad8c815103e000e0d880030415473619491cca67b0ca499e51198b164462ad2c05926f9480e09a81769c9f480c727558d81f2480c0cb4c098b3a3022553c759154d5626abd92a30a4956063219294aaf7165c2ca8524aa6f11f42715529853a0a845cd5525802e00740645515801a5452a8ec6db281d54560498b0ea87750ec0dd55098fae136431d846ca22344448df55038a8a099489854e391a6469c94054c78e720ae2a62c5db08ee1444ad254c38c4a17d42028855101d52be049821ea94b016403d800d01914d961518b7894434d9451054a3879605043c785e92b19519e2aa855b08894f460a0878f236621cc1b747678ece4f4408881768237162c2ad811b088950660e69418a0af1a9410e5031a0ae3eb481c82d52061415ea338fc50586415aa33c2c12a39508e2f5813516b1503e438917b098d4fce1979122a7d745ec43886e72b021ea29f2d05f0ea14f3e01f81a4a79307649f553c180ae09d40d8402fa78200bc73980371d2d00be01780331e614e967da81d11f214e8e79582d31f714d9611d823704723b7a510d365047e28829b2ce9d047a3f0296bce5125ad0bde3ac82f6a5731a9410c51a18a1a4682956c52b0a5e1d4294ec50125721cd28f3c7690f7d131e26484c70ab2479a43bc4f7253a222c9568876a29f05ac0b4855b0aba16842d184cb229e1ec29a5c00f001a0d4c125821d0c260af299dc43f08094cd612794e8a63f0adc15c80170c1a070a963d2c724654c4eb188c510a1231da7afcf5f1ed20b8c79551cd87324732926c3850756247e19783e4923b1e1448e891f02fa03cc1c283ab065e04141f29163221a211c424884b0aa61d543ab859d025e04c40668167119a470c094816b21f21e848ac802900a61d2492652f78d3a206a95ec2a3163d4ade18b860d0eca54a22abc3ab22f603342ab4c37986e0edc1ce8c6c986f304c1d58c36a54f307436d8c18a53b21c406692a690ef488c157859910ed49662e49222a39f496444591ce97e32fc420b51278e9e164489351dd865e4772941d423279110a62de8428a4f71d9495b5249893a5452727c58326751a9e3539524998b393c97b44478b06111a64cc585249130eeae184b6985301cc98248af8b9222ba612c33128c52efe1db8133017213dc95e93cf2745264e205932321b6163c44080f101f608349b281228a9b15643d84417acde105c2a68993026604146128c292176222c0668165017202d486f94c9177d30a666690bf111603340b280b50172437c6614c258b12041409996110a921d0c61490bb1116223406688cd02ca02e46128cc49853335c5c2c5c92986568a4c9d11f0f120edc97185c91116473cb3190bb11c21eb436c95f519811536b378417132630a42a681050b120abc44580cd111e470c5c2812316aa59bc20b8993185204142c482af111e470c44688cd262530a62858507193115362c482af1116033444791c3111a233410a8589020a2e1409180f10a9a581c3a18c258b92463a5c2d4c92af5264e971888b2476447c2e490bb192d105eb378215082e264c62390bb0a1622343378b85187a065c6244b85911e470c4458871019a16240828597042a176cb08840b21b630dc07881512506594c091842315a201b45c0c68b08d92a7e39c875093272a7c10a89930a1630e485f888b158e2e2a4c9c58902c617b40bf8215055e222c563899307de222c066810521be02d40b2859d0a1a10ac2c485970bb657e4b28806d08de1a2c5564993842a264a54fc2152c22264c28584f71865264e2c482af111603344388ac71716583c5c24417acde08546129263111e470c20b8993187a30a40828589153d2b1e1df8ac6932716240828417042a59bc6129263111e470c446866f263e01cc0918c3b042a105cb378c2524c62234337931f00e61624082888f238623342e4899306ea32e487c4993820a162410a966f184a498c44791c3082e2234337931f00e6048c2ed95f901f258e220bc2152cde3094931888f2386223446681630bda05fc2ed8b81132626446238c29020a162403992470246109c65c916d06460cc462480f117ba56b456885c920be1d84597879f082e0e4c0589451253a22ca5c0c215184a498c445911d019a058c2f6817f020a49ec97c8b8126693096285850718492e063b0833708ee179c2c48105111e470c43085910a5608542ed83eb07de2e0403981232bf203c405a854d20be))))) (q (q (q (ReplayFast.packedGroup 6 0xa444a5482b85520e6481547f58bd21d742c8948d02025b8c46a80f107ee0f6c1fd852d02f604d4a3885d90b821d0c3c1882b1a3628044b888bd0b121fd2415c82b12d21624197882fa38e568a415c37b06520e6489b82a9105620bc41d88d122d20d3246ac3f728ad125624a89e70f8626023e5c78f0bca175409d8b58892b12544f2451b8ec21f2a24ac51b13b61e1424a899f0f3f16141c291328a371e144c08495133e0fdc1fd85d128de1d0c1c288d50f3e1e742e786ab13965a0425a80b10a3624bcad689e291ab26042c68495133e232c46a917b109e51e44b387612dc6493447e49dd8b221d84a4649819302279c4f28495133e27742c495a3111645eca3c8967112e213c446866f032e49344ed88fd0b225b925f4c32f17d126064ee92f513ca23f40828f6913021e3c2f48495133e04ec5ac85d927e6276a97ac9dd1ed2260489dc75d23661f049cc4f69892a267c010801b1ed223f44f291cd12ce044c1e68fb98192480a7b4c49523ba267a4dec785118925269d7946d058a0b3c7dc47cb8bca1654a464495929212543e5491783ea4f3a3e5d6e712ce181c30c89490ea21f2c4ee89db13ca1d2c19b83f7002603e47b48f7f0662245c42189bd07fe272c97a8f3b22aa05e41c9889111fa04b489d52f5adce259c19b894913b627943a586070c321d4407c8f6900460b5497a8f73071e0af2b73c94913b64c2c4f256e18b024c7607c8109064e4c72a53c3bb26e125264a4896702fa27741fb89e5064e16242ec905f01e2529cb7049498b221d84b7188fd02fa27744f287c513ce172408291ad1116033497c8948adcb1d84b71c5eb02265232b70c17911f95b7e2db85b10af947a62c391e8adbb3a44756822f1da55b6e5e6839b18855b661c78368adaf31b436f8b9eadab0e7462354c18d925302b69d187235500de311843f006d236621283ff11b15b2e3228a9ea19f1ce4a63913529f6008c86756c982e654f2a71c5c929c64aaaa76c0f126030424980537986fe4d9a98cce9104463ab2558c07100e62ac28f1d1a724b14656ad1855324c9393e8d294c722792da69bc84d896c351a415d4b5b83f24c641014b4b877653b25a3d1ed11ba20d41d8875923292c868f19118946b01cc72749938b82126c8cd4935926a5b2c5b04935964205e451a87c516d25b240bc8a35020a162449a87ef111617bc85f82af24762d2c5ad84e513262d1a8cac10905524652b68c76505660c6a601c75918055b3e0be80f2ad9b01b421356cb82fa2c86079828f16415b265638b20a29f13e48a756c78b2244f28a7c3ab098f1b6c26380b9229d5b16147891cad8751d49684e4f865e393a90dc32f243546ee2c591ba8f9f02e42798425020a1f3c88c56c1a7364d3a96bc5770eb6430219ac33525ad5afe3b0857cad7b4b2c04a953c835704240d556bb9c0e071c6fc56b98c1a1dac15e831aa53b171c94e47638ec60ae299dc02d2675045e00d8023022e52329adc74b01f2065c193935aad6f07647ef56b5865e5632b59c03d01fd393e07c8e4ead631624b2ac1092ca94f762eb93dc906f04240d5883725f15abe28a92caa32314048c844478b96111a8e2d1c526795ab631a871b0da15aae312843b0e1a1014b008666a497129492553ff8afa0c240e0510f8c9e19ac9ff910ead4b0884b52540183a6193c21f802d0c56530c2fa86b328015aa602281ad844244c201bc03703595a9e11090eead4b18ec97556a3844200fc89856a180b601e2b4fc45900f544fe023841d227e0e2ab4ec64f22dd5a6e02092d8ad33184c31e83950ea2176409d9186ad2f184c3a856958c8a08842c891550bb24e6ab49d6010cd95a4630986d48a7f1f549a7875127ca14fc9cd568f887201eab46c3570e7e0af2b45c5852265465e1d58166898f200c47187ff10ea02e436d84c69817302c8689196ad13163c040568780c60322b42d2670af95a0e05086b7091d49ae373926aabcb1e243d654bd88ea52f2ae8c059241124ae1b2892aa6cb478c09051458aba4992605c0b702d30efc0b44c03875253b25f4d5d106ee579252bca5726ca2fa2350c6a109052fce8c788cb11a603348d391450aaa568a5bcc13322cd295e52b87c51815295e0bc8a5702fa300c5f88bf30bde222c5638b78a9fb53f4446567f8b2e481aaf9c5c709d257cab3ac59708dd0c5e0c7818b062d4cee312933a8bfb05043c783cb06dd000e32886950506000a140c3e3228e443c2fe8280a2df45bc0d8501987560414ac24f1f9e42376c21f8f1e9c33406421f8e18ace718d4367566f8bce176cad4566da8661e028f7d1ef0be5599e161904cacc3063c0c68372acbb14bc15e565b85262e72b2bc70b0f394d961479364aca7526407995b3852e0a6c56e5139812a032258ec5cf2979293ead98b1d149e0e6c51c4b1d87320e8451d408b8bd21ed40458b1d0b81028e89c80a2ab7b04d447b88f521d90ebe30095bc85e72dfc51e83af16d909fe1a3827f05e62daab17c57d0d3e58ba58ec69f099a120a48ecb1d0f862c8c590817b123a288aa7ec66f032d3d7e9ac8fc104523e6a45bcf5f116e53f2b28c2e31f4558e61669030ac6f58dc16382dd1f4958de7d782d1205158d601288ad29c9111e27e83ff088d1bbe37792caac6305cc065560d82760d6c8844823904606eab03c2770dd52a9637380bb154a) (q (ReplayFast.packedGroup 6 0x3dc24a86e7129d23fe07b8a0091f703dc2938901092a28041d583f7070a23ec4f585d920be03c4082832f249a525c42585532bc523ee3c285cd0e964604465917b27ce253a293c52701ee05ec47f48f381423bc2293c17b01ee05e44d344c9a81e57ba07bc4c9092a03dc29384f70c2a1864307860711e624343e08a1319e22552479c8f311f61f0448848fb8f8225643e484f713760e9c8e748f389ee23cc8e78cf1075623e63e4894291e71e1427b88fb0dbe1b9c47746df8b8e11d49e6923f0f52222c2a985f08b87225c3f680e48a4f1b7c2f6852100360084063849509ee0c6430a86070d9e170c479875d0f1e149c79188f91212274c2e392a891f313dc47c91cf10ee0e5cac348f991f61abc48648f38bda1f3236fc5ed0a42006c01080c7092a185430787c50df61b7c05c88fb12122444261890c8dbf13dc6fa8f248b87181c30a86cf12fe263c479898b01721abc79140f782f2132407b89b709921b7c2e180f7092a185430c860f0c0e284c4eb899f12e2300c4aa48858c4a1f7a36fc0f70f8a1f0450582a3136d170e07b8319131d03de2f6831907ee004c1fc801b0b86148436f80f712fa165c23484670d1601e236fc1790dbe170c24a899b135e130c89d89ba8dbf170c2f683db22761f322e1c179092a1f042e484f72446222c36f899b13761e142e146df892a0c640bc86df0b9213dc3e092231116267c44791c322f60fdc1fc88850b1223e44b981090652464488c81291236272403686871227165c23648f989ee1724911888b22f61e149f59479127922164ec947912c91b7e4bd828f1281130e2e384c28bbf1b9c4894527817224ba264c49509ee1b7c1fb858911f225742ed89c128461e0c26485912352272cb7280f102f20abc445852722f627244b19171132d149e1fc888f238646ec080876d2dbd132647c86df0036125401089bf1302125421286df11f2177c29384c92475149e47c89230dbd13264e08589099205e4293892105322582293c88f2386222c0849119110a0ca429389a2910b042419488850eb226ea4dfc4f7137e271ca7e928092bb1b7c47c89db124717b44e081790f99244e36d895291f3244c009801b00f61b7c4e0849509ee17b410a817f11f201cc3e48911092a185430786fb0a46242436d8e5892271b7c4e08589092a13dc4ed821512222424b1086db111624bca0746df8632125427b8923131603dc4be89e3111e470c48988f30dbe21da489c5890b2e0fdc1fc96e512ba5ac4489868b2d9a11b24f2c6db0eb21ea24f1d259131d03de2f6849509ee10e4291831913161254010801b128203249cc80f692470c64491897b02f20c645f888f29247132414c892293b7146498d46df8dbe25020b4c0bd02d1272e2eb905e93831e3c2f483fb0a5a04ec96e499f8042006c4c0c0c923ad259e1ff90a09293402411b8f9c925f02ec47748ff851e253a47ec113240522f6959935128dd13262ed83f707f602c495243198632132445e894305261f044d748e5a446223c8e18589084d22f63e284c88b874fac4a1454d8b0243aa264c4950632132445e833f0c2a18642a687950b862392473c58b185123962648319134e05e42648789092a24041db810524e6253a2e1c3f709ee172488f9223111a23342e194e3231e23fc3a194708b87508c2ec94e302f2268a2a6c4c914020cfc30c84950632132445e8615136e1e5447285c30b8e508c4eb84170a9923962c480130046008400d8bbf02f251f245eca05142613dc19f86150c3217243ca922311162234066866f032e27e42ec942324f224423fac949275e0b1c16893a28463518411846e1a0621b84b2896368dc340c416c96368a9b004c0118021003651f2264c319099205f40bd88f6899304cc18c849501721f1c0be89af136e041427c878725c213243e189ba8993200c47187ff10ea1b6c1db854d09910fce3e187c7141d0c663fa8495125e0c641f9839f0f0e1b8445e8105026649cc8b3894e917b1e1c1cf89010b122604ad146e18a5a24bc19f87f50bca1754853859506320fdc46a91dd11fe051c2a543f3a3ba244218cc6190fea0cfc30a892f0f2a0dec24a94230b8617542ec85db063228144fc89d9239a25ccb72859711fa2724a2a918d24d204748de4319892a1fd430c833f0c2a24bc3ca94230bb217542ed837b0f0e0c644f589cd16a225a4b728597138210941ff84e7129e0e7c3c3833f092a0fdc30a80210c1e1b9c9358705043e09bc80e4319873e186419f86150f2a508c2ec85d528e6176c2e1837b0f0e0f6c1f995a3239a0c64445888d111e225c3a9855d0ab21d5c3aa887122f6233443091c3109e1eb49f388bd07ca1b8419188e511ce259490284e908ea258c26280d712cd239644b884f07ca223c8e1886107e65b942cb88e5128a251c4b3811d24d2252a497c4950fea0cfc30a861923ba24bc3c4839f121a1e54a1185d50bb628044eb95f312ad2606445917b27ce23ba4b3c42509de47a409484430c4a0ccc3ef492f8fea284a47ec39b12b122f63c486db0f591fd68ee87f5117a23f43e1890091fb1e1c1fb85c90b12568c44688cd23321d0ca38879f11fd22f63fa91dd12191fd645e87f511fa25c23fac8d50fe923f61e680210036044c7dc48bd8fea22f446ac7870f3d22f61cc832902f61fd4500837723191fd63fa87c113e2) (ReplayFast.packedGroup 6 0x3cec06b81ed1a25407666f901d2057037467d501d99be075c06b8d131f2240746ba8fdf03da1c8c9b641ed9aea337c01581d70c6220141f18df51ad235e47b981ec9fbf35bc1108fdea03b075c015863101ae344c4058889100a0f8c31394151af227346ac864f0bea0a4c3354f3b9ade06447078f3b04c53e467c88cde9fbf121425286331ae13e569fb8d789f2317e47b44f7384ee572a7b4c0e31ae507b66ac81ed28993cee2958439087e35c4251958e8c6335bc1108df51ad242cc31886271af61de46ba452d8ca614b2707c52b1c1d3c7629585312d653c361809424805b10fc0164f078b723a362d381609adf37d46b48d6f0eee35ea6b7ce8d047233ec0aa8d6e9d1b37d46b4852f0a621df46ba81d9142a0ce415d82d11acd35be6fa8d691ad608dc1f880f307be35bc6fa8d690a620b241718d671af60be440b452d8a5e14b431a92de9cb31a5c37f4e0f887210fc2208d71258635ca6fac2d505b635ac0a88d249be700ec2968531011256da678c56129e532162eb84ba990757543754c29844a3b7a3eac22104521f5473b4c03ab7251741139000977f2efc11c8241044e3e7a5dfcb331d3a088c75c4b33845208ec7464ab585ba599a553c585251d284e31e92ac941f01cc0024a0b811256aa502c5070a163212500c52b29a527f60b9817e93f3006c01080c493e304140b587fd238603e48dd49eb8bb64aea4f3c5030a16320a4f1c1590b8113562f3856b09aa17024eec5e729ee16d426d49af812603124bfc5db0975253e0a788b7916e253c9d88f2d05ba3dca370c6e12c6e40c24acc4fd18a51b86b1c86e092af17e42924955ac5a14924a7c8b727620b5416c8f3a9297005400f8021011222ca4a3c63527c1251621c92d884131a54141820892870b0c81b420b8d2a0a0ca0e915d04150d861b18360927b0c2c98f48f9851e5662477c2af0b92586230cd3190472089c7cc460f82824ba22abc9530aae1f044ac455792ae254c47c89db129e254c01185570a2a25142c384e50a22251c9d0888f10c2222c8bd87850b8e179ca3c893d00e6183c477811313ba252c1ff84430ab615649a383e111ad183e01183fb07f2008400d8163232e03149ec455793b6253c4a985572636141c4a245578c2a1864307860712aa254c4bf895913b6253c4d7894300460fe41fd84dd016a179c3c2931b128a4e44445917b0aae51e4477893d022627743cf894a93b71f1c4a949d98b46274e357934292a7008c1fd83f90042006c4a980c509c6274c4c7495382f2254a4ebc1790189274e01186f50f8a254a4d7c1791241254e4a989af0526250a4a9c2a3051e254a4e6c08909a65a1a4e4c6210c9a0f04599866a91830eac46042f3949e0bca4e3c3cb27a100b601694c293830224a8a49bf8b16491a319c0390c650c66112831887ef173c1fb499f81265b22057c58d015d266e11c93c88a9b171c2a649238042248a1aac22906a920961278824932f1a5cb5646ef88fa1bba490c3fb1241263ea358022885316d4214435984a60d624c5c25b2785261604c958a9303175c893497fa8b6008a4bec28f050e03ca4bdc2ad0c16206a4b9c7c9240906e618b81b892e31a8caa7496d89f2583a4b5c589267d25a62c4896c92cb002ca9749638bae2ad24aec5e72b5125060858aa6925f0514a594923803e4b92490d64f0045246e2e692aa92230eaca16490d8f2249ea42dc5db0bb20e2a319c63310b606021ecc3d102f20f62484c0470fc612c49c292d886ab09bc043942a81db0d54076913492032f3c5e1930b14ad23fe2eb961491f73edc1208e9091ef23dc47d81e103be383a47dc8f71c0e078c7ef48f7839a073c0e88e308f971f2c0e381cd27491f2e3e581d52d6d1f2e7c881e11f291ec630196968c5b0b4c1678fcc8bbf03e466545279c6e37cc1628e268a3739ec74582c71cf1125631693ee87ef13b4a5e43f3854a45dc0d743a3887210da18cc2710d2a0d141044117877e49ca07bc52d214d008e07b817d0046149c07b87c712120a8c47b402381ee008c08b83a306321f2c4dd43a38f4e008c07b8527092a1854010860f00360c643e389af0df61b6c06380b909f255e218cc17d01ed045e01180f7063205f44bd4023804603dc29384950c2a0084303801b07e61c1c1d180c7017213e4509811713b21b3c35785f91e45045e2e985f907ee0fec30a8607096a12dc05886d0804703dc08b80230f8e282a011c785075603dc011851b0202125405c816b1006238c3d687c70bbd045e8a78494804703dc24a80130046008400d81170f8e25ac1d1914f12e5131e27c84c687471f0c07b41178746042c24a81170f6225644ab947911c2200405c816a8f630c644a087cb01ed045e00d860f0386008429380cf07460f6c07b85950bca125430a80bd0f620f3c10f8f071e1a0a0c78e87050eba045a3d8c495017a0e8c1ed80f70f96006c30781c30042149c06786150e0a0f5c78e82771e0d03de29380f7063212544c287b1140a23ec1e4894f120225a408587c5134e27044e696470ffe21d4a4f87c113f923ee07b8319130a1ec4502875d0c2a183c96887c10dfd1ec648680f711f6269c18c898511fe1e142938901092a24441cb83c3129e25a405e810b0eb249d43d8491181ee24343d385271202125430a80210c1e006c06380b9129e1c141df8f1c921b))) (q (ReplayFast.packedGroup 6 0x9141238edc9f9f3bdc7e7824321114a36134825f2b8a544a19ac98506c10c56a218a2086270c4c18a8334a4a74e6c946516b8f0a1d6408583bd22d6236c46e88cd106a1e6c3d0967d24a54aa636d87850b9e1abc23a923f10ce232caaf513980ca15ac2e084d522713bfe78182e71dfd49d602281a4a4e706240c78f5ca3df0cbc1938ac29f6f16248f74235846a4004b6e822d1f6d2d6601185e716b125264a49275045649ca93ad2751f792ad69548e8f04762ad2954c2c3058e4ed27d5cd211a820b4c6ab4e8f9d1e09047d552a5a75a4eaa947cefb05a63b22910c82924414a06807827d1e1549ee2d485ad013549d61128948a4e7088c8044f9f87f20fec26d80229ebf3d7c9ac8225047e3e7a935d26b047a08fc769526b9d9a090482a50118d461c1275dc08d04393abe26d887325da13723fbc65f0fed3a9e93594cf148e0ed454b4dcd9b9a3b8c11390109b9b08f41128eba9b7f36fc0e881cf1b9936fe6df81e31d4d34166828d6d047a33f2682c227044a3412614ceaf24e6089c61452739d5e403411e8eb89d5f08fc12082291d5d3e8e7d1823b205d49aea678a64a48f11dc9ef4ff7807e079c8984f419e823d0c80182d31fe13d067a08f51058a3fda7a0c2df058e3d02910cf4f048239da902cebb04824092414c22704523a1a10cc219042e180c41451cfa2ee4d2c8aa51c7ad8246a27d0d45f238d3a7e74f82271f41471e7cc82291f6d46f68b382291e6d468672886550f9546661638d40a2d335c48b4519184823eda8bbc6030c0a488410e4fb1a0c23d841738fb0a2df1914975516981da17028b3cf4f04763c9a6acc0e301ae59c2578c13b06dd2b4686892f8901b0da4406836e9593142c2808af095830124a98860509b12ab65608aab155a0ec455f4ac195820ed41d68ac895832b041dd8ad0943328646ac8aaaa2bb175c2c891a89f6b077c0eb8fb48c5302ec93542ab8c520aaa527c88b0bdd170e2e1928090571e3c1b943b9864a20aa1d9c21b25da08640a285c085e7293c17983b3075a0ee452e43b38766294211ad6dd046a091c7cc514f843224bc10d513ba8ea05da3fcc133073a1fe41f24b378b1621848e18b370885183e1e5860ea26f01642699132966b1c2459a513381260322893d12707520eac51f512797560e9c54050eb817229b2853c62703ba42ca105c085039208b4105452d8a5a136a850c591083d40c62eb91d2a05716442be5029860615f20bac06102e90d1e71c8e15068e388280ec8b72a621b826bcd5c71af135ce6b98e089fbf06dc18f45f1ac3217c26b5c3271ad53c7620591a09d1b04ccadf4e0f8a16295a6a7c6210d2219a46a786e89beb015c327827522dd35ce6b98fe49b531d3c8df4d7b80c64e3a6bcc7d70c8a4f926bbc29d157935d6320863d116d30ee61d86d29ae707747c94d718a6259726b7c335063d35ae15490289acf1e241cf83e522c64b4c4264d0da7e234345974d59957e0ef450b4d3d8482367a692cd351b7214d46d441cd84ee073268ec62b0e161a4424486ba99df34740ec81d719dd347666d81e31a9933ee3cc8db695db07446bc485984e650623fbc1fb0f962852318c52b0ad61584aef958f008211ba1f4c64d0c4607843fb42ef87d221620e6c1cd05de19440d741ed83c234720cfc271282d00d601a8d3d033e245c01a8d3d033e00fc2da852f0a5614c42d38d750c6235c40f68cfb1ad235ec6b58f1d03e234942a285351aee12f42448aed03a20b4c6ac8d6705f60aea6b5c0351a7a35a42b0856d0f0135a6297852b16c9337e01f81f100f107b60aa81ec8c6300d469e81ed0c8e18c429580351a7a45440cf8459255e07b42da85a709760964877419f806a34f40f68d6b1ad2337c6b781f3033e40aa6b7ccdf1aea40ac66f81e3006a34f40f68d6b1ad2011412b8e0f033e4d040ad9155269e43bc0f28d771a4a187c6bd8d711ab21c5401b864f2c0219aa6b5c1ed006a34f40a88d251bea33ec0228257269e0b7c6bd4631808a095c8aa41ed9ad600d469e85b90b6e14bc298863106de0dc415d82f91ade33ec6b981ed1beb037466f4d739ad614c429785b70b7218c41b882bb06de0be47468d6f806a34f40228d690a5614c407f82d71a4918c62978531057a359c6b580351a7a14ac3188cfb008a0b2c07f8d249a2707cc0d247798a5615ac2b0846d08de129495746318a5e14c415e8d671ad600d469e809d01ba337c01f950303e20b046b441ed807e472201ac52b0a6207b401a96b31a4900d66fa8d6903da35cc68982e71af600d43bc8d751ade064480e81d9007618c440283e31af235640f5944a9af3193c9e04d7385ce35ec01a87791aea189c0f68d6f1bea35a40c8856b0ac201646b981d90c62202c444901d007637cc9049285031610e49d38d59282a3f7c7b48d790e0e3e562fc936c9ae707b41738d7b006a14ac02092bf08721de46ba862703da37d46b481d90c62202c6b988891ab250540f58f94a03b284c1314f918082577a6b9c7791aea193c0e581ed0082202c444880507c635bc0c8852b2782344c7c8841f087211647b487191ae53e46304863f1be6098a7b4c6270396193c33547799bea35a47b48d250ef20b9c6bd4f699e3a07b279dc439010107b666f8f6919be07b406b8d1283db337c80e8f3b1aea07b439184391f224c320f6ccdf203a) (q (ReplayFast.packedGroup 6 0x1fa220ec4390839507607180d71e29320e3288c83283908b60ab81490b8100c6116803095f300c43f3818095ef2be42858af6840f176c8e940318062081ab36c5db06d5599e45188a507c621540d880010809265e1108996ac035804a0a565d807e01740f3807880fb016403e468d88ca1a32990c69304d64c84ad8565180ba07bcb0a564f81623952346c7230d19591e0319132ac7313048ed562183b209ac7b4c6270c9e3da445188a507c6201c0d88001216558660b9954086130c242be53ffad4201f4228846327fd585601d942e940b140450241bf8c0206fab07c26b0c9e19ac44495b0abab3dccaea924aa8271c24a094805838a1362140c281100a0602b06c03301461012a74c22129d11a3632981f50d19581e11086d2a52b18fc94a55c1ab8229b28edc4390a3d00a601490f923b64932afcc3e5232e211aaf9c03b02c143ee26990faaaaf555c63b82a115b557c611080b2abdf1a94a5753cfa79e310c1cc8c06875b310c60383ad179936366c68a71017628f2590cb2107c957a607c858508c1579e34e86a7012e087a706ce0d0b81578e2e79678abc329bc3578a78abb3578caf096d518fd30beaec8c63073a30baaf1ca7715360e7c53355e187560edc60c55df876e0eac60d55d987560edc60855d38d4e1fa2ae5c05919bd56fe38a95b98c425a72496c605125946f63528794a2cf46f411191668abf01cc2c588612386157aadbc12b26ad56a6ae293f0ab331e14b4551918472464269dcd3b2755563e3029690ab0f0eec95a4b57877e05a43738b569d3b3a741688ec89287250c7e0557daafa1ac43598c60aafb31f435b8c5ea09f0fc48275579aa765ae40df4b0595720a4c58254e5915a009423894e4a09f0fac827555f958e2e6aaa7c07300e22b4a210cdfd0842396a97ad2f50dba1b6c5ca52f5abd231a2953d2a718254aa623892f48abf157c8dd44eb89d64aa2a97c765056647ea860c51521825342a3fc6e709da02eca3f4fdf8ed63f7a89dc5eb227554560cd82688373083c10881b8a1bf437c5d242838d2a0154328828329e706c4aea86e8a9a74b6413454cf851e2aea9c4c5f921314bd6996836e8dbf13a436f49c98e122722959c3851269492e32896069f3f3e7c9c450a78bd24aca599c2411665252e006894a93371e3c97a402b8056429a491c62713351bd600a89228de3011c92546ef8a2a1bba214c5af08511bb637886ed0dea008c30e53998c1a57e24fad39913e94b5e3af92d6a9870e44b0653a5a74a5b6a29fc6450a7d2cd63268b34a97b1dac86054b3841a11ba9d3d3a717a60e6c62450c18aee1d94860549f828a11ec8ce48bda1de22f2a37c7d128dd52361978120a8fb179c3b595e6a73713442be4745a7024e6c13142ab8e8a0aaa3efc64d0fbd49468e99250a5bb4b749d15473822a06d418e5233a2f648cc525546d8752292294fc5910e9e4a7aa35c105065e4432a30cc051ac23102a2fc2a3051e2f0a6bbc28f1aed5176a9290c6a8b71a2ca4e8cc29d27165428b840b0a921d343b98e9328954b0e0a085eb2585462e8c585eea8ab0a3c5e052c38ec24b0aa25c52b1302175ca21c4712bc149de3af91c108e249da9b5c4e92be24daaa16d1d30f2611c48e095e6a8470ea45b553a787524e9aa0cc7610b220ce4b364d6f8ec216442958339108635ba96ed2dd073e2e1a8f2d16307ca15742a991e4a82f14acae29188a817137401152df87324b7a9f8d1870da14aae27b92aaa7df0ea41cf8a3aa7d72b1c5bd53d986a20d4c18d53d18ebe1d6ca6053a3a7462f741cd8b7ca7470e849d153cf874a0e7c5ec53cd8b7205da9e4c28f2af94f0e342859728a54e961d493a4a7630ea45bd53af8dc60aaa961d2c323ad4eb697f8b6a95070ca454153ab8afa3944aec53a7873e2e329d2c39f17114e8e1cc8b8ea7434ce42be5399831606240fc53918e86210a9c2c1b703f54d66366940aa697174c99fc50f24194c6e03b81fca633431c15d503f8ed20f3481f530da3660f2c2bd8926a5eb0f2c0a08372a5e3126c25485c0a4eb098493a8264a5d31934b55514ba296568a972c60d25c90a7e148829f142d308e8dd85090235307e60f8c3f183e308c60f84f118614b9630986fea5c3197432f857d0efe0c7a96fc3290fe64cf296ec39b075230f2969c105292d4b1e2fc872ea3e315748f852c3a27215f28b5c6af22d54afe2168704a4170cc49054b4b8eb22d2a95dc5bb0b7a0db22f8c5c90f0e0dfc2f851d9a5e258822aad2e3111658842aa855323b1478e2d585bb096d333e3c48787199d464e39a91932c4132de27b8cb68d8f1b043634baf874a2eba8b8c63b0c8a1e02654d1e311a5329e28592c6994b1d743df4ca3a94e2e5a62dc4a504d12ebe1d48b7495070e942c483e525762d42443c58922e20ca408488dd11c2470c8d3812901c60aba3a4cca51952329c651874918b605e454181050b122ebc44392f8a577166cae94ca5994a1f1462d52b387961e3c0a085790aee15acb618926994f1d240be8c5a994b1f046528291175d221e066888b2b46329a3a4c28f175d00a608283ab0f0a49343a28749065e211c424884b22c644340669197119a470c2a98757025e04c4b2696791972456434880530052221a8cacac711164654ad188e10aaa200497c52ab817613127e7cfcf25563efc1248e9aa557) (ReplayFast.packedGroup 6 0xf9c72d8c4d0a1201cc2034e5b89f2101c08e807321d63c02097c79d119604bc53892e3182504be27c812f080e0344778491b90a220b448d8c3a9c9b0c9c5f048a19142578435784c718b1246eaac891b105a1eb447088011c9a29c494b8c129c9b1f6c5399279182936a61938bec9877320453c84c718d52b469188a3c8a7b21e429e48bd95a248aa11ac7c304691a0677a80dd1cb508d60bd81550f8e08d41f7800918fe0dd463e8681072230ec11a80090f8e0fbc0798c7f06ea0544ad9959918e246fc45e96588d0308d400487c707de31f453b8c7f06ea30643408c3b8eee05448df959918e11a062fc92e30fde0414a50855302520374340423582f608d248dc6db123530e63ed874896cf23cc6404911a5ea5b5a11ac15512620e4411a83ef0efa1ddc00483750bf205448df8851105a244412c8b6707a60c0419c8c3a96cf2d9c72487191c952d9e06e80e31dc924461ba91bf10a220b45b38339054224425b3c3d316ce1c5c61c4c3b913e24464888ade98731c549c44c37ab3229ca498c00907de24c25b3ce4d1dce037c84d423582f60fbc11a8933801224ca504d17125d508d611a83ef07a924463ed8ad8846b05ec11a48f398362d1c5f54395968e2f9211ac14b02aa17dc1f785d500121f1c2f289110a560e541c880f3117a23cca618234872b0fbc3e3891102a246fc3a687730bee515c0a585f90baa17941ca90f5140f14aca0b86c50f2a1f42488c3ef00122444499c39112630a6c079491b98ca5664635491182aa0fbc004837510a220b482d8e2b01be3b3a334c66928362fb23eec7dd19010ede1db971891e714acad448a1914229bc2758a70914330bc2758c3690a332043ed8c74905b1f643ed87ddabbe29e23edd5592d151f6653983b7182919a648886688d03038c7684669a7ea2942174c39b1499014e2f28477267e30ec34b8053230d06564698851032d04c6340813080130a8c00441318d6656b4ae68748801305ec3e3829900121f0c54d8b6723ba0e446234029875600a2004c17b02620a8c00441938d5e578a004c39100121f1c1ba81950756064a0cac193053224cc498802883270a6451941878c1618343ca4131854605ec098402980521674a35413180121f1c1ba85f902aa054419783db0f4e57643c283e522c6211c424884b0aba154c46691c302624b8c48d8a8d025246fc07180dd0eee3b42098c3db0f4e57641f2884b23861e148b1855314ce4e0c533921b187104be27c951c801305ec00440f584420e52029c56b24bd002615185d50f8e17941ba8a0714122a6408287c319ae0eac8ee8c4502760e4449a832f28d65c541f294970b4604bc0988ccb108e212442585530eaa1d643ab91e50a5603348cb882d238604a407880f52c9a46fc6d480530e861dcc3bb93f10fb21f7400487db1152061c174819503262284334869120d10c1618290288d67140c35988f2a183103c8605719876a28f2b8bc0cd016a59329c1c3ab0f0a51ac926859d27062122b8ac3ab065e03e4a3585a323c95c4e2e787489b77036c0708dbaae2301cc6ed5383919a444294cc8990192130437550cf8d2e134c94c5079a19e41e2184c0a521da053c9c14307860e0c2227dc4ab0a49139e62e84e709f613a4626570f89da1404633570d85b64142b85c25523955c2691a857cae0703ac15b5079a10238f421f9078adfb5bf4b815707807e1362b82c0812412165c02f8466aaa7089c76d540b8bb6554a1fdc3f907f6502ab81ce6901b63b6a98ac01526295c0600782b6adff133c4c256fd81c2034c78a51cb811a472ab7dcd470472340ab7cce7d1db214d477156f79cfa0b1475f44e798a2139c63356f5abea031ab79c50115a95bc60b0813502fd5bbe03181732a694bbe0b992eeaddb07a4232803f296d5bae1da8c7aad27088410d512f8e4644ba785cf1904523c2a999c43f2d264cea8bcc4390a4944be32990fa84eb016c89741b184ea45e45764001800206c2898c19d2262180c99956758b22165c8a8468f8b561a3a598c5ab16614b062d692c0a57f165cb3a914d257d4df6217937ca8930b7484349e78a12279a867d0cf20f6110471d50cf887610f471f4fa589fa14045734f2d9eaa3e941628f2c9eab0b0c16d8f549ae7063c867422f845e420a0e4cd730392072c0e98dfa83bb189c0ee94490055020e041937c83933efc71f81c91fc940ae295902a848f420c7de82471db52eb65d684f7176108be804822f1f795b363519298ad6f1224b065529ad9a5adaa67d4cf051a54a2a67d4cf15b95ba61d883bd14cd5266a4c897d052e2abab73c6f51ed6087ab71cc7917ce4c2c63756dd9db2034c78956db986e29c2b42c5eb2d095b569338176ab5f055cad7822cad9b038c06e8edaa83b507471e80db1bad5b260fd865f29555b0e1b3873f057d5b0639b836323795a460398c90a9e71944a7943e7818e5a441f356b998e24c2c63e4175812605d2b5bcdc701c20012b56d6ab1b8e034c6eb56ab81ae0374734569781ba3b7ab48c061018d5a1e0398ae89b47368c6ca85351a51000e8a38002ad033dcc13b9178a5034a0471f81df20a54a060f181e11c513c6e940827104de3c6a9ffc05d00764ffab38d6711bf6078c7df567183b2075c71f541184ee5042ad5c845104d4dde32686511fc9206e9bb81808fd32cfc40d95ab0282)))) (q (q (ReplayFast.packedGroup 6 0x54549c54349858e09c41a450e3ab92066c0cc94e4827f438c2bc8433027d438e87184e30b7a5b52890d121237548662cb9218a8c33354a308a948763526481f43ad875a0ec41da8b76a93356449fb91d6a7ff0eb49ff83b11711525ea4b83bb077a291aa4bd4d7152d524e5c480b714c951ae2e385c50e91519607c8fb6a87731046028b4719a950b69978bdaa84b51c48a0541b94d231049978c48a8271d0c8fa4ca78a02329a5b4d70116d14ffe1dd83aca7eb16f42d684b704b612d29f7c0eb0575316e14682a1179120362518c5a828b051400e880ca7d7065c5e048379796301441b8cd4961f564c587804904bd2a060388fb6949f1624540932f0b8e32ca417c58902762244078882e90732b1c52741ab83560eec41c92b4a75b5094a1d4cad80420054006801d27050e3609d838d195a52b444849f993f2263a9cccceb1fbe4aa295bc2b3256d4e2eae4826504d2083c10881990c3a33ac7ef5389acf657f28f5c76123d54e0eae49634a6ff1624082873323592ffe2c4810517fe46b29b5c4b5197e12da9aecac717194d563a188fca67f162447e4ca78a162a12540c5f31116033454092ff2c152a069f58c0c94a7294c5408a7d194e28fa98cd6df0f7d4bd62f9888b019a4bd45639612a5eb4eb45c752a785424a9a36ec6dd24514b8614d8b9a899302ec26452c38a0e58ca953c293155d4a5e27b8c68a52b1df444f51fd8ede47f2941c6a70b8148663af9218a4f3431c15e480d841e203293bc5070abd40c6295903096c351745b044c989ee1b9c26451eb91aa0c7a201c42b0806165c8f55251a2a6534a918c0f1296124463838910a437073cb4041b183a206c28fbc1eb27fd3da60e58f68a3db0104b4f51bf844658823eac2410fa9353e3268d4ea2fb0024a49514b87f64e2a7aac2d51ea944e61109498a2231884a0950eb822a575a68ec2411a3942e62589294a137179ca16506982264b0a82dc56d24ed25ce3e38972a053007ca4f4e938bca3a4a599c75f25c11f563ea8b329a9f1c246a74f8194265a62780c75f27313bd6004949a9d3f171c9b54e5b8ae244e272bd3551d3d37d60e88df49a1b2cdc44748c187562302625d17d23d930ee0388ade987334345914c3789ee31621dbc39f076d230642388c1019a45ec2ce859b28c930be1cc839b16ed2b460aa8bbe940f063c0c6899b12ed24ce0c69311027d23f62e4914a8fb317243ec48d58a5616449d5485f8bb649423ecd35d26fd1eae283850118951e8e1e688fc8f43299c46a8a8c8d670a4c5cb4669a3ae4c6211ac5cf046906560ca87a28b070cbc1d595f8846b0ffc2c1874b23ee14da098c879032d03de9418668815f1eac42f405380be4372004c7c3140e04c42e78375046a1abc1f780090d6655643d088d310de232c066850315a217542ca80530fb2450c0828163126617940a5815101ee02bca2b91bf07fa11343bb876d091640ac2d0847523e605941cb86692db602d418b90b919d51ace11a81310f8e24cc359413195a204144998a0700120fbc029806d18c61e140988c11185e30ea098ca070f8e002449983ef072203cc3ec85e50b2a175409d941718c62b4411a85f902aa054409888cb158e2e4a11aca07001224cc3e383ef18be173c63f878515a21f641ba815104691ace1c8800907de03cc36986b295a31f0c4998a0700120fbc1ba8e5702f629bcaf08a7b2bc6232c8bd8c3715a2297261bc00907de30dc0bd89330baa16343e385e502760e44a0b8c3901e5395e1f787c7001205ec53b4c378f86281c00483ef06ea05ec61b4c3980120fbc53b86b314dd302e2e697129267175402985951266450c605807b0fba1db4ab849338f861f66029817b0f8e281c00483ef00da0dd461b8105187231c463a89330f0a1f6460a8c3ba86a04cc97194a10ff61fbc2a9883d260930e61ba83ef0012281c61b81051872014a499c3ef126530de61b8a7a987301b493f4c0b82a2436a503c00907de1f1c498d65b18f91ace2fc81550d6521462f28850923716348a187dd00f522863b691be90a3145ca91482d87564fba3eec05b00be43fa29ec78306e50cae5f0832b15a9101e6408c1b14f235845f5412f983a3044953923f1825014e00483ef0f8e04bc0bd8a7702a20dd463e805318be173c3e18c7f0f0a56646388235a222557c4654053825e00243e383ef18fa05440a581550bee17e42ea82350bca0dd43e18c7f2b3231c4a2b91bf21b61d346298073080e13cc634933f00a60e44503412f8f8605440a5817b02aa17dc2fc83ef046a00243e383750a7a24c41c885d50bca20b4a0b9457237e1dcc0978c8118c61abc2818c0a825f04bc60d87dd14f220fc9718c3b020a0b143f7949d23763152097d1bf0e860c8c097949d24c2454c0079135205a140c2848c4a825f2284097482d90a2246c4168c391836318453c8c73107e4b8c07c8585058e55ca61cc3232ab230e435785032bc6232c8bd87ad24ca1b643a98c0b29de2ee43c0967308fa461c2b584da9817395c08e8f808a7b24c41c883ef0f8e05440a5817b02aa17dc2fc85d5046a00242f283751cb611dc99f84b707fa14f48df874d140d14f61ba88511816306c53c8c73107e4b8c07c8585058e14f2605c37510a255643ed8a73182a04cc6058b969cb717542f2891b0a56515c8df90db0eda1d3450384bb08f6) (q (ReplayFast.packedGroup 6 0x4a1c50b47fd8b1217242f9888d0cde21a40bc8ca7150e1abc0cb85f1152229ac46f873483731f1409885890b9217cc44791c3111a2334337888b22f612140bc89f9044206e45248a9b1206241c3c284c9032e2a2454687fd14ce0ed4984837f170a1eb43ab8755275e59e23fec9810b2214ac48285db02763dac84d80f12c2204048dd8a7c837305e40dc82930b1217242f9888d0cde065c4478a3b148a2e142c88743227a45742a480f107fa49dc51f41b98b1217242f9888f23862234466866f071a05e44fc8f6b01e20fc41e183170ec205e41c991d90f0a0a4c0cb920b148a285c2c8898101fa03ec8b981b915fa4e0a0dcc0b1037245cc9c58791270515560829306826304c42aa8bcb0f920a4c668479393ce324427e8caa8e8f1764055814f24c105ae055956482631f241c987c5020a15540bc81311d4e05ac3fd87fd100620f446691c311c620043c287ad105e48ac3c98c3f19560dfc3a3482f97122f241bf883f209e0b1cb2b47938f0a1eb436c92650aa6041408b922b187e32ec09993052bea5a42098c38d0f8a05e44fc8555105e04c43c988bf917e237e1e1839307e2237a45fc5910bb20fc41e1831702760e4c45f905f227a564c95b8643015602949548ceb0c164e2246fc5d913c91e4e3c2879317622f245e086af106d1e4e08292f9158e200c43c88e32456065c6634131905e0fc41c683c307261f140bc89f90aaa3dac058831702761d843c980f122824d3406288df1792331c563813091bf041414993eb10f2220c06688710d7e25b446f8bba905f1f142aa88008f27260407d80fd037245cca4a9383041e11ec04d87930f2211c406587a5036e58444928200837302c42ed92b703722c3a3a3c83f209e173c163918e8aab23842c489d90e8e2fc43d389d3105e15542e387c9195d1d1e3d3838d07860fc43e482150ec204140bc839313f228e42e385ef0a0220e444791c3184a2af43a38bc50bb222fc4f2c14f13c91d1e3a38d2b00e61d0c4208ba8947332bcb328bb493b323843e287c91631274e6168839171923863e285c9235a222c470841713a61e1488f8ac717064d0c35787c91715274e2e491ad11160334b0487c90b9246b444688cd13a62e3c9bc8bd093a717248d6888b019a041405b94c902ca276462348e18b9246b4446866f111604141c6876102f20e4c1f883c3042a1f2418b89f914721e1456389d31766065c9a1850117861aac61288e11575274e2e491ad11162b1c3c282152362274c28585c907e20f0c18b8215235a04143b083932686309435586af11c22aca4e9c5c9235a274c3a44a3987860fc43e482150b9246b4446866f10d204143b0839314722edc5e881970a021abc5e38c2526861cd455f878301fa03eca4c4a398b920fc41e183170f9208548d6888d0cde222c06681050ec20e4c05b81650b460a4c65881972686140466686ab184a238458649e581fa03ec2c883170ec24a348b884d922e60094871820f2a220992470d173117e053caba9494917f16442ec83170276417cac9913d2b02103c05580a50e9a4e62442d6390dd520be2f9888b105e447c9ae482f99662f4c9388c48871b05f41c643bd877651fa1c6c179071a0ef43e28c0514b2105c5fa94d718190ef61c687c5077a20ba41bc74b01f22a9a417cc0714aa2ddc1df80b72c9a200c471922b105d1cd62ec9593013a55dc82f43bd871a0ef439a882f8f92295a222c073088a221422147358b9216242f98785052628e488f8b6b042a274c5b843bd871a1f1452d8b7d0f92295c08280b70b92142c85d88bf11162f74066821502ca27645fb438d82f220bc1c68a9507260c9c41787c5071a33541de904f02161d641f88bcb106e1cd458387fd238620d488c82f505ee324c16581a90d16576c090438d82f20e3246fd1bb21bd0e363e487c5105e0e3446f949714321e143ac8109037a434c5e48bb10b3a45aa46fc82f0f8a20065e6829319a50e3641787c5292e0e3408492b511b6237446f88e10cde470c43a880113ca291c9f58bc912da0c9c5dd91192c222e924f2c7850eb206f44f2438d890a04241f88a97179a0c9c8af873518861ff47b591c3106a03c41c681212232482c8f0806d192a2c240d4868b0401286652389e585262a4a417c179105e293c3e287c9153a2a6485d9233111520be527882f13ca1f240bc87850eb204242c485c92bf6312cad196e9111a223c193930b119a470c9a3812514c6297c07885d90b22436c8d78a610e86558a4f2c82f149e1f141c983f102f229ac985837f152235ac2c88e4e905f1f249648a4f0f8a0e4c3ac95fb0b12568c44791c32d6205e43c2888b22f61ea436c94a7021204ec2e483f114922864193930b13ca4d1c4178125148a290c5298a4101e214ac2ec905f0bce1a2c357951b20d94b263e487c5149e05e454d91d985262932527c7c5149e1f24964858902c64cbca0d91d919ad4b262e485891d1a4bd2527c7c5042a293c3e482150b124cbcad1888b111a03344348735176e2f44280832726161abcb2f8bc7268603c42ec92c9013a564aa49c4f715112d6e00b800f00f62d6a0b5d435292605aaa6bc83916f5534e30686770ebe57daa55c1fb1e0252aaa58d5d3043d52b637091a5116d527e95d936b06d1526e0a282b588e222b4012836d056a4aa29c7d38f040152668b99382a717) (ReplayFast.packedGroup 6 0x181c8aa8bbe80471f14133401b8262008c30a83f90042181c00d86d50da245944eb838e84cf05e413342659852099407943fb8e9615321ced46b24450e3e011898f0a220fea1a6c24d04ae0da2133c02313f21444490423184ce08c4079432d88f2461c25a42e985d228ec5c783ab16fd0ba617483a724b90ba653583a914b90aa61ce82e882cb0e6415483e5108e213441d91a7069a17ca079c9630ff217b40b2838f02fe03cc1e5875d25a21e3c0b289350ff21624ad1888d0cde04ecb3085eb032e28642ec859116b2241c3fb40f382ca0e3c079832d27911fde0a88591227a23a43bb87730fed210e07896c6878b17245f9416591d6223c8e188eb02ca0f14b0f87f8878b0f144b191d7016a25ac0b288431432176419687f90bda225c3f6893701e25bc404e8939169201cc28380e492734c8c86d928a926f0f144b1816501e60cbc4b58843143217641968937127204ec09080731692163c2f581130a56566c8eb876120564a442388e5a908703cc19687f90b8a42fc44791c3065e03e47db887b241601cc3a18a1510862d220b2c7f912fa1764295832d12d60f140bc8a37020a258c1e1813b0ff22fc45a689350bde222c06687c92a164d0c2d1878302ca0dbc5a7910892d7258c1e283c92b22545c35189bd0a5625aa4dec7f912fb291c50c496b8bb2453a4b1c96301e61f14196896301e605e451b8b2f0ff224d461c8b7892c7258c4b587f90b1224d419788939126568a4b5c96307360cb459187c107364af24b1c3db12f923ae3fc85891491123606b80e324850f163fc85ed078a12340bf48e98bb2232489e448d878a23ac246893501e61fe48e6897c891b04d4475848d0bd21fe42c4878f0bfa4bb450088e891d70f1451780f2891b0f141968b2b065a03cc19481090ff216244df8b490b2e258c5a685c70bde14044b5888d01e221a4475809d01f228642ec913d20be1d0c49a83fd070a12342cf88fc91d70cb407983290ff204244b18b4d12d603c42f696f10bb223aa4b1c32d01e60ca43fc8109137e2d242c489352b46223c8e1933d01e2436c9858a1891d71fe42c488e9a63a28623d7c88f0eb7470c2a4c10926050f161e287f90b1215243ad8b2517e22ca49388b108eb71fe45f887f90b121d6c2f7929d111603345ae475b8ff22cb474689348a9305e41968548878b0cb41e281790a931f1451b43c5926a1fe42c495a3111a19bc0cb8a190bb204ec2a483272cbe03c40b0875b078a59123adc9350ff21624ad1888b019a0cb49504549865a1f145954417808a45bc4b194d8867723041d583e4866f0c9c4b4432d926a1fe419684170b1226f450c85d92b46223c8e18591120e0cdc19d8743235e46a4078815107fa482c3709277142a28a42a4884310821d6c662433b865a105c3fc85890f0a23f43d788e91466288c3fc832d082e1624ad1888f2386222c8bd85c9137a286426486dd145a1574b08916d00e628a219bc32d082e1fe42c495a3111e470c2f6817f066e0cec5228a2491d326f450c832d082e1fe42c487af170a289c09d85c911d223ac9ee8a2d0992288a3d7c7f9065a105c2c487852b46223446685c90f3617b40bf8a2b0f92507a20bc9350ff21e9c3d780f3082e1fe43c285c9235a4d0c4458ac70f92292c3578b1e94972b1c58b47af8ff20cb42f687ae865b05e41964a49ab4624d24bec97d16250cb61968934923b171c7db432d81e61fe42c485c92b462234466891d0ff217244de8a190b2203cc2ec87a70bda46bc0788a49283228541968a8094931fe42c495a3111645eca3c8a2f851e2c424deca2f01e61fe44de8934945f14cc5174a478b8a46b4446866f032e24d23fcc7f92d8a5b3a522d6551429290e192910094631e241bb8b50923b1d0c8c047f98ff203cc5218a3102f225f448e4a4382c624d41ed8a4316c61f045af82911239290e3c28a3101e61e7c5218a18945f0f6c5174a4394864acc0798935020a1f245af88bd1239290e2c881050ff203cc1d5832f221a0f942ce85a31092479446680f1227a1d0c8c089348ff34b6c149891c8b3717241bd87f8869b16742cd834c94831724a5d4a3f89ee1624a0792408b3313dc1d484c90b3616643148559154928e6039923b0a0e3432106d323041a432a50cca2f051e2c6a50bc5010e91231e10a85ef0e9113be21284ef0b0e041446393d293b327644f24a05889a11742be49e7831a4cb24f2d0a50e221c5c85749d98e1e1c6485549d393a6034c06d8ed093a73c440708e6689cf4b0c273496d8c1651f42414965844a39dc29a8eb28ac711e425d436586ca158a18ac3151ebd241e87791c6920732a4b1348e18f0a4cfa46fc5890b922ffc9bf82d705be23f245fca6526c22a2a417c74d121920069d687ca8ffb19dca6e4793aa923d5416b82c11e511cd631596b6876b387c1648df887271a0c101896525cd0e360cd81992cf50d2662d8b04832728143c9413182fa1f240c98131037305e4525817905262a620c9c7c9026205e450c87c5071a04c40bc89f90372064c54d878502f229242c485c90be62234337888b22f620ec1c98197151a22fc53383b506fe2e143d68349209d064e1c6817913f216242e485f3111e470c44688cd0cde21a40bc8ca70ec20fc43fe8785052629043578193032e17c43cd8a4514761d0c17285910e6a51c4905878101fa))) (q (ReplayFast.packedGroup 6 0x2804282814f25da08c24c6d1170461260e282894f04d125f64be94491f7925f616a82d91f9925be19891ee8a0b004c01894ad116e1b8407490b50f2203fc2ec85050aea04ec5008569272a184c30686050af215bc3e892d90daa53bc4a7825f06ba2614a4d91df0a2a016c38d846e92d7004c2ed90288a0b004c2ba856f00c222b4882802487730edcab08a7a853f004c2ec95c50a560fbc018800928b249243e6942107720e4414f94c7226a45a4087878d0f6e46dc7288d72853f0fbc2ec95c528420ee414f814b282d0ee67c086d0853f004ca2c84a3205a12c447f90db0ee60fbca10876d00121f34924874d0e8614ac018839104a64d6414f896b0af225bc32f806724be43b460f8a010f6e258c27883b914ae1c441798fc689e314146288c6709e231da4b7c5790ee61db433187b5029628024b5c0130a5600c400491a120563944218843503f6307c8768a010f6e555c28283b914ae13d4562429f91fe00243e6852b167a0a7c18ece5106390a7e00990db00121f3401883750af204548768a010f6a497c5938c1f2aae14148ee8589053e1f6454c4963802615f4b42816f21d1258631e8a9e90030714400495f92be350c6c982d11af9257e4af91991aad257e16182dd1b0d254e1138cf892a33d044a9895092b73fc47cc82cf1e85254e16f82d327712546113851a927f35c4706493ba24e57021f6c3ed0679248667e82391a7d243e79382271ce5242e7e582431de11f5611488f5058a1f5247ac2411d55213660188ed058a2132478c61328b21d42415c82b11e240bc169906e91e320ac16f82c5209923b676482271fe9231e1628ec8909b20a47a7482b9f1a3d6c1638f668fef3a3c11c8ec88c371644a2c9261089a40aa30ac2df276d166e11c859a8c0f166c11d8e9c8b3708ec77d453d8fea056c55a8fa323223b541688e90878b3b0476782c31d290e861e283a109da13dc65543c589f2140c2858c9c874332ec2808c9e85233e046f741ff84823a82092d48b1d6500c6303803103fe23d41488589136617240c4818f0ff2568c092888d01f223344d08591227a1d0c5c28a07137243e41ba82d711d63d4a092c5892b46222c447917b23860494980895e824b062c0c78761129a044c4dc831d2b9e0c8c1cb9145024907fe0188607052226cc2e4818903160e8407891ad2cbe2ffc4478323066201b443091c3122a07fc33286870d1626ac6118994874326cc29e8105224626842c8913d0e8616242e48b8512ee0f144af92ff137220ac49b839706ea0e821e2c7430eee16240c4818f1ea60f1229ec589136606240c78323064e1fdc3fa895f06ea1d0c1e2c317072e0e86a2888fc80631fe430a895306ea0a441e283a10b360e5c29e839f07521e142e483750b1217cc47e888d0e862334b3c86ab006203cc1c8893e8a7b172448781350b1217cc446866f032e27dc48c818d031e1f6447e853d1321166e148859b0c290e861488615078a0e842cdc95306ea57b21d0c7a7072e20ac2cd88f112420e8449f459b87320e6c2cd88ec878b18544a983750522186c0c48609031e0f1448587510fea0c8c49d884d072e0e9c49f882b831a063c09d882a909b46341f28983109a469c463493b927606340c78397075627dc4c888c5027614f2485c18f03120a4430a83c512a60dd40c6890b072e0eac4a8899102760dcc3c18591227a1d0c99f49518f822542485c29112a60dd449d4615865e0a444a9837512a2185448587c10676284230ac95b131a254c1ba82910316063c30a8a8312de0f1c08987610641256e4a983750522186c30b861100320cfc2c491dd065e0594485896f0bd604d44a68113274e1e54508918d0f1247946b3916313e603c42e3875314022754815847717f5254e3fc8189031e23ac3fb493b865e24ea4a8c2a3051e254249dc3e52cc621322cdc94d12750f162cd832306f60f143a19637127305443fa410b8216290a490c991129a256a30ac18d031e266c50842919272185449082910f8227ea4a6c7690316063c1e68113064124e63e18614926f1e3c99847f78312063c3fb4935889210da490c6070c2a1f0c4d247f78fee552248cc7432d8d0a46148894c806306340c4818f0061185630a87f982a2053c3f346158ff2280c4ff87850c0e26941c286150eee5a2cb6389e891d71ddc7ae47f98c2a00243f3814f0eee49ca30ac61500121f9c3fc80090312063c0a795488ff3185400487e7029e1fde0c4818f0f271e4c79646158c0e26943fb80f3052a18523fbc607031a06240c5818f0c2a1f343e587270ee60984131815b0fe91f9e0c681892a3e4d5c079426184c23d7c07946158312062c48c87e70f99181e30b86090262181c30a83ed026203cc0c68189031e3e847cb8bbf02b60b148b347e78d0e07ea30ac13101e6185c0c681890c123d7c303c7c90da10ef63ac83bc8aaf212c8e1884722f603348f991b922b10fe63009396871f16ac9b9426780260634988421b872203ca059c3810fb100c68b38f9705a64eda009c9db0062004c05989a68063086c01880130b12568c446866f0166099c2ab94a712c25b942c881971345099e009961e8437004c10d80b31375086e3e08952806300c4059c28f0aad00c600989b6804710ec725402181f2523200dc7e70061004e09880130c2a008400d80230166086c09880f30026) (q (ReplayFast.packedGroup 6 0x246198c7899430b441738f589867002460b8be726b631ba615c6ab06ea142c27b8c2b0d96355c10d8d7d186530ae27b86ab06ea086c6508d7d18553836280944e9b0f37bc6c393129bdf14042818a469b0f361c6c995f50a16317a6c9cd73252d361e5238c5d2bea35ca6bec5892c3923fe295859111fe285250ec009143a0f6c56d4cbd843613e4618c009197a30c49b08cb49ae7142c27c8c669ad700245238d57196e0024523837517a5355e27b8cc08f430f6c3d08a989a7f37846fb4d0d9366498267ec727132133e614c821a99d700fc8b88a5299a700fc57e4cbb8bb232ea1edc16307b63346004817e998f1644ab74cc5a30e18fc36a4cbb8b22232489e4cb38eba4b42656c64324aa4ab45024cab8c02534a654d6a7097923fe07e88fe994f1c6cb664c9f87961edc9414c9d8c762c641324c958c821b42649cc93047e089480a4c93a0ea08a48024c91843a05045084c778c8a1ddc3b98201007e294a62dc6411169279625c84b70c8211e436849d993b21c544f24c4b93ae40aa61fc6870e5d30e645590e8985b198c30e4c29950212e2612ced7044e4012611c62508761934b014bff80120dd462e8c6f18f231ec11a8c5097f731ac3a58c6497ef3e741138e9897e71644a0b420d937608325e9d0bf0e9655fa5e8c5312a4a134450a422180ca0092021c22100852f361108eba945f0884517498d844226325e4c221239d22d611088b48da70884ac7441784421b4a1a6c221082d03ce1a680f285230884148431584420c525ddc22126c505ae0b580f286cb08841b2438d871a03ca4f3c9e701e51d1e3a380f2920f08844834bb7a1fa03ca15ac2b501e52e2e9fa80f296fb440c07940a9815203ca406c80d01e505160a280f296f332b40794a23944603ca098c13101e52dc692880f296d708849454a09844228221d7c221075d0c2618480f296c708848984b5f8442472a5aec221287d1fa611087e8925b08844964b59844259b25a8d6e701e5281e50380f28e8b1d1407949f993f203ca4fbc9f701e52d3e11093f0825708840954b4da4ea03ca5a4c2211d5d2cfe11091769677088459d4b2f844245ba10cc22104310ece11083b2965b08847fb4b2b8442453a594c221235525ee110897a964f0884b294b2584425482591c2212da527564ea80f2963f08848a44b1b84424bda29fc2210a7d264e1108992834308840d04b1984424baa58bc2212345271e11089c69627088482b4b1184424ae2587d4c501e527064e080f2960b08849764afd84424d3a562c22124f92afe1109644956b58fc0794aa79ed603ca552d59301e52a861109108953f08849d948ab844222aa549c22129cd2a46110948e95170884a184a8984425102448c89101e521ce1108872950f088488b4a8184424ea2535c221167d299e110935094cb08846624a6184422a8242bc22110ad297e1108e54912b22540794a5b844244aa52ac22121ed1b1636280f284b30964079425b84b603ca0ccc19901e5294e110915484bb0974079425784ae03ca126c24d01e5094612880f284ab095407940b1816203ca055c0ab01e5094e12980f2849f093c079424b849603ca108c21101e5084e10980f2814b0294079419d8442067210bc221042d1b0e36180f28d971b2c07946d584421b5210ec2210439098e13180f28d9b1b34079419b833603ca527d0c501e51b2636480f284bf097c07946d184421b421b5c22106d5083e10780f2949701cc64b4a47948e04c40798287179129264d9913c948f23e463b4a4589da51fc2ac86289487275c3c04a3b806a08941118d46829b09cca0040438086053425f919a946f04c40798a2111564d5a519c225047e408a516ca2d047a08fc7768efb0a6a3a1a4b2cdcd12ca5be41138f450a6a401a4b2c23d12c9000e1f18002945f0234b369444945b5be41208f7120fa14d4848415d82ba549a515d08304763ef2303c2390c0d28a6351861c944f1d844d3831e91d31e143c48c408027004c474416b802605aa1c9c01307250e36009838c93cf004c4f342b580260ad209fc013027d02a600980a8944b004c9cf4a2380264e0a499c0131265214600988509433004c860430980260c2250ac0132d09284600996d4940f004c9544a038026510a4ffc013297927ee009902893f3004c9e849f780264d624fac0131d2527ce009905a93d3004ca2549db8026426a363c0130d8d275e00991c093ab004ca6049bd80264b5a4ddc01324cd19f6009867c9373004c4fa49b7802646724d9c0132929269e0098cea8f4b004c3d248ad802622b24d1c01327391a0e00986828def004c37b48c9802623224d0c013233d266e00991b69167004c459498f802643b2238c01308e1242e00990f28c3b004c30e40258026009242fc3892c4d1b4e30495ba848f091c485824504923a622cdc59b276915d67e2823f1fa90e4642f898f10be15ec2ba856f0ad20e4409d86d30bb65b4c3c0499180121f324c7d7031271217e2bd8991295a263c8d988b70dc242d44c189a102821e4430694ef0aea15bc42f498f9306263c4cd87cd134315ec2b487270f01266e45b8505001605ec9a94991916e14140059352931f22dc2828043001a260c09895b701e5260e45b85050086260c134c26901e5260e45b850500862882282c983295a22dc37090b50f2215d407480ff0276) (ReplayFast.packedGroup 6 0x25b211ac01b076e480490e85910102006c1ed872b0d9608d21edc37515ca2ba4acc8aea846b00241ba8ced15de2c2457f8235160d0f161ab8794876f1c9c00d4303890e4ba2180c113078e0c8217ec21b079d0a2e3988a1484a700c44fc419582a2006c3e082fd00360c0401889f9152a284c3a186cb04b21aac004813104361cac39387750eee40b4129828b060614045838aff29ea0652181c7cb076e4eb2145c0090e92449462e8aef05162ec2129c2fd0eee096400d872b205a1dd4393821b06021b2c129825d001204c40e282031f220f14a2984e709e20f6c1818c5c89e314042768c3089cf1d2428084ed19690f1612c801b05fa1ddc395902d06021b2c00483c50e92140427e8c8a878b04c412c801b0e4e0bf43bb82030d960c047c881c50e5640b4129825d078a0f6c201d64917fd0f6e19780f91ec60cbc07c895b1e562be473d43c58012383419780f91ec6121c73d43b7822634ea1cdc16f1af50c06098801b05fa284c54a803113f21d344ea83010ce216442f5825904ba1cac3e08777205a200410d83d101c2036c1e28aad03f639440b789d31cc60b6c73043038a0230aa180c5910bd6044c3bb831c82db04140b642fd84b21fd43bf913d00361cac65087c104360c8c36586ab00120dd409882fd117e0c049d293a717a6285a180c37501c61d6c280874917a6318217ec2590fea1dfc89e801b0e561f0438e82fd043600c44fc86c90d960974355813107a20c0c1808339072e328409e85eb0fea0c8c004837502e60edc201839b252a01b41ed84e717a6463463084ed18d5139e00495950eb50f6e3a4828d0a022f021cdc009159a0e6ca0143b78062002420c8081252a013c7cf8acd09ce0e6e27b959485fb006c12c813104361f041ea88bf053f0ba41dc83b707360f6c526401b8d560024098801b02a2086c3bf8777227a0a7c17e83cf06721a04aab42fd853e04c44c883cd0dfd0a7e09889910bd2006c3b8877f05fa0a7c19c8cd10226480c19095c30b6e208a14fc25902a2006c098877705fa22fc10d82f304b2054400d81310eee0bf445f87710efe1df44c8821b04a609740188135067a13d436687a10ade15e40b7964113760a7c03b840d12250a7e00484f12562148c14f44f1932246d42f4803100121ed437b8e83053f328460f829f09e122fe57d8af48f4309740a8825904a60bf4098899100361df43bf87710eee0cf427a8031236a27dc90187a1117e198421694a503f922fe098899100361dfc3b8803105fa1ddc8da825d04b2094c0a8877d067a13d44fb87a1240604d424281c5227a17a4355857d2dbe3eac3b381fd294a10e431988bf094632846b5850b197922fe6c082cf1a591e8637c8431263113d609e803100125444a5a84f5240622fc0618a2503864c6c29287a0917f00241d0852119411e860c98ca089eb00c400485790222070c0fe84f50a4214949ed8077137513d60048ca12ada064a17ec21b02a2006c12c81310efe1ddc89e82fd13220c8c355814b02b213d417d83390d02287494a806d0eb60f6c45f475b801231e4ac68c6e8d030dd4340875b07b630546be8c728eb72a3c6be8a628d030dd485f8bd3111603343408a79173a532460d4681ab6a1e8227ac2b909ea53ba17ec151003604c43bf8777227a26442f48771043635c412c825d0062002409a86ff05fa0be419c857d2406056472d85bb0f6a435c00e800f28ba2f44a8092cb13d6064c34081a68dff054400d877f0eee44f410d86ab02621bfc491828f12011bfe151829318662e5c1ccc58906ea42fc5e9888f0eb62faa14fc3990736295c27c8b728037096400d81510b220a7c89e401b826226443ae85e90436096412e8151003625846b88a95026a2ac47278b3d0f0218d44ee86c50bb61bfc1c882b7057219542be80170f16474c72d8437108247f44b78d591d291bfe2f48031079a044c37f8655133617024eec00929de064c1d093e1296a0ae421589dc967b165c3bd856902a22a5412c801b12c22ac47278135043635c4098899104ba00240c986c516c211dc37f84f113fa0f3419782b7263e2d6c59e87cb01f2321c57f4b618bb633c44f5800f21ad1bfe3ae85e90b7611dc3df8b6116661bfa558ca95026a086c00d8d7112c2054409889910eba17a41298259006205648c38e930d9a3a0c3c187b50f6e1e2c4cd90d70572003c08790c7207e48647ef8659250a2ac4aa78e0b1d2a0cc45574ab186ea0cbc7d88e9516822ac4725968b07362b3a74acdf91bd20b9c71b4e93aaf659cc3c04b3d9cf6035477e4a958262334227acd71079e0ae4a34878b23a5006e098825902a21fd43ba87731322086c129825d152a53bc2ed84850fea1cdc50985e90012334459e8135295620044b78e8323a6555c566801b09ea533a748cd7112bd248e63e8c7118321e1c0ca47afa58a18720cac3750e9617340ca44098f5e488a051c0330146102200dcfb31da23ffc831801b12453a368da89f69d07129c9174e67a05a531c7274e558e724f92727ce4f1e663f3416f8fb29c9f393c7c182dd1ec9393e16d82e720cd2a563fa8775053e2ee245fc009117e2a5257dcafb1f920b4c7d34afb85ce54fa57acf571e5e0b447bd4acd95f62b349b08af49c97078c7da4ca199423f347d482d31e6532866509045059e3e0a340c68101ba3a641738e829867)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30ae113823d200d30a64a8851b058a3b2a612ceb51dca3a9413f8ec4896712cc6124c239a8a350c2e04c05846e33da556c8b701d21b82243c48715592f66aa9900897a7294c0984bc9857a3d725dfc501160d2ec61128f4a929f05544a74b73844a00d25adc76b2c86198a389c1310f92581a259c23d044a3ac2021c7c90e260fbc5ad825f02622b1434c8a3b288e12cc0219607096224b431e93e496c312cc5a74b5b87de097c1f8894e896712ccb034a95815a1c32389c3ef04c11c36053802484871c4c3868242875b0eb454a8bd896932c145728ca8967b180c58c4afb89ca0e8422d819295932b24523850315dd09167078c04846709d403c422f96261702035c56f0ad614c4035422b845e08ac11982451f3908ae810822b1f952be66c78d910e12362a121cef9211e090c7e94af5960a0d8404b4aeb9d5a08947664097960a2c4404b821695d3007400795f08bf706b40ce800f0bf52b96095800d26692b363738a3e89d313a49094a198b124714b254765811a5a4a377ca3b2682264233ec6ef0a56163ca68947d0eca286433e94529237044c1e391d706de0db402c82b1126517462e8891a95630744adf4aad8e1a308a513c23519d51d1e0588746862f0c5c5134a438062290a478c60311e10d961b38364875b0cfc1d64a9585da4ffa547d50304bd29869e582608a7719dc29d45498b0a15224a6c94d14c1213639f884c84b3063412c4a639792092a526c1eb25f528a65df826294432b1400d425fa6ae097a50ec18f0e721872467c031119d1fa604987e8942f08a49904a0783a2583a184c0ab061127ceae48a068ae715cc4f949eb873e1e2419780f906ee4792134ca2104d127761eb92928c2f18240c486170daa3d7a014c3850051155e1d58556932300d411282291b3d25b6022803f2a5102be23b85d3015d155e926832f0aad256e053809a924b099454f9356822f041408b406b80d60092491c7d72d5230a2476c0b10d9612e2463cf431ffa400a426c367237920064008d51047e351a400c2370476367a3eacd631aca1e646ae46a18b6e16d43508cfb1b351e8602c82668da72c141b5856b16911a06055819904d10dce06d8dd486b32494af9807a84bb097411d823f1bf5097670082371c81070e11f8ef0834304c45ce414d94ce191457e8b2f007e1a0495681c32d2a2d9439b8359034237c466c814d1001068653386812d2a5b2c5b2861306e60c8c57e800d165e068456287d483435a545b296cb0d020dcc5978a670342121436941a183421a1c38383590d020714b538a6704ba3df49998f8484bb0684343870706b25a545b287370386191495681c52d4e2cbc533825d266634bc7408227029a3d2212ec3592d2a2d9439b81c30c8a4ab45978a6704ba34cc0a64359ad2a2d9430996cb0d020dcc57e800d165e0b141ac8ac52d2623b21acca670d025a54b658b6506e60b141ac8b2f109a1b4e36980dd0f4121360d083730d0e5a9cb4a96cb058a0d640e28b2f10990d66b4a81c30c8a4ab43408afd007e2cbcb658b651c4a33846e18737044e38440a6c359029a1702426c2c50e0e121406e8ec726663b0a400cde5044e36f212ecf4d044e3a120e1d6a715fa00fc0d088010b5214fc3698499245a299c12e84770c1a191472a85bd0b7616bc956800d0f92070c07a42918522356400248018b52191453396a71caa1a041b98323165e2002411c32714ad2006582884c8fab5a4c42647a1918e3a1a340c7a115fa003434047cb864e0cbc68d8da92b322f923d0c373165e19143ea8a670e725a9c3ad43738eee0dca3add45916c91bfe2fa88151112193c312843f053619aa350cdb51b6617021b9cafd001a2cbc1b98c030d035a9c533864511e25a4a1e2cd010482363a0a6ca672d4e053412e43739426052c0ac853f0e6e1b4c8e9860d0c8a299cb538e5504ba2bf401f800d165e068400487c901ea0f1425b922d0b5e070e095837315fa002c0d0877518ee0c4c0e143c5a86e3a0a148cd591b750976b0381ff925a272c5dc414d8b4a176c3e48290824b08a40ff81251d623adc0a68dc084b3194c514423583e25a8a0b2c37702c9065626686a081db24e437040af80a602bc03d405380b2014a067c0cf0e161c547c39049058a41aa067d06d019e0b147c2870f1f15033e823870f2095006e076801b0d86065412c8739006208d43e083c513aa25842c88a130d960974098821b0bb2531c89a829f002e0074087896d28fa45a40678d1701a6341a076c01b0d86065412c873900621f041e289d512c216440768a130d9617ac10d85d9140213d4a639135244a11fc4b6453b86724e1212cc2591529100ea9e80cb08fe5abc98a42598bd608d40ca801b0d921b0c018821b026a13d40a8920302b209644d0872b0e3a1efc2dd90d713364f7ca924259832a35c411a801b0d921b2c36182590d5600c4004813109ce396c2e08095270e133c4fc8c4b0afa59fc2bf877f1c9e14ec70684028a77002429d93a5065e3ec229dc37528d614ec9d3891e8a7717cc44688cd06ea58745e99679187913d6089970289cf1cfc3ca43db9fb609dc81343b795962b7c29d8ad880ff10e403f4235846a1f0400d4235832a0d3c6b8801b02620edc36586c304b200c41e883d505f20c3c186830b0bd604d43e581fb046a258439c91352a0e1dd450089d5003a) (q (ReplayFast.packedGroup 6 0x149c06e8de88a4f095c17d89170a4e0b1c06e8de68c2b095c17d89170c2a0b7c16280dd1c4d185612b82fb122e1854293c0dd0a4d185648b82d301ba387a28dc61522cd0bee17d851a8c0f475c93c45fb8bb62102051cf6120ba418482c8ecf0912028a2cdc3c92b22243412c9516844304f45088221142910262e285810811101640082611aa609a41adc08d0587055c1b54295811a296c589822c805f00bc14a835b080a05540a8877705864f8c47d8e8f04820b14a4342c3847208ec76982c30fed101614a802f08090d6e0a88295005e0d6c202cad106a60fbc07a435b82aa166c3038e8f05a6521c1208f36852b0fbc14a42fb85f63b2c1628ed485f70b7c1698ebc852b053401780f5027605540a88159052a0d4c1ad82fb0e6a214a17dc24101ea00bc0aa8151029a5a9c14a835306a220ac11a8b63105607140f981e50bf6101472e90b11fda428c17d909c8bf703746f8440585a6410c8238fdd207a389417dc2730dfd0a5607a81b3ad4e053401b81b3105208a49478eed1df60d3c16f8ee7180609b411a8dcf04463aa40e786ff1dee0a260f98b1e84470bec0f285fa8367053401b96a71d72481473b82d305be3aac601834f046a06cc58f85fb05f604920d9c1f303ca049201bc227048200da017c00907de03d4017813b02aa05440ac8825192a316c0a681b30512461c39a8227006906ce07a8009069e32cc3e6402fac0e121407a813b02aa05440ac81b30c5e215472b8d0b16462d3c30f863f29e2243c1ab8e8302a20554017823904460b9c73b402f82aa05440178bf701c239cc74b8e9b0a6a10ec2028719101231c445482950cd9243e72b92a505a20b4c487485581ea04ec0aa8159036605441a988551f5608e439a485581ea04ec0ac835b10a72a84317c009051317a43e641b3ac0e284c31e8a21169e1a744904037a04a00dc0a88f4e806f5a9c80d862f05be0b4c8008ff5046a386c1448b1f0bf6408c17682fb006e3f64429864f03a60f8c0d94289838a07cc0f290231fb210fc32786ff10aa0a243354d13812602245144d0f829a2cbc1324a138b6a4ab450996249a1700d4111822719ed341e63c959918dd1e5634c87949a0300c43a6874f189610d430e42f3872e479c1794cff99fe3f241668fa699ff0b8c164904099f733ec6fd8e03059a37da67dccfb1c4e0b8c7104cfb85920b447224cf5831206341304cf38956581a515ca2b047e08dc7e54cf186fe16243ec95a30e86223cb6391c329d91ff619c87fc99db0ce49004aa38bb62a8a675c09d2535338600496e299b337146de82df1ba132f63be877f2b3e1cba65ac5d52c4532a6aa68af0994301145b54ae782ae461c25f95ae95c72b9c2808ae2991755348ab4c8982ae264a602c3831809240e56d8adf12061d0c3a596c715b131de2e2946492072b844818ade98675bcc56d4c2982ee19a427a4855914a2154050933a8c4718943118621214500b6844802d20f9309e60a8c1b26162f52602c3892c511e4e3c99548903f207c6028d2705c23502602c2cb059234825e9c38506ee309a5dbcc05047a5bea580cb0114c121d643a84ca96031a8c34b8260908302c425e481f9afe351c1678d2888b75274b5e845a8fc30164012477999e6037468743558a560d54957856b0ac221043eb81f1009a344c23784a30b4e16d4b538779176e0794323852f16021d443f08bd30a62207c553824b057a00d4377852b0d661d2c6798d651b6e09ac02a8ab08d67517c3598c7090830d543eb852b06aa191c297856d0ea221025c0c6210c9e285a580c3550a564abc58096a704ae16d42d38bb7026224c6ab3893096030d54b538355103f013429592af0b7214c407f8890903b14ac01a89910fc630ca3f0c52b06aa013464447d58faa340c11f8d0a8fab08f469e468383d22a22339c0a500490f161e2829d054231c21e2cad905462c021aac3550d4219cc01f868315fa53a411a83c50faa090467a82df1a1d1a0e3508355087214bc29885a70fc235a400d824b006a2a9415e86a90e6a1a0c377409b813600923f0c6a106aa3c1a339c5610ad611b4339868b163d1f561e28d3505be36e239accf51a1e0b4c67f46ef9a6a36e41698d848d5336ac69682d31b0119ce0c485610ad611b4234863b0b4e0d542dc86a102c2006c1258673026200245c0852f0a4219d47d686f70f9919ce39186731f591a8629585312a191a0e042873486ab053c5c083550dde04c21aad341008a2e040c485b70b6a14bc2b5856106aa11b423495090d1218ec34181e9163209343548f95014a01aa1aacb810ad6158448b84670dde095cacb8035031237cc0369341008a027421c8531014a0094028950500ba552c26c861f0bf205fc0b183551b3e34d41728db886ab14ac40e870706aa344468a82e51a3d0d5634985b90b4e0d5440f87e10d721f5435081d1221d207627285212aae1304a359223112e1fb4072826f06aa021c40e80be8ddf565c0aa86ee97030624298856118522e0402296a9163218eca82870c970330a42da856b0b4e158425e94e9150200fc5c04c3d806a30ce11382251a0530a62dc85b50b4e02c425e801b112201242dc91c91121301660296fa890f00cc39587270e3a089c11e8bd92016121c8074aeb82620fc457582d912a70b7c73e49519e82089c4a88c291da92486490822312a5) (ReplayFast.packedGroup 6 0x40aca2c84d11269033e3e0802f858a00243e6875d0bd600c40058375026a00bc07a801b02b205543d180cf09ca0e542b481010ade15e40b882ef0b82112c8e984b908f614f450888ff081a0cbc60f83ed089e448c2c280f925be0912227cc87089d112e27283a10326452c233804122990fb652381350bd617048e9847b0a7a355c47f93f3196d0e5606780090f9a0b140ac813506ea05dc1cb87b70f762bec6c3895d072a291caf68d56872b00243e682c5005e04d40bb80f50036033c27287bb00162762067c0090f9a0b143d18151005e03d400d813500160dd41f68177072e1eec1ca844b0eee531c067444b86ea00241ca80f500365b1c49886b30e9603e4aa243ed80121f3416281010ad20fb40a8800b08960c8c3bb913d0a35185629082908a3724c489186b2899715e42b7955d09c5112e01784f50af215a43d1815502a203d400d875d0012112cb648263205a52ac35384e32719112e0b8802f09ea15e42b785690f46055407a801b026a17ac01880090332092c4dd8963291259042dd85210ece30942258823065e346c72686af01a63c8a1f6c0090f9a0b143d180090f9a0b140aa815102b200bc07a801b026a1d742f5800b12de0fb426592030ad215bc27a87810896146c3da89710b8228a426692e51af1146e06794ce89970fb44b780090f9a05540a88159005e03d400d81350bd6002c1ba83970f760e5457c80cf193e2da4514444b9e22034c76843db9de23bbc3848ef2872b291c52b91852d7230646788c7c858b05bc16242ef89ca00243e685bb0f6a2c5c26d801b074202c434742c582a200243e6802f058a0f3417742fd8e92065c63042c58a360f6c004802f01ea006c0ac8155058a0bf42728def241a317c2858c5c85fb00243e682c50bd604d4017851b07b605640aa82fd01ea006c00582cf072a1ed426b84d30b8236bc38a8dac872b006c3ae80090f7e16dc2dd96df2bde59fc22584da858b17ac09a80090f9a00bc28d83db02b2055417e80f500361d7400582c50f7e5b7c2cb852313b20b3e60c8c7d26c231c2162c5eb00121f3409a802f01ea006c28d815902aa0f6c17e853d09961ed4a0485c11ae20b14291835504c50b162f580090f9a1ed42e0852f1b0612ec6988395059e0b143bb8b651845132e3ae80090b6a16ec2be87bf28ea1dd43bf85972c5a148c8a88e4e85fb02d400487cd0eba108c2b582fd0f7e170426a86d908e6132c29ecd931ae6291a265c30d0b120abc44588710996304c63594e318c90bf62b280f5003600243e6875d00160dd43c185bb0f6a361c18685890a4e1d0c3c0853d2d1623bc63886af0e921a3c26882fd0a4514f663e8c7308120a845f5833915bd149e2c4912511fa31ca28dc0090f9a00bc07a801b026a1d742f58031001614ac2ec85912056146c0a88155227a516400987770e9e1efc2dd899b0862198490c938d16b612ec1d091531ccd146e3db8e5a8027164432e801287b700241ed88f8889f139427c920d1861112e4aa967504c50f6e49891b128bd0e56004913b074234c46c182d31b610bf629084490bf500be017821a844738c40ec8df882cb16240b241259fbe187201bd6a7046a0be411180370482049201bd6a7006e36fc4048eb91dee3bb46e78ea904da1bfa17dd22105f600dc94742fba44208a490282d311e90ae69d28b992dd6305a14fcc15072a31d2144c2291e8109ae7198e5d05be37c20d2c375223505361bb912880171dcc3be8151029a002c29387f4829b055400581a50512053459d82fb12a209044158727104906961f7800b0062069467e86350e4e24b41d785e90efa03d4b03877312be04ec2ed8a02834b1df400587730a79002e1f7800a82970f6c138826b1fdd028e8c5918d0e910246032844f09a210da005c00b0122086c051829f1ae2006c3e085e90ee600240aa815102b2052cb6381a508960ae439f861f0b820bf40b986a704c606745b4868b2c5a1494148444b8016024410d877d0ede00c4225878b0f6e1e3486b94fb0f4a005c6d2444b8016028c004928902fd0c360048c1718f24d84637429f81d65c0c18690d723cd06963bd81512d8e4f5c48b815902aa006c3be800923fa58b429286bc8147024410d8d710036002c2f487b5014605540ac89711451028e048825700161ed43dd801b04361dbc3bd85e9014633420cec6150fad028e6b8813509ea15f490181590e6251d4227844b0971024600587c1005d002e67e87730012002c1a9821b0f9a1df433d8687033a146a005c77d0c5e33f43b98009001603a48d2815b14520124560941901fd002e3fb829f07aa18bc67e80090ef61dbcb6388290f9a1c1c39086850d0e055451481a522a2002c6d2884101220b7c0518ecf010a3fea048cf791e7e39fc7bb8f751e8e09dc0484841a13e425c84e901701223ba2414c51b141220269dd8ee704523ac2317c7f70ee61df40a5884d14c635c431788088fef1fdc1a98d71109a17ac09a88098d4e278a3fbccfd0fee055451447f78efa002448b87f70436095c27a87cd0e5a1a1c0d28b690016003cabc817305211fde31d80092866067228dca2902b6146a3b1cd3f1bc2389c1738de68a37146c7d046bd8326393a317c3d5053e352c6c482dd1b4d0c3618697028c3f1efc8f387628c2b1a2c8a84033806618ac24486bc8a4f095c48b82fb0c2a))) (q (ReplayFast.packedGroup 6 0x1364a9c94591662003c01f968d06420e5c0b9829109ca0b7490382f7073a225c42783e52a9e0bba17bc0092b2a2ffa16ec251005e09143e080372a6654e43eb945905ba09ae135829d06190b76128802f002609143e080372a66136401f80f504ae54e43eb94590ee217ac089877f0b6e4eac007968d064205cc14884e5072e006c598832306ea0e7444b884f07ca0b7403882ef98ee0692128c02f002600dc12287770f821dc41ca806981ea092c12882ef2bde1a944268151043e4ef4034876285df1a9c07a82510496044c09a85eb05de05dc17c815902a2170439a8fab01a634441738d1e85df1a9ca57860b055a05cc177426b80122bfc1358b0685df044c2f5832102b224fa122c339002500de009833923ae086c009800b0eee1dc43bf803706a625ec180403782aa05440ac821b006e2a04685890f06ae41a201bcad1006e0bea092c29907323382067c693140d01a606b80dd009f398473882d31cc9009e2b5852f1859004e067802f004e002c004804f024a03d400d859124021d343b0929f0bd6044c815813500620544a2c8013048a01a40bb42c5ae1e3172034c0690bb214ac00d80310e5e112417782c480d3005c034948285df0024305831d28fa139c58a9168858b1764295861d086e11f458785c124c25b043a242458ec240ac4fe806523d63f7c1228c3e804f049400480cf004e0c341628bc1051e0c32162c00904d633544f58c4084d700241ba94f52d1506ae1ba87da804f049407a801b019e013c3b08113004e04d42f5800b02b205440aa81ab063635c417782632d964804b3a826b01f2231c9b78e7b1ece3d8c0428693006509ae01780cf009e1d8408981ab0636049407a8155003617ac09a9203063e05646b882ef04c65b2c90e800b240259740318151004e0dd41628b0f28d61d241358073147238cc2448cd884d7323c6278d67184106ae0aa8151019e013c3b08027005e0dd41cb81730356461427289d2835716241ba89d309ca0abc44688cd035631d46398a410b9225cc2ae89bf189d06ae07c8c7701ae3bf20d2c58918ea31cc56c95a32bf601c48f8888e829b247c8c685c9053a2c0a092c04f0ec2044c01381350bd6002c10d83c727b205640a88155024a1862027c0cf029a013c6408bed034a4c2c63a41a5819e05340278bed001231ec640802704d633c460e404f819e009c0a68375034a06ac2c4826b081a013c479426b8bb2164429585eb0436241ca6181550c3106ae013814d001600240d285d90b222f9c5a38c170436241c0848c7917320eecac381ab11ba2b6c41a82f7035207ea0d2c00906ea341c0d28beb2dc231ca0d2c3752b322f942c48ca2829b009c067800b04d60534606800919aa059467c8c48829b002c00483750606301c0848cf9279e53d4621879f199216440d28847109220cc41d88cd218605343a9859d23fd0c0e1ba85c9123e33e49d1426b86ea09ac3c2968b060617242c4891f11fa1d0c6638bae86072d4c004828f16ed09ae004826b19f250ea135c375150609ac6008be919f22f6a135c375150616449d89185231613dc2838bf517f23c745f74027819e009c1978d1b1b521e1400483750f960c9c5f38589009f23f43a18cc6804f0024067802f00160dd43b08027072e0f1c0278303065e0e4c1358c812ab25a2c2c4831318e909ae0678027078e002c0178009072e013c3b08303065e10341c983750b1209ac5ce968b172e0c4e9aa941884d7002c01780cf0012009c1cb83c7009e1d8418180f5065e0e4c2c4840d06264874a0c826b05be0fb45fd8b0f28d61eac2f9888f2386235c2ae91bb189e303c9b08c54881b55643c48c1a87db02ec5664313801600bc0678027078e013c3b0830301ea095c0cc819b0496006c08981350bd600c43a18775255a09ac2be83b702a25164009872f08920c4c100827500f50ede2ec8113161e19f49ed84331a190e4e07a801b0ec2044c09a85eb0062002463d8b9911d20c34815842302a25164009872f09ca11243149153161e319a181c0f50496006c181832f06620c3456c80f9076d0c0e2c885d9253e1d1426c42dd80120dd4a018902809f009c1e3804f0a563a443a180cf04d70dd4197830d0a4e44946678c14809f009c1e380cf02aa03d400d82630d4e04d42f581590b822134b608938804f1d840898135005e17ac018800b06360c7c0a8920300c605640aa826b04364f641588357024a28a468591870b820254012802705ba0c0ca2c804f12c2487404043038fa2331216ec76102264f64514871d0e56342c18d835705625b44018800b1fbe080c1c990690d8e5a6c3ba8e4f1cae0b7c16e8e731e6a3ce41818f30824b5b443b093d90a7e48042b081b30062461c5408641024909ae13585eb019e04d43b08113063605646b882ef072b03d400d815504c50bbe426928284d703d400d8113240600240678761063e0544017800b06ea09ac9fb872f09ca0cc4197890284d71d84089831b1ae2056490181350bd63f7c135869f0e0a139c88a426b82263f7c3b0831f2cba03d4125801b063635c4901815502b2018c0a881350bd60dd461f84e5048a5b2c90e920122a20b1458784cf0b821e0c177839d111a19bc197852705fa0b7c1f680dd072a09aa1f6ce7719b23a24138955a872b03742448dec85df0cbc5ff42c5a8ba0324b469106848b) (q (ReplayFast.packedGroup 6 0x15ca08880f100e0e7400484e5030241f42528459077745f4292403980120d5c01d8f191f8200e47f38057038e504440788070776060483e845901010eee0048357076f0984046839d84c657c201cc00906ae00ec7e09651296e422421c84590c4e0764a0a907d114a00e4403840521650e6e0a78f70869710e41a543998012078c0eb908915123f021c9c1eb1fcd073e00481cf03c63f9ca26908884a300241289090862b00241e5856f0ada271c49341ab80120c549df415d80120574533825f0d3a2b14395863d0daa2edca1c85db160a025c55081ab0e6e151c5dc4315846e08f474c415d80120c545338cbf2c0e2b14a238a3b09421a640ae43158012299c31e872b197e511c51d83990daa0e4c258860d0c221db43ba839b11020c521cdc6110c1a54b40ad43998d321a6c0ae43938012299c65f8a3b288e18f436a84a102ba1cdc19dc0310c390c564d98bb8804f15b401342fb9f4a2b8c2838aee85a7002478541ad80125a941699081008a2cbc846814f001206b47b782df20a607c40718e3e85a70024b529341211208a4805808d008a2a44597908d1b363674af885db0276264c3c7884d206a053c1698f6e85ef193cb33866a82171f243e084070f8e1f04a3087c90f8203dc17b8a9d1892042c60642f785ee29a45188a5885ef0bdc197833a85ef0ddca1642bf80120c520a6c08d06d504365ac8a9280670024019835704c20e5452f872e812f16b42dc813b012d00ce00482690012098417d803328e21dfc45b8aad265500ce0a7800904c2023417d9471072a354c08684e51eba22dc191837515d22d7c15f825d0f8221340a687c70f920e4c0fe833910ae0bdc0bf892702020e64b718073006600da1ccc0090706035c77f42f7801209844008d53264e0bda1c9c0091eba0dd41308d5305f61f044268b5f04ba51c4400810d07264f0c17b437580120dd215fc2f906ba0afc309821c829b0024046821d0c263d740a68bc909522ba21cac6871512028e0048261011a028a1c9cb410e960a5cb43437584c202341314357801209a21a9cb87172e2f145ba91cd17810d462c880fe8447392c111434f9c6638b42448dc4863f10e491b431d807602243f0431b83e25c1a161c00d05850c4e2ed8b48861b1bb437b921e860715c432e88c88603159c96642fb894a011c54942f7811a052411692f12b150bbe1c1838918e50b7631e82aa82870074582809714aa050c2e042c38f625a4a155c69d0da10a7e82882251ffd0a2600488b6812302442be402380463924849843f2131008e0118e4708824252011c43d004509fe0c68616845f296c117426b811a2d62131cd5310022d6212bc08d13261c940a887cc84a30904771424b847a373a122c2251c3508d604483e6844308947a7421b8e2e1c5484041bfa1121c3c84741b3ac5608fc11290248357176c9b541a5837e2d720adc7270e3a5544363415982aa4d0402141558262010c38981552d4e2a7c54081c502b224b4572813100123734575848718550566021813129d2003c54f8009057a0aec1e18ca915ca04c20aaca670e722d94b5389ca81eb2bdca0384f9148d010e021813102b204c407a869d0e26176c0048cbf02a905661b38b1082ab50e45db83b2821b0434a9541518f1e2c4a0a6ca5b127e2f32092c2e505ce3f02086c23b0ae903d6004826104d2023409880a39002354c1614069851220aa004c3ef0011013e3a696c6806703e4627402f8b222d1200dc5e72735004e3a6874f1366084c30e400b843e1c0c994400999a2002407a800b06a20d3c0098777005e055400d872b02a2243c0b982350521006e514815105f5002e00480f500261ddc0ac815102aa002c00d81b31451006e019800900d21aac1438299024a2e5a005c5eb06a6530c2b7873524062c6c12086ee8013004c019802f0f8200c400d821b07a200243bf87710bd600740078531021a51748638bd1240e32f2004c151006600bc00987c104360f440348777067a0c8c00482b7001601b40f888bf0572053463b8fb7053e17249d3400b843600cc15b815502a200bc00987c107a20cf403487770efe1dc409a80310016013c12581e503360664051817714220a4487485790e4a16ec24086630f5d028e10d82b702a20f4409a8031144a028c2da80950441053607c92dd053d028e0aa815102b2086c1e8815b029a028c06e8deb1bc6379413f8de682b7002427284f101c6569c7028bac829b086c004837501f20a7c1478bc1178e2ebc8c240a39cf239dc73f827f1ce9013e2f581fd0ec6035c06e804f0e6a0e6a034c0130eee331a01bc589193500ce128802f002600dc12287770f821dc43bf806901ea006c0898135064617ac0198cc702b2055405183972406396c2be8d710642018c15680c90c02003426c8262814709ac1ba814d034900ce0178013006e09143bb87c10ee21dfc03480f5014600cc13540a3822617ac01896c701fa40ac0ad83b6806700bc01b80f5161e094400982450eee1f043b8877f00d2006c089813506461c1c2f580a3072e480c0a8815902aa396c2be85b51ae21bbc01a873506421a4c0c28085055a4fdc300864b2d5e020420c87790d520fd424482ab0065028e1ba80a3034b06940d58c3b18ed094600982450efe1dc401787c1006e03d400d8113064617ac1ba85b72a664eac12882570fae) (ReplayFast.packedGroup 6 0x2c476f402b8012000c847807b00fa1c94269936d0a46121421c810d1f820984134802b225e44dc43984a5039200b2086c00900f6000c847810d226e21cc720824d2d2d04360048003211e01f403d872526da134c05a80391b3e368413280b105360a645238c6910ee29dc09a92f1147e1ed463f407d85b601ee004908301c2036c0718edf1e32390403d817b2a8101ee004908301c23b7c01c807b05360a8c28585030162317203dc0090006423c84180e11dbe036c78c80e31c82586483a8059007601ec5268cdf250a57447f38fc104c210e40fb827310e63da4844407b8012415484180e11dbe036c78c80e31c8200e4001908f1b3e368483a83e100f65694004815702921a7c0a78cf5063a016401d808909ae1bcc1169535134604f4184873f250a5744130861d03ce191c52784b52be101ee29e84d7045a1ed43e640398012000c8478131007221cc132817900f6420c07195411c8101ee0048003211e134c044817927fa0fc41cd8e4080730024098829b050e000c8478d9f1b423c6406b80db01a639048418edf007605f40a4814f19123dc43c1872507e2291c82a811f2c362f3a016c63320f900ae004865f139a43ec11840038012000c016908300561b6407080db01c60a644b68edf1e3239040448ca100b22a2c086872f1b0e05ecb7a92848007002401690830006038476f4003801200b4841800301b63c62001c0090056093480682710d2a00b48418711008a00e403d8e4100fa4224326950103ce3f9c00195b11146211486484f30cd901f648b802a80f70024092802d801200ac36c807d1c82037406b8edf1e3202240d1802d1fce07940f4819f00c6415484481bf20ea0f84326827b00f609340f6900d10421a5494c407b801200ac0d1802d1fce07a4844807d1c82035c78c80dd1dbe00e46508181090a41f499d8625087e5802016c00900fa390406e8edf01ae3c64015827700f632840c084852d4a00b203dc00900fa390406b8f19035201ec272917d13f906a6004807d1c823dcc407915b0056037476f824d201a082401c907503520a8c1cf82828353002403e8e4120ea06a436c802b01ba3b7c0d1827701ae3c64044804500f6486c0df81f320aa0bc418b8b6c8347002403e8e4103963f9c7b9880f22b609dc06b8f1901ba3b7c03d803900562abc89c81a30546403434a82830412320c1cf84c12c6241d20e5c009005601f472080dd1dbe011406b8f1929be0ab20cfc0092dde4bbc132407b801201f472083f120aa037403d8ede80fb0024015803f00fa04c45459089033e3c64b2e8fe707e2072c82a419f80121b64015807d00b204341328179135d0436098803f03120c7465092852bea549203ec02b033e00fc94280090db200ac03e81f5037e42240ed8fe7033e043480682710d2a099401c843908b2073203ec00903b63f9c0cf8059021a4034138869504ca00ac01f80390db201f4b0a843908b242240df81cda0fa189417b8a07090a32820cfc009021a4034015803f00723c6404381cd1fce079ca5b96ed08721164844907d0c4a50544519147165a067a0e6c0091e32403434a8039005619449e0889d102a44e4545888903e2422482a83e91a1e4242086c009005604341268edf03b63f9c0e695cb039d076eb2e802a839b0024015810d049a3b7c0e681cf81a63c620e6c009005604340e683e3104209dc82a803f00721b6402c899f20ea0f8415281bf03ea50ba0e6c0090ca2415401c8859050a41d44cf8f18821b0024015803f15164224326810d03e2079c82a8fe703963c640e7909107d2228c1f18859039a41d481b835d14d5073e669802a839700240158aed102a22241f48afd21210436b51802a807300240e2802b021a00e472081e3073242241268b4c8073002401580391e320714b2e80811fce0744844846503dd043600480391e32034c76f40398012071401c81cf1c8100e60e2802b007e5402015c0091f8200e4086802b03ae390402c8269001207146cf8da12c2a42240e581db07763f9a14ac22d06ce0a52015c00907263f9c13482610072367c6d0839d2a8254d47208a2f00550e7600483931fce00e4689826904c233d40868d9f1b4205bc0ab836b016200acb7f8e4100b20c221c9c0090072344c134826119ea04346cf8da100c6282cb23816f099e0c261168a552bde0d9c184402b801209a40868fc11ee61f9401542db89ca45f20c0c4a5008e2daa086c0090072060472082db04d257441c980090072420c0c08e4105b609a43888261073a3f04844803b1a26367c6d08277250a10e40868f68873b07dcae842db801200e40c08e4120aa002402c8fc112860b6c0188f71007a03a4133831d04610e6e03d905483030024092c0e3210500e60048f190072035c720407b801204741cd402b801200ac0c090890de241f201cc00906ae3f041ce803900a201747f381c72822203c403807b030241f425284592b02053c84881251ee101ee004803b076d00e6004839d00720d5c01d82611f821cb4844807b0012076431384390a321164a0a8b5f103641f21ddd1f720a90e7600481ef1e3100e60048f19007207be06d9082807300241ab803b1f82139401c81c5073a07bc02e90890c4e0f0c05891ed20fa06044058889282a10e41dd43c380120eda1cec009007207141ab803b04c2023478c8fc11fce)))) (q (q (ReplayFast.packedGroup 6 0x23ae0be81548013002483c48e98012502a10dc00904350a7e004829e84c70024131459b8012166a13fc00904fd06ce00481b291bb002461e48c780122a8a45fc00919e9207e004881e916f002455648b3801233ea454c009160122760048bb690030024400489180122f6240ec009103921de0048cb490b3002448d468180121a0242bc0091321090e004824286b300241ac425d80120972115c00904552156004892490a700244ee484f80124d5a420c009112120fe0048a3a9077002464e483580122592418c009145520ae0048af09053002455a434780120d1a410c0091319206e0048936848f002412345058012141240ac0091305204e00496f090230024475480d801225f23f3c0090fcd202e0048bba9013002480e48078012545a15ac00905691fde004949e8feb00245be47eb801220320a2c00902891f860048b788fb7002451147d580122dc23e5c0092df91f1600492808f7f0024b3847b180125ab23d7c0091e351eae00496aa8f2700249bb476780125b723b1c00928391d6e0048b508e8b00246d14735801227ca398c00925751c4e0048fce8e07002459546ff80122a3a37ac0091ae91bce004894a84cb0024132460f8012183a378c009129117f600485fc8ddf00247ae46e18012271a36ac00929451b1e00489c08d7b002455f46b380125722354c0090f251a56004892e8d1b0024967467d801250e233dc00926bd19860048d528c9700249e3462f80122982314c0092525189e0048a6484bf002412f461f80124c9230cc0090de9185e004894c8c2700248e84611801238722bac009116515b6004890a8acf0024751453f80123e4a29ec0091a91149e0048d5e8a37002468144f180123572273c0091db9135e0048d9c896700247f244a180123efa243c009210d1206004907288fb002483b446580123b62227c0091e25112e0048e3a887b00248034437801241ea21ac0091fc1101e0048d94880b002478a4403801241fa1f7c00921090fa60048e4287c3002484543d180123b821e1c0091fd10eee0048d46876f00247e1439d80123e6a1cdc0091f750e660048dfa872700247d74261801209821bec0091ad90dc60048d9886df00246cb436d801241c21b4c00920650c760048f6c862f00246734309801233a20b0c00902c10bde004836e85e300241b642df801238e216dc00921010b1e0048e3e857b0024846428580123912141c0091fc509be0048eda84d300246e3425780123ef2128c0091c7909260048e08848b002479e423180124142110c0091e2d087e0048f02843b0024734421980120dc20fbc00906d107ce004900e83df002480441ed80123f5a0f1c0092015076e0048e14837300246eb4159801238a20aac0090262003c0aa813b02b20fc41f5926b0372054c0ed91570b62073402496a703c6050c07f41938f92165c0c941e394ce51c20edc04901d203fc1b289068373002409d96a702c2322c2ed85d92d9628b43a480a103720b5c16c8e8a837300244a9825082b300240988713153e2a8ca744155801209940aa83eb2db1003e004813102b2076c0f183f102f20fac00781ed09661f14753400f8372003a0f6c00902621c4c54f86f51649078e0048a3683b7078c004813102b206e49a08b19165e0fc40018603179a053c0e781b305be076a0dcc38906fa31020acc009026206e41f881e302b24d040a78b19165e180c5e681b3039e07261c482df03b6000a0acc0090262078cb5383f10712003c389815929d22a7c006940b164a1cac4a8892d0eb5003e004800304ca003c0e48b3f14a5078e1f881310086071c15f41b9826206e40f187c9053631120f1c7c507d60fc40f6800902620df400181e3039208641538c93107e532a0f6cbf10e2506e60dc81ed02f200240988a6906fa000c1f8800f0392294c57e8605167e06cca9881db05be073a0f6c1b903c70afc09841b9837205e453441b982620df40bc81b902620fc40ac871d0e56071c9a081e283d3002464a88250d321a6c6828c3d0b81078e004952908065bf20e7c009039e000c1148f4483b700241148ff883a308fc12241cf847e08820e1c1cf0012070c1208eda838709240e141cf800608f477840978b66025a0e6c0090fa9072e00482411db90726004800f14a6180c57e81c9179a06cc1148ff9058e3fca0e4c00924d6094416382411d7d003e004800d001e0114024826524d6087430982bd04825bda0e3c0090f26057437041bf833e1c020d4ce19203d068e23d8830833f11dcaf541818012097c2558260827b04e4b204125886a15f40338662823f00240868fb305ae3ef2086c00905c25c3205fc0092c0a2242000c64f225a20440009256810f002402c95a52266099203ec00903a2071c7df407b8f1e57ba016c6910059015e1e58a108073087c4d091b2805b09dca79402b8f0a586a001c00900563c640698edf021a02c4004802b1e32034c76f802d021a0934806808704de01ec06b8e410006423c346908900fa1c9401c8521098259747f3805715da204c3f59617017d043600480390006423c03d8725050e0a64970402d801200ac78c80d31dbe035c720803b00fa01ec01c8003211e367c6d08261011a00b4af885db0292095a016c0090006423c0158f1901a63b7c03d807d0e4a00e46cf802d0292055c04587cc805b00240158f1901a6) (q (ReplayFast.packedGroup 6 0x3c1744813801e204a195c00f065503de00780f69417003c7264a09801e36a2488c00f122104be007812e9407003c89c49ff801e57624fec00f1b1927ce00796b893d7003c4fe49e3801e55f24eec00f283125660078958939b003cade49cb801e346a4e3c00f2ab127160079420936b003c4da49b1801e26c24d5c00f13552676007899c9387003c56d49a9801e26a24d6c00f135924560078914934b003c4d249c1801e2fb24d7c00f17d5268e0078c629343003c56a499f801e31624ccc00f14dd26560078be09327003c62f4991801e31724c6c00f1331260e0078c6492fb003c634497b801e31b24bcc00f172925de0078ad692eb003c6094973801e29c24b8c00f17c525be0078c6692db003c63a4965801e30524afc00f17c925760078c6e92ab003c6354953801e31f24a8c00f18f125360078c729297003c6304949801e2b724a1c00f143524fe0078ad89277003c56f4939801e2b8249bc00f159524d600789789263003c4ba492f801e2f52496c00f1821249e0078c16924b003c4bb47cd801e1f32490c00f19010f5600783d4923f003c5ce491b801e2dfa487c00f172524360078aae9217003c5cb4907801e2e62481c00f173523ee0078b6c91f3003c53a48f5801e29da475c00f14a123060078a72917b003c52e48ab801e28f243ac00f14f1217e0078a7a87af003c1eb43d3801e0f4a426c00f18e120460078b9e8fa3003c63f46c1801e31ea33ec00f1839192e0078c1a895b003c60c4441801e2f9a1d9c00f04320bdc15983d6838f05ac4ff857c81df28740774033806616b42dc85b30b7e071c25886c12d4e0ecc12f41c7838e0d66b538356838f0524019d6a710be00cc42788ab10be18fc36080330fce1f4442787c1109a071c3bf877713ae1c9c325889d094606ac33e871d095a11c409281430fa22134408804b01fe102c059844106b222ca42fd6a700660d5a3e8c67d06ae22743e842bf8b2e4282019d6a7096200cc42f88750a8e0afa43ac4b10066217c32187370ea1217e258885f10020d56295835522a1217e24f84af0f8e17041b3c00f286d0afe15f826106ce1262415c00f16cd1ffe5e28c77179505a623580b2822f045c2d180bd022e05a45ab859f0ffe156443a47c9a1b602ca367c477091b4b2c059434184a239241a08e22815f143c057825087531cac004428b87961acc0a0828b00ad04a6132825f0c821b3a059c0b3051e217c0948bab0f822e9a18ac5fd0f1e04d42f4831515410e9e1d392f2825304a445e88f5016623043e48b530b920e1448f83a9091a20ac5b7448d8f4e04a445e80b30f922d4c42f87850f3e23d452b848d19192306059890301662f4c09488bd11ea2a0c19787a70f0a17243cf8d6717ae123461048bd81661f1c0bd82a314f904a60598163117a23d4460924d025122f642f80b30f8e270c4e28029192d217e15180b28f93240c0594747865e493a059c00f18aa003c45e88f5016617648d88c4e8167003c45e88f511f6315c2c495a3111e470c44688cd0cde065c627859101662f7c98080f110265b1c3a3874310bd02ce00788bd11ea23ac2c495a3111a19bc0cb8c4f0b2226543e488132d8e23e43a387430166303a3e4c00f117a23d447d8c5711d61624ad1888d0cde065c627888f238617244ca80f101f603f49058ad31722506426487430f922e1451291d7181d23ae47588fb8f82003c6298293172123ae0078c5714da22f447a8c55172224ec8ca48c581724be43739554917b1f0c0078c5502f629b43e38c53020a315c45e8b9090571f0447a882b02520e144754129865e162453f83ab020a57fc094482b91ea23ec48185c90f0a0e14462882b123d240e1478ba891f7475c08985eb0ec21f0401888f52056019424688f9136603045d483ed0f9123e68eb81130bd61d8481580650bb204ecb6393d50de651640b08025015a5602246c00f0b121e141c288fd00561d0c35594712d8e50643eb83ea8253123409448f5974a003c1478c508ce702ac33948f3801e587a475c00f0b9224ec48f482b87522e8a3e4c00f189a0a3c5d04765878e20aa386c1350bd64a24a3b87a28df7112c24482688d7b00ec01f83568c4f01f40ec853e8bbf0d5c5e682608933204435443f1826a28421f5c14f06ad0f3e09d856c858b003c1628501186d0d963e1817f801e05fa1a6c00f2dc50cf60078c1506fe31ca16ec00f12dd0b0e0078ac3051e2aaa157c3852bd90856007833c83ff003ca1441cf833e45fc26f41c9820a44620bec17d04be0b741ab417d94ce5a9c0be81c90bae2d220e4ca672d4e05f41618afc82fb07fc132415d80620054006934d0ae905562de81608263003c1e74043813a0d5a007c00f00860fc409886a901da053c0ae8356801f003c098817d2d520552007c3eb001d06ce24c8a5b04c9064e0468179967a5a4a007c17902fa003a0bcc8eb02622c6430181790eca07da0bcc7c9026223ac0a7834d02ae2cbc9a081791632181430186012d4a5a9c0be86bd008a0fc40c481930536291c2c482af111e470c10a920106ca073c0d981c90bbd08563138a57042a1524546419382fa055c0bc813b026213940c9966b0c4e0e3c8e986fb13b223cc523419387e20ac43b0920122e61c340c948f389ca04ecb358627071e08548e994928d7b23ac09881570d7923be85487152159) (ReplayFast.packedGroup 6 0x198440081de800300d400381af0e56055c130808d00021984400836a800300d4392872b000e17e40018707005a0924163839907d2193c348827700023da445d8884805b000c01684b307c212847b987e5092900b601683c30a7e1e4c0ee402d8006193c1ac81dd04ee0eda003c0350bf200d439281af000e129428c80b3080610d4254872b0e0e00b403783170612076c0a6824c80df09dc001806f00aa0934adc81ac80ab078c21f843c805b06bc01a84a50a3202cc21a8725080609dc3c984850e56000c3838205142e09541ac862b086d001e0d780350e56000c39287072b2e0bec21c80cf005a0f0c25981ed0d221e4c8888621030a08a4138814f1146222412291471132209ca15943d0dd20a940038789073e17fc08e875522c500b606b80550d2600b202ac1e303e609dc1ac402d80aa08a40f783e104423dcc016921b101e456c104839f13d612020f7c22903dd033e12482c703b6188411480ce85f702cc8a9851f086a100c26086910f2657540ed82772496211411495b0835f00d439580030e4a1c1c1ab830105020bec0d743598c420154b4e42fb80aa037427383d10c4209dcb4e41af8f621c1c16383e904ee1884327869105f601341ac87d508721454a0a96311146222416f83e31132209c0d786e9074a0a921acc6910c421c1c24283490d750bee1f4862105f60d2645888a710310c0601a872b00061c9418080b306920906120826886931cac00181cb087e03741ac84648603000c0e586210e0e10e41ac82810c9e19ac45188a507c6226c17d82870be90bee22582691a3a0fa2140c24901ba159a12bc7d706ad07be3108a06806b00243b18235008e022401a818903de454c95793930b1e5494a5941ef801208d49a080030e0e1214019824d04aa038c14182db170207ba12ac249058e2e040ed40358ec608d404487c70e0e07f401a872f04c21f0412a8a87016109560fe8235006a098435187630012011c5b5825504a24afc17d425581c60a0c16d82570c9e077211ac23501c60374137423584a2038413441d995ea1c0a0ebc9c3127e286c69540f5ab8e03be1ab863d1499020e39587cc810332943e640358292053c0ab80350e4e18d44e2808116c218d4393859281031c9c29587e3078a1dcc3a2407d8bd21f3201ac98b00fa00d42f285e70a7a135c1be81d904aa284c14c872b138625dc27b8370806b01f4041808101de00d407a8a13016103d64c5970b03de078c1ce81d9159100d625584fb08c65c2c01a868c81df0204041807d03ae0ea431387630012022425880472be22b2412a81ee8103020c0ab814902f617dc2fc808107521d8c180949d01ea08d2040d209010210bc07a8a2d2ada12c48c4408381de1cac1d48a550ec60c0425889090c621594215808281df03bc04040f58ad614ac3f1846681df03bc395814f241210bc02d84672ada12c43188a050eda44fa077c72b2d121f8cb82407d8f7e01f42cb808080fb1efc04087bf00da262c077807d040a053c04e80f509ca1cac2fc8459278a43c434684f1080e20fc1dd8349078a0a042e1468d807608cc293c75d0f9903d64c580ef00fa055c0a4852701ea1a34215956d08ce12c44ab468d931603bc03e852701ea1efc01d82050d1a12c40588467107e15dc119468d931603bc03e852701ea10e43df815702921a34904842f145a55b44abc63123111a364c580ef00fa03d40a483a106de0b6c12b828315ce46fc3e6870f0f6a0fba07ac5e50bce03d41b84527887203bc4c587070d1a14f426b91bf0a4d1a363df803b0d1a119c2bb856b04651a363df803b029e052425886311f221a343b682328f7f0ea43df89570ec611bc8a6937c92af1cac9e28157029212ac39585f92546505c3f147bf8b2e0ea2077c20525f6062c0ab814f02920ea43df84e501c61d8c00483170612022403184b1008e03ba3dfc3a902ae053c0a4898b0c4e062c3b186f100120dc41b7808900c602ac05880ef92121f8c31f9187004a15e421680ef0d19189e0ab814909561cac9e286270fc61154a0b462789561cac2fc9588875302cc85c83a9001212ac4ab41df852a12620ebc98b0f7e1df40eb81df03aa0e620ebc15903ae0e4a03ec07d0c4e12ca52ac16907531c9c1d4440387d2100c21f83e0886b092421a843f0965002623580090165294e21f80b294a314aca374a4f826a0f343d19289144a14c489d4a4d86ae544c12f4a4186f6587234ad49d016501d603a80b2851714c450a420d8c1e03a440d83cb0bd6176407e85910d2a083414546e1903617f41e58135154e231c30c86e1192128fe3bb96c6947b05ec3e64a3b822617ac1e391ea946f151c3c04213885602ca005ca6b0016084ca574a3180661b2a419d10d18120f922c9c0b123110bd62c980b285970424445888f1066470c17a82cb26010596194816491ff02c41ab826501262c3c06480cb026a2104ae387d72849021e58780b1145e1a1c13288ff2c8e021c10048ff812602c43f38b0f0ee2176c06480cb1026019447f9140945f05ec9a580ca945b164c2334a2b9bfa09441648e22801f003ca134353801e0d4a167c00f059d0ae600782b8881b003c20642fd801e0bf2177c00f05dd288e0078c049443003c95343c5801e0f12179c00f05e528760078c269437003c6194853801e214a509c00f164d0ee600783b885d3))) (q (ReplayFast.packedGroup 6 0x50a017c761005d0dbe5b9836e883f171c274441b8282216220cc13912b5092e2d3824a8493011c124413d814e04f2206c7a70819104e21c8522882310e420c440f8872107a205c439083502ce23780b2880f119c05943db88d202ca1e8c41101650f1628680b2877f145405943bb88ae02ca1dcc45901650ede20580b2875f114405943ad889a02ca1d5c44901650ea634480b2874f1a14059407780ee02ca1cec67901650e6e20780b28733104c059438b8cea02ca1bec45301650dc633f80b286d3117c059436588aa02ca1acc46301650d4622e80b28613163c0594301885e02ca17dc42d016506f62cb80b282cf17a464f4117838a4eb205bc6130fed02beb25858902120ca4399402986ca00a41848a9880530c240bf81bd005201b40388a4b16161a2ca4e80ae805306f401480af822e3302014c167005202bc0de80b72bea1b648cb87ef004102de1d582fb016e2f3a17dc9f10165045e08b8bce837b0c2466b416782ce295c014930b0a922a648c18cd682cf06f403980b302ce02bc014830106122a649c882fa861302bc01485cd27e6065c3a5810510fa2a6c4689180860300a407c80af143e2c342ab8b0a85ff0e1c02a41bd815e00a4b5a956682cf0a74057c7d111ea00a44a9819705fe21e2014c02911ea1f4405789530f0a059c4a481050aa642f417f87ee826752842a98554815f00a43e889530f0a05fc47a8105109a26ac05784ad13fe04cca1a92e3294235843fd87ef0ea6154c2ac8a57107a1554473806d016621443458993293a56144be40af80521f444a9878511ea02bc52b875902cf06f448140af8276071401487d112a61e140bf88f5020a21344d5882f12062b1c1df8929022e4be442e85530ab21d5c3aa897d1006238c3d686d90dc602bc4c981670a261a2c22d4167935226b40598959088902be2f2850f2cee27a2014c301015e333466589ed13de00a2057c0af23ba31146238987131200a2057c17f0b1a14ac08285d502765774057830900620cbc4c089f501661f3c88c83510fde276c287847702ce15e4ab54309815e04141978309016644643f791c3019a212c1d3924d179d0c261848385051e2f3a184c17f015e5774184832f0a2610ac2c183e50db2211cb8b84e0861302bc1ac832f06120d421acc9d1139e00a465743519982277c4f08028861340642ac92d2815f05fcaee810519ae0e1419780af19620c243f9835101e25b1c3a1883286a304148ac8121241615440368b0d2b0a516a184c105164202ca057ca0d027604142ea898113ea15cc05985d100e61f3c88c805519861fbc05880af019a09a406a964c86032a341808a99153605fc5a98a570ec20cbc1c28785120a47941f2916301e22124425855d2d8e23348e1874321f244642e780b310a22a12180d46d15350bfe563890285f704142f187470756172c65842f38b7616f44c282f6821f043c9ea42e98ad6551a169c68b01650b4628e80b2858f51ec8d942b589da53aa08bc6e7022d010e35580428553145c059427f84fe035c06e8e6a850300dc1d6427f9b92034c6ec4115822a05ac2ba421b8436000a137d06d0e161c54835426b8b66058208fc11f04d63ccc16a831c84d7047c7b2425d85fe560a12ac0ed0a0a4e820f1ca33000608a40f14251912208f41128eb4849716d41aa84b4847708ec02a4249894a0e2a122c56f2799090606883da847708fc12542399dd6372c777846b14a5089e28980b2844733fc23e839b05a20da2110c2bf146e52e210fc58b224214e210ec5f91bb508268e18b3716720482102c2f3035907ce3a4896d12ba257c4c18b4b1215078607483510f02480499c41df83d63c320eec951241e26ba0edc13b08e2280498b41d58d660ad20e9c22303c23ed40ea8dfe839704ec10c4023804605a20d6c1ad07720ba20d7c03323c506b641682a905d1061648980b282eb171493741518f9a033e2f480ce81bf164446189b281b3036406f821c814709440518404823b142412880a30a121012051c0d901a209ba037c5b70b6216fc5a7405580aa01bc05187e30a5642e425880472c0e09fc08e81510e4e24220a8c72b00a9047631f885b0ae210bc4c78cc481c711b405940a38146002402a8635023a015403780e300aa01bc18b830902a1038e071837106de05460a48b60823b1c9c02a40a380aa1cac0378cf300ab028c03796a52d4e0152051c0a300dd033e3c7813b1d0501be03782350e5617e43d88b1b04be19043f38c5b0f9a0ebc4cd89eb194901be03780cf029a1ec411a82650bf205443e685e90239054613280cf0f6208d42889647030904760498b58819f01bc0a687b1046a047413280cf10e6024c2fc85210a4a1f34abd875d02a232940ba9206819f04741ab8265000601bc3d882350e5a06140e596470a2a033a0c2c281000601bc11a872d035e074c0e5411d823a581a0a6c0dd0a3504763958234819f02cc8a9843f01ba1192037c23504d2090411c822700060e640ed872b1049015614d82870532240c0048055062e0c24395800304ba08a402281db04d62a4a02ac2970012035c000872b000608ec114806f00aa328413088010cc25bfc0ab87e880ab144428c964700aa02ca037c44f04420b4c10f843f2b2e00d628c80b2805b1ed43e6400785462882000c1af006a1cac0038261029e052400088410936) (q (ReplayFast.packedGroup 6 0x3dc0afc46b125903de08d80330bb603dc34383390ec2057c0de803506524804203888102d215e42b5857105f60c0403b9485131e0cb41179507144e213c38284bf187d057e08d80330bb61f1c186923b111a23340af81630cfa071c86c81c992ea0fb448d41c78f8e0c342e486ab144659e20b1c11b0f8e1154186415f8532192a097cc3507da2e3208dc29b001503de07b8299125d004e009829908d100be3e382ca8027004c165802f02361154009411b80260a3c5c6402f8f8e0c32009c0130d0e002c149891a8027192c00984fd00e6162c4988935038a04bc18685ef11162234447917b0cde233443091c3005e1d0c2a6815f12ca1abc35686b50bb21644104800b0f8219f44e39627058245b42ae811b245214a43ef402f81ee24bc017819712c9057e2e784850f361e743c18163138d04be2e780f7125e0ce43b087c70f861654005867d138e1e0435787430f36232c0bd88bd158e246a009c0f7125e0ce43b08925090a06f43c087430c96173c009807500ee057c18685d50f8e1f0c00589c70a061abc3cd88cb11a604bc43782270426101c1fe90b7089e123a0afc0f7125e0ce43b081bd0f02192c009807700da1d0c24285890a0217bc446888f119a470c0e387c10cfa271cb138d2b22da237c4b281010aba22f42ec95fb0bd6186c1cb902b02be47520e3c0f7125e0ce43b081bd0bde223c8e1888d119a14042f687810c96004c03685cf0e86121400587cd0d5e1e6c3ce878302c7162407b892f1a5645b44b281050e1a22f2009c16300260c320b1c5cf01ee24bc3b08339037a1e043a184850f8e1f0c00589c70a061abc3cd88cb025e089c057401381ee24bc3b08339037a1e043a18925090a17b42808d2b12ca17643a7874d02c603f407d90b702be038c0b494730ae2084c17d91d5002626cc4c78673119214844ea833b13d640e20b1c0f7125e1d8419c81bd0f021d3c2ec852b0bde223446688690a021d0c492945907fa0f448fa800b0f8219f4100891b036a20e41f68575117a25d42f583bf0426071a07bc163039205ec18685890c9603dc33e94a712350b5e01a872f146205a207bc7c101ed072607b87c102c622f433e81c9265e0c320e4c7c701ed058e07b87c7089103de00582a301ee002c45e845b0c9617242859263111e470c44688cd10d216241768a1d11ca4c042ec859108a201cc07883fd076e5b1ca09892c81ef002c07b830d089216248c9891a81ef002c0b182ed0f8603dc151867d223a131c43389750392084c325840d155217742ce85a1016a437449680d3261d0726151816305da1f0c07b867d223a1fbc1e981090a1207248dd82d71de906be34781af0d9511ae1478b8288d30a1c48d44678fae515cae3939488cb0a4c151891a88ab1154157446388ee10f222fc7c7001501fe13a857d00fe0eb222ec00b074e0ca222cc841026a05fa22ac45508b2116e0bd830c88b30b2c2f684490f821164a118bdc88b31f049d38459051e46c45c34459853a1644295845502261d843e085eb07be0e5c018920305320a3c461845929fe1b1c2c488fd1366246222cc5ed13ba2e3c3a188e088ab0a8c22a800a88af00944d3951888ab1f040d644538846485c109444d8b4e16e40b0444988920e14226444f813a15d2226c30d059600a43e08c4888930b2c3e0830d15060a3c5c74447816210721d2c7c100150ca61df83258426101a187c665088e0e9a186c927051e2e2217fc21309c10b2e151800a841b14ac06f4165837a02be10980b280530e943ac83250b122a0c44382cb2689002e22487cd0052002c1e68a5707960e5c1068449148e16241949567112658f2005c0af005205943d1820d0892291c17f814f0ed21624186800b2ace09943558a40861b58f410642ff85fe08342248a470b12559c1bd87d9123208343c3828f0f3e2f0a17fc20d015e58f20b2c0af041a58ec1068a570892059452340af805217f4307820d015e1e8c30b82b3112a0a741478abb0bfa1e3c94486a30c1e0ac415986170ed20ce481f838d22e626e4186826701af00f437a86bc815f1124523802914ae083409a881b0bd632cc36c830f143202bc078806d05fe21041478bb301ae3a7c5de86f919762402187d56704190b3e187873d05750836167884d12a6112452385890bb2083425695a3170a223c3a191c30b225b1c8d480f107fa482c98092771292295c169802e859f14cc10682ce889305ec014420d88920834014817b148e162408981410bd61e3c3b4959112a6568c446866f032e213429585910e1a1764818962e889328f4014420d841a1f440148a5702f6291c22685db12a6113c22481090b12208cad189bf111e0edc8e18451a9da152a224c02902f6291c4a9884d0b021122227c57f089111364c98029041a05ec52385ef111645ec52b87d112a6561c4814449a94e240a106c78f005217f41e5860f028217ac3ae8ca50d461124295820d0dc2013ca3b8668889327cc52b443d8426137221cc5cf23f110de36588fe886b13b44624039831a00e20adc01902b510be2f384ca84c704ac1314097812e2a82216cf1f02d107be38a81ee83b317a40ec442b8bca29421dac3b502b10ece3c883b280af050402b431d97620c721c8c391102905d62c0817480df16ac03741b3893606ca0e8c1d100a90c360c6830c8347176c0d141438a62) (ReplayFast.packedGroup 6 0x3245878c0b08aa03c414287c104ae004c03982d705be0d5c395812e85bf1d848a0934d0062012413c800505e21344b6f877f08ad0b5e1a6936f11ca257a163d20301920a561d383bf02c90a164a8894d217e16042e2926d10f6223c7db8743238601cc0389301074e06f449d8ced135d095e19f837f06ee0cf44a8882b24da21ec63b874300e601c41d381bd19da09aa110c07305ad071e35381c6841b008c8a0934d1f71056e3e681bd21c1053616387cc80f701ec3e6401b8036053c11a82df062e01540119141269a054c0bd9203026a17ac06484cf09a617041f4827b029a1e3c3c887cd01062c3c1ab8003255e2d9437d82850e921d2c5da414d862e015400994b10fea09e41a3401b8046053c90185eb003502463bd876f0caa024200dc14d046a45049a680c902b6006c3b787610ee235ec3e280010402095a0adc0730379051628483da82535a3c1e2409590f6241a043c19b06ad008e901803101fa04d42f580870f8201f43ae800b002a02548158a01025226044cd82fb2d1e008a094c0870bd604d4901807d012a28043c680930f82053c09440df8d960d5a043c031026a14ac0a9814f02f6480c2f585910f9a056ca388145130228c4019808708ce097c04994b10ae6037a0add20302f6053c07d8031026a03f43e685910a5617ac3a7874d0eee1db4461820d1266025412f8a0114ce1364132879513aa3f7c3144145a406053c0a980fb006204d407e8a250a5617ac85b815b028a097c04994b11256037c0dfc77101d9051685b920302f6053c07d803101fa1f342c88a250a5617ac3eb96a7033635bc943841d1af606fc049814504ca004c04189f9044207c411a81fd86ee0dfc41541bf806214ac4d980df00ea1dc4100415b930a02549c382648047480c2f58023002a01f6018852b0eba037a011c03113661424383814f02f617ac0a380fd01f614ac9018933012a030450084130f6640ac2c883a30c0201f432a841d0046002203ec22b02b628c403387cd00fa15043af83b701fa14ac01880df1186068cb47878f0f6e004c039834080cf019c300822b02b628c42a0860b03fa290c36880fd02f61f0c0a3842b030e0494127854503e21ff442941258456056c51887c300ce051c21581870bca182c30086d10a8200c414a875f0a5626cc10681bf024907f6115815b14621d7c30586010da2019c07e860d0062195c3d2877d0a8a07f43e190ff028e10ac0c38391134e0a56107825e83fb08ac07e860d02b628c4018860b0f4a15143be849d00ce01f43e681fd0f1e20220fec1471401056e8ae80678ee6151c44080310c16175c25b85af045618344d98d010a561d7c2a1806704ea08340fe815b04af001c00541fd852207f2115c60d0c0208ac3a885d704ae4b0425c854702c1095e306860104561d442c882570cee0f5c0588b19052a19740b1429580160a541c7c3b7080d090e03080c4845708ac12184b907ae002c30085db016212d458c821b08ee11ac27c88308457090c25c838f04ae0f5c0058601073a176c05884b5163214242da85af012e08aa14ac3570162142441842438486183412b80310c161e92121c2432d4e095c0cc824b0bb602c425d920d0b5e0a52250ca1502fd0a5630586010ebe0afc52181f104ca0a44a9288c304cd0a2e1458024848f0bd42c6840e8487176c1eb800b0c0200c4256875f048e17943e18595048602c496084bb241a058425085b50e0212a2121c5e50486127c0a7826110020a543774247895a0f5c00584bf04360e241c189510a1620c2121c5db2582058412387130942208412144bf8ebe176c1eb8601006202c496084bb241a058425085b50b5e05fc02589bb057e58bc25444ad8cbe058a12bc4ad04ad12ce1db92348953012c3008663024a12a2256c0b112460dd2254c2fb1366103a250c4b9002a007423d8c85119d0f5e3068601006219c40b186ed0cb6197425084b906ae095c0199675009a092c254840f0bae12ec41485af08f615f450a89a707ae4fbc39844a18ce2058c2508601163202c2254c1bd0166101c0f883b719551286b27826084af095c25c44959e4a3c843848f228903032c13f447d87e205fa075c03101d6269c40b44518e4a134c20942bd8c220af47c482e11fa10ec61d8801285ff002c134c4f909ca142417f81b985460a4c4bc40db81b606e40708e6e83731c4400540d584d203540dc41a9a2f214840de82131429008e0b480230a1211440d4446f80765a3c00a95f088db0bec059446b87120e0c4aa4469867e1fd2232c71f0c82128c9f042b79ae2005c0328061056e0974a9d445b8ad215e4203445589fa141c4c84451872e0d0c227c8070025112613084b104bd10361a1801287a70c0413a80b2865b093c0fa8162861b0a4c487410b80260ce41bf810a85930ea400542c19566140455c426b86ee0dfc49d422f977e2bca104c71709fa141c0058209053202c43e38aee84131f1c4e141ef8d2607ba0e4d5910025071ea0484da82c727640afc72f001505562d2826a82371d8446190ea805f0e9c0054013823600bc0aa8013061a046c22a8ace82ab0a7408d412f9c460b246fe411b802624dc146891a81ef16a40aa401380261194005401381ee004c0af87c10f8e0c34587811b08aa072433e411b81ee004c0af87c10f8e0c34587812f189103de009811b0f82))))) (q (q (q (ReplayFast.packedGroup 6 0x2c470991db04e2130415295ab2191039e7188e330e2a002c0c780e70e4a06ba073ce330e2a002c3928e35037e039c70982711219039e38a800b0e4a38d40ac823f049a37140698dd5121a09ec13b8e2b01ce381a0dfce3302b20a3c1ef8e2b037e371413280d31baa024c0b980e7018a381c0288ab0837f0a3c38a800b0e4a38d43108159047e09340588e13037e229445c94152c7243220dfc89b22b643341bd943c831f05646fc8203031e04fc1ab41af9c6238cc38a92c70015063e00381878e56002a0bac159067e0d0c1a28e2b127a387a09ec3cf0025045e08b813d1bf2056409fc14f05c237a209ec13f0e46002c1518293022e04f47198175061a1abc48f4175827e045c0ac84ab1c6608fc058413f822e38bc390800b0e2e38cc4cb813d1bf204fc24284b1054214243198e2c827f38bc390800b0e2e251c71941179b8a04fc719826502ea045c71741758ca61c8c87d815381a6375209fc153027e37520a9c0d31b8904fe38d90cf1b8a0384717413d932e096a08bc71702231c8400540e7855a1804073806302e6031400680930dfd03d62f2817e81cf011426c40db8e7646f2040c7b5030e404203dc07b0af2036c0bd81010026050c040860f0e62550c3e640818286054c080801301be06340a7817b01b601ec08980e70af215bc2f593372d8624ac88589bb0096012401e808101ea0d5a040c5790ad2002c04084cd07b614240d383910efa08e4068842c820301ec0b7833f01df036c03d85790ade054c07780df029e05ec2bd8569031a17ac1ab8049142a452c09f910b0e4a00b2077c0df01b601ec2bc869d295e03bc07ac71d0e561382077c07b01b6037c09a815302f61a74a5786a7085e1f3206fc0db00f600c40a793db1376012412f40db829e033c05b807b0af615e42b78569026a17ac3f3825f0092285406d816f04be0994320927b2311036e067825f04ca01243f380b700f6044c2bd85790ade15a409a85eb02de258c2dd82f300261cac38e87cb168607f2067c07b022244cc03d856f026a02dc4c285eb02a61704352814f02f604442bd85790ad2037c06790b70e6e03bc07a829106ae1c9c06d8777040503d68ed872d01c503be01e80792d1e0ea4203872b0e4a0d5c32281e70cc60cea067c0df00f6039c089856f026a02dc4c285eb02a61704b61818d029e05ec088857b0af204042b480f101de00f450a80792d1e0ea406787cb08b603d41ab80ed0e3a331431f832303d6198c107899b0026088c1bb82c5050103d60f88780819f01ec088803d2d1e15a41dc80ce81df037c03d80e7022615bc09a80b7130a17ac0a985c12d8606340bd814f0af615e4080856901e21ec407784e523b61cac39680e306ae012cb538a15041e004c1bb837f139600dc4a840ef829e356414888b281bf01ec2b78135016e26142f581530b82053c0bd8111074214846ac80df0dae054c2b4803d00f203bc1ab9417246903be2bd856903e207d43c040df8d4a1f3407780f50f6a1c0c196829081b701ec08980e72d8642dc22d8f3b0eee0b7403983b4819f4e5491a40b780f6044c073856f026a17ac05b818f02f6053c0b780cf1376012427a8c290c52176c1b580df28d21f32067c1a32d8604f205bc07b0222044c2bd85790ade04042b485eb01e2050c0a7817b0ff202dc1fe804b142a068c09e80cf006606bc10784e5006a004cb4787b104fe07dc1bf858b0abe49144a840cf80f615a42bd8143029e05ec05b856f0af21fe40258a150bd6068c09e86a507fa0444078800b022e128c06787cd1ab2083c3da801301b60d04b47836905260a8c1c7890b02ea241a08bc07b029e05ec05b804b037e104c25940cf8c7e1b4205bc1430ff205ec0a785db00f6044c2bd85790ade15a42f580b7034604f496a88810d4a1cac041800b0826209406787b50f16004c2ed84850e0627dc1c5866301c6045c0dd81eb0419025614982a3012a0d4a106c1510ece0a4c151863311f60c9c1c9415185260a8c1bf891e816f04d43fc817b029e176c03d856f0bd626ec024825f06ae52c409580b70d9605420fbc3dd006e30ba0dfc5db00f615ec2bc856f0ad204d42f584b90d1e012c0d182f1142a52c40c48a28828705bc03dd203003600f4a80807b03e2050c02c968f029e17ac12f82670a6206f43b8857d075a0ebc0df414d85b61c3c1f7407b828601ec0a64143a406006c02c803d2d1e0b4ca80407ba406006c02c803d2d1e54040118153029e05ec09a85eb0316079c12f83570126099c0a1950f01d20bc43c8807b037a3c044ea414da406006c02c803d2d1e008c2f581f704ae08340608213077e0b1c58792af02990b1e0a9814f0da6215212bc02303ee006c901803d00b25a3c0bd96b3003a14c40de8257050b084ca9242578312149c50a41f7a406006c01e81fb2a0106fe901801b00b200f4b479525042605360de840681bb1db40df401b84ae006c0119141269a054c0a7817b240604d40fb80c906ae097ca87814d0b6e0bc44b0877905c6336c06e8cf6829b543c03d82f123a603a489d814c83ef095c011934d02a605ec90181350bd609e435081f700f60bc4a5841f7804609e400d8257059607dc009837f00160a4c48f42578036008c8a0934d02f6095c1c282c7065e01cc14787fe84af03c40bd8023003645049a6814f240604d41428389058e) (q (ReplayFast.packedGroup 6 0x4abc323804d083a0c2442d87d706aa0624132801b004605ec01685f9052100b62f28005255e191c026841d06120d540c488c301960c0411381c70422275a011c0150602008c0bf8015137604d40ad816080470ea405982d1077e261440980f502fe008c1b0807a8047051c07a94b0803709940078005255e191c026841d0612216c1aa8189131e15d44d980f50132083c04980e72216004c1d5802305a205fc08081710035008e01185f90059008e27185f90a41003e00292af0c8e013420e885b0fae0d540c481f527d201d41d6826502c615d44d980f50132083c049910b09ba0202002c7d7009a191c002800f108204d4011807500be016c0bf840f114243fa011c0b100460184251829080c3003c4208135016205fc2de85f912fd008e0078841026a02c40aa80050c8e01341aa818900c205fc12388c30046103c89e8d010d8a28ba011c2a925821b144eb400f828e00148a083b70a82003c00a8647009a216c1aa818901ea019c0bd89bb004605cc07784970826170421994d5016e15f2077c005228215042a380b10c8e1f5c1aa818901de11e44eb8275052103be058897f0d8a0a440fa831b1485019e007800b000a45041db850901ea051c2a085470162191c026885b0fae0d540bf80db00ce283c0c481f506361f740778479148503be058897f035e170206dc5f902fd02de39d8116801f001405b9141001e0eda05bc7c708b1003e323804d081e1b2c05882650f8e001400b834b001e1e840b7817e801f1b2c05887d7161e00142a082650f8e0054323804d10b60d540c48147001e017c02d80f502fe15f405b801b08f2275a00dc57d0b820d843de80da801f051c3e38647009a216c1aa81890522125c07a817f0f6226ec00d836102ce004c4ee81fc800b02c4323804d10b60d540c4898f0aea001420789b308f605d43e386cb161e09944bf820f01265a3c00987b102fe0ddc1bf80ef0e5a1c944aa891f0442059c05d800f1bb905d6026800502ea5a3c0058509141d05be0b7819a82eb0134058864710b606242ba8005081e128cb478175031226cc0588265041e024c2fc817f02e203ba0bac4a30bf2062402680b10c8e216c2ba8265131e0d540bf815b8036059c3e6400581620134323885b031215d44c78355076e48d40cc80050552125c1d5815a800b0134058864710b606242ba83b7246a066400286c502ea05740ce41af8e7627da0cec04d0c8e216c0c48575076e48d4148819b018e06740b2419b82e6006a0bac64706aa06241a883ad02e903d62f580f482eb275c4e2857c800b0134058864710b606242ba83b7246a06643eb835512fe05d490685af08f200141d689d706a215f2002c0ff05a6002c972952505fe0014120849483330edc13c80b10c8e013442d87d703121b2c5878035075209940b1897f02ea1a3c35185af13ae1d043e082bf0eee50146568200831f23bc10d82d921e905d611584bb08f20cea0b4c1b5036e22b44f3856d06161cd20acc3bf0015054e1e58012827f183c00941178d3e196c30e40e784ca024c148409193ae15f2044c3c90025021604281171c6a022471780911c661c2c070c72d001502460448e2f0bf202140448e2f0e52002c04884ab22f20b4c0034091810a02247178ce519c637140698dd5012205bc0bf4089810a045c71a871100161c9c1b98085011203840e2944d2d75038604281171c6a1c4400580e11b8a0dcc073813f289a5bbc1d48e2b0a0e09ec3e38906827f039c04481591c6608fc04281171c6a1c4400580e11b8a07e405887c71435039e04481591c6608fc04281171c6a1c4400580e11b8a0dcc14783df1c565bbc0fc80b10f8e0b02044c085022e38d4719869102b208fc388800b01c237141b98045049a384c13880891c0e194407395b1108a1bac27983a681cf021431d880481130934709863b008a02240ac865900c65bbc0ea840d1c5502160428e2f01c20dcc6e280e7038a0a5c0e988f704b64fdc0b140e7810a04fc71780e11b8a0dcc7188ce502b2338c0738e3302c608fc0a9816904c202c40ab814f281210a449586a882d3056411f8047011209343238e1303de381c32f80632dde07540ba801282a708fc02382090406066c223413f9c5e38c4716843b02d1039e0428e2f01c237140ac80e7027e37e2073c0851c5e03849a08dc4810b38c40c780e70e56002c412829b0e1e384c12d8e351b8a119406980850bf238b46ea862509a6114429084852c19039e0c78e3101ce17e40e28e330e2a002c3108159047e1c9471a864d02a606641e088b1114e199a0ccc64d1c66188438a8159047e1e6471b8667114a226c6ad87d72a960d3a0a9ce330e2a002c3928e350d22193414681c50c42056411f815323b6130437588b911361ae471981590f3238dcae3823f1136356c8ad87d728b20d3cb65824d1c3e0c64709415380160564719823f016210dc0a98dc481cf38c47198715001618840ac823f01ce0e143928e3506920f02073ce311c66056411f818f01ce08040cd81990bf238cc38a800b0e4a38d40ac823f19ca338c0d7803513922cd488883bf06fe22240098827054a09ec1388e2b1c260cd4126885b069d06be719871500161c9471a81af1b8a09940a981591c6608fc0318093019203145878173083a38ac1a7827b121d06be38a800b0e4a38d40ac823f049a) (ReplayFast.packedGroup 6 0x29c00a85f90202215c0a78149117e126c05685db0bd60c54508822d0f9a0d7c01a8f3b03e22bf40344101801a029c0bc8014812f0e1c483881126e223ea00ac263030100362ed800d0276058401e80f5012e060444e826315ea005403d968f055205fa04bc00d0276176c04b87c703d2055204bc5db001a03d40bf83150f9a00cc04185db1662073404b826481b700d43e6400d8366004c2ed80db002a003430c968f05520ee40bf84bd020205cc61c40db8bb6085c405826501b61cac0f440db826a036a0aac5db169209920a6c5ad13ca2e2a0a1c6cb019104e6108801282370fe4972865304b2396408d84b8826332fc5438162825f06ac4128250823b169c2da84b68193032425c411b801e28a2075c72701d6458208ac20f002503ae01980c9801e0d5a05cc53101fe1132049c52f07160cea033c0eb0162002c0168509012602d40398067025e0472033c0eb00825a3c00b802d0162045c00780670c7e105451480ff0eb5019e00c804100ce103a049c00b01d61424058817b005a003c05c80930032062c00f8011031a0314b478f0f1cda3c147928f090416376a05cc63f0c7228bc24a4093801603ac284817b0bca00b408b80650bee0452032c5db09be497c23b856b00ca10c4062861d012604e40d1896b0e7e1e2c0648013035a02e208bc5db01621b142b1411582f6032c016800b01d6142408a80412e2104560bd80cb0016142468c85e513ae5c44085c2752d1d03ae058817b001600b436780cb05fe35640218f25043a1c3c1b48f2080870a4c0dc82a30085039e68c80d31a1103262e089b70f6e0f5205cd03b06da0d14809409b8ee6520403096c680fb16340bf406793ae1f72031c63f0a561f8c0334043817222aa016c5f9003b00c407380630bb2010c1db83d10a56026c1dd83ab06ca003c00e800b0a42179c1308357014a00b403e82dd04de06549b688a902fe05241b08a1080fb00c40b596be805b00c410a807d04ba0c143b0816b06410076073806300860eac00e82150ec203d4815811302fd0076021806307a2026c1d58365001e03ac01680310a5605fc07a810b102e00743b68a14805b0d5c007806301d6010c1b2802d014a010c1df803100c60f441cd852b07560d9439c814902fe03d450a94f706221dac3038735056e0322075c0ed0a8e1aa2073c06301d6039c052804306ca0eac1e880310a561dc425040f39376090a075c04307760ee4007820281cf003c04d835680c705fc04d80430776003c07386050c86018c07583eb0ddd03ae15e953100f60f1c85a40638136003c0318356812305cc0a14063801e010c048809b01d6039c3218399022a180c1df8035014a120c064805100c6098431781730e0e17ac03d86ef02ae24ac33688a307c603cc17692271a4634e41738d64822b1824301813506ae0294508814f0dde03be130835d0c5d03ae00780eb0fd61482075c043078a0eac1b2800f01ce18143048643073203ac2f58761022615f4b6f85a7149e1f32075c5eb01d603cc085877101de15f2085c255051103ce298966b01fe207a077c135246a26ec052816081d717ac2d387cd0eba28542be801d246a0aec37740e78136003c1248356816f0d344a68409135d026e021800f0c7e128c04d83bf02fe02dc3f18a4c816f04d41df85e7094618fc29585d92311026e251872b0a41026618294f701d9024602183bb0772003c44f800f00860d941dc83ab077607140e98cdd19de01f618381ba80cf14ac9a4844c8087019c03e80430bb2024404c805b0c86053cb634099801e0d5c552863f063d010e007804308221b241ab409180ce003c048805b0c061b24317409180ce003c3958356810317640308aa480fb003c3f540678bf2003c3f5917880c301ec0bf405b808e111a021c0470162102a016c14f2279008e23a90e50086122a00dc14d0e321c441f0400f80361f1c3eb8647009a001420e801b001e0294957830910b60d540c48023075605fc0a78a150eda52a2011c0a504b60ea40b1818901ea05fc0a78149137652a434f83031895006e00780a504b600149578647009a1074184885b06aa062400d80230f9a17a43ae802d00fa230ca54898f02fe28540d4830302c500b601187cd0036003c052825b009a062401681630f7611f2016c0230f9a1d7400780a5000a01341aa8189035205fa011c647009a00141aa885b255e003c005801b0bf21f0c2f280a5049a096c04e818902c6086c36c814f029252a434f87430eee0c0c62590f5022a03ac01187832a0e03cc1cb82a31416272c50485030d5e10e446d87ac8047072c0a88012803701340028022801f013400287d7250e00b4007800527da0624026864710b64abc00d841d0fae0d5402d93e124920184033830100ea138c30a4067931e026a030c061131e0d9c8c4406186120c0403a80b302fe030c290405b801e00149578647009a1074184885b06aa062407a805b0aea094c39583d280b7051c00290b7001e1b0c01693ed0312013432392af083a0c243eb81c506aa016c395846d052227540b787c114860ecc0f2810b0001016e20e83ad02fe01ec0b88090805b003c0028189009a191c42d92af083a1f5c1aa802d0f8e05ec2f2830927c246242df813b131e081418080750166046c1138131090100b60268023a50e1f5a00dc01701f615d2007c00f000a))) (q (ReplayFast.packedGroup 6 0x237441f80ad15161a0c03540398032019c02480150c6a0014037821104d2076423c800d045a04ba00cc067009200540028051041e00e400c40498bca17a40344039801a15842b5881d11ba0dbc6f98144803300540338635000a083c10885db001a072c09b813501961b3c92f850908662a540974005802a18d42ed8067001a02c408b87e713ae00e412f80050286220408e91e3096e23a48e985af0ef60064148809107cd00e60248067007202c400681510469012600685db0162029c25b8015049e019c1b485090091029e0cc8038803300f44eb810b00320df44d99708802b003400a829b00cf00e400685db017e03ac0588033096a11e40bc883b048100e601c806700fb117c0bf4067807202fc094806700fa062401c800d04a618ec0ba824b040d01f601c811100f9025645f80ed116e03bc512914a80fb019c01c80bf117e0d5c006925f08661dcc11c88b70151019e01880950072019c03e80bf039a0dd403e81cd02762a2204ac03900ce01f4006821c80fb04a42f5800d0066003c0058449093e12bc09c81010359019e301863b0c6e18d4076828904c203bc067403980720a6c329800d0bb602c408b80930236036c23b8217036900e614d80390a1200343678269019602440d94039853600e2028c635044d00e605880388093003402880490461014600680511f660b8c3b9906680a30034024c773101900e602880490bb606bc31a800d04be00e48f1816b02ce096403d806702fd00e6028804904be04543f385db035e024c3628635001a01f44e980e7040e329c04a817b007201a204ac049012600342ed81af0fce01f407382070f96003402182d51e0901f62ed800d0122032c23b91d309aa14b2024c5db035e024c0068189049e001402484b7023a478c44085af014e025448b80e905220094167816f118601f413c4051801a032200ac0b10191003600680b10029004e028801282871c1c0a6400b8286002a08dc707023504be383812e81d703ac00540678e0e019a040c0810025098e383936c82d305a4009425d861e002a12dc70722f1095e14a800a84ab1c1c2904253a48e002a124c3290015091e51d801280df1c1c03742438e0e29320edc1db00250006000800a84830cfc2ef40338066002a11fc7650025073e38381ce80af015c0094239872a002a115c33f057108a62cd8012844f1c1c1554205867e0812112c33f0f29088e43b80128443106c009410f821e004a10ec8ed0015086e3838bf284331c1cb0342179036004a108c7071169083e3838416841b0e34009420b93ce004a0eac1d5002508263f0801283fb1f6c00941f9867e579a0fbc70713c507bea97801283db27ec00941e98016567400941e58e0e505a0f1d30d0025077e853801283b31c1c59441d38e0e46220e6d1610015072e3838b22838f275400541bf937a002a0ddc7072ce506e68fd8012836f1b5400941b5acd2004a0d9caa7002506be5528012835b26dc00941a99c2e002a0d2d2fd0015068eaa1800a833b1c1ca88419b8e0e49220ccc33f0d4d065638394ee83274f7c00541918c3e004a0c5d0d9001506068eb801282fb46cc0094179867e296a0bac471002505ae3c8801282cf0d8c009415b8f1e004a0aac6c300150526392800a82831c74005413b8d0e002a094c14100250406338800a81b71c1c37e40d38d92002a05fc7270015029e17b8012812b086400940938276004a046c2b30025020e158801280d31c1c3e6404d867e0f6201ac3c70025006600c89d704e9009e0fa835680230064008968e802b17e4006845900d2009c0188015006a05fc07a814700f605c40268359075e1f343dc86a10af9013601a804d0f6e1f32026c0350f9a1eec3dc83cd07964694026856b1d060992026c1bd001a00b4071857d009a18ec1c58fac80d30604013c027001a116400a85db005a05fc0a3807b00d217ec35383cb002a036a034c0350016003436686c5049e020c3dd8167012635343878d54804f05fc0c88181001a116403d89eb026a03c401880150bb601a404187bb004d01a6006845900f604d42f58015006a176c01685fb25aa16d4a5883cb0f99009e0c880350016003401683570d9a1b140418167261a0f340de856b0a56024c01380e303be290c3a18094809b0e2c3b98e8c808b065c48540158bb600340168015082611dc25e817f026a210403d817301061edc3dd966e802b003401686cb017e17ec2d784790fce0d5c02485db25aa05fc4dd82650d4e01ec00a835d078e05cc39685b5008a450402694db0eea1ddc9c7404d8f62013416680731bbe034c6e8404d80e6370c0698dd2808b26cc680915c802b1b2c1ab80490fce3cecb47808700be312c8a0400d802a01a400a800d00aa01340248045011a0994395817d22ba20d4177408d802a011418940158302005425584a70d3a22740ec85f9010500560c08357011a0052034c06903260c4a034d4e9001a01540e88265094a0a6c112823f0016406c01a843f0e5a078a028c5e90f1e08b2006c00d014e00540348051015a569402c812880d3079c02e81a480a30a1c00684ab014e005454585f90202078c24d80ad094a01a400981490f9a1c1c01a8f3b2d1e2bf40e280510c465a740aa838106f2247a0aac003045207b20a4c5f910ae052445f85e9045a1edc508817e80d317e40bf800d0956) (q (ReplayFast.packedGroup 6 0x6a406180c1026a050412b8047001632ec35e8771255e0252006c5890002013c006895512f2529c4b881bd005e480419c828d12ed0036027800100ca132436f86d90b12000403285f3111a21a448f83f708ea140444791c3119a06f40178163001a1aac0aa80d30f36107c2488a4307fa03441919471024214d4485404f8a02162400080650be6222c438881112f602ec9b486d9009e00bc0af404f800225ec2c480650be6204405d80bf037a003201cc1ff247e2552014c0050002268c4cf84c9121d008600080650ea615743c0832328c5006e002800108be241c4c886c1148a25ba000c0770052008422f803102fe006c24c8001042a0be40124001800a117c03b8029004200042ec8377070606bc00d849928b20074027817f01560e14123811f057608bc00b80790071015e02b817e8003117c0bf80f5026a026c0b88077004217640b080290a561644a2c96c7147e1db43b99381002a00e446a800081370014010802900ee176422f817f026a058414c80a5006202ac1f895d113760a7407a852b0b225164b6380250eda026c46181c1000101de0a7845f02fe00a403b807b02e6025c3d8407780520e146bb4029800a117c197817f00520a3c03b80f1029e02443e58d59070a2f2c48e8bb480ef00a422f817f00620a64010805b826a17640b080a5015614ac2c8813b28b25b1c027876d0e9e285402d82fb0606071c0b1402988be05fc14c802d004200a4184945700f60e5c048814f01e20cbc147807717960e141f287ab26c901de22f817f053200b401080290612515c03d8397012203c4272832f006e4614157810906ee06045bd4029853200b401085d9005203c482f402b970a0602014c073053200b419781212386212c447923b051e117c0bf832f004217645e5838507ca0e5c03d905e804300140158077005600841478bc480430a740158021051e2af2010c021014e04ec19c8a35037a45d49004021800a0e94053802900562fd46008c0d146a00845fc859916f50086002858928d617cc44791c304ae01b401040a788be00ac05340298056117c01480a7851e2f2a014c00500561624a3585f3111e470c1d2933d00522d52015c02b014e592c445917b28f20a3c1d2930b178d029e015930b015900ae0028c0b014e00ac1d280a9015b117ca2a40a98ec20e14197845f0b0a5ad49b0959927e603e43a58071161204141758339152e0a9c0dc402b800a592c446866f032e1d2428088cd051e0a7414c82af072e16241c2832f0062302c1d28bc723020e7c015874301261aac03e807b0302043c55b80050ec2117c19c813b0d0208c43c08a2523b606f2053c385014e117c5fe83a52b32301a053d64b111a0a3c337819716e9028e002845f2d1e476c085805905d1025e79d81bd0bd601ec01e80792d42005c02f914108ce40ac16780dc80ef0a3c5da406f8a5617642c8947122861db4085406b8afa40ac05c4067806a0092023c213037a095c005804100cd009600287610bd6044c81585910bb214ac09a807b02ee417cb6381610de6230c3218047083a0a140124065800a17242e3894a80a7080c0fd805d2d1d012e002846e809300144a240438712015201dc00505f900ce07c9268803f00144cc890f133e02f4277401b8b22119a006c88d10d2222c4388e9f24b61b64211815f080e1aac1fe841e801706f422e4009800a09440d593ed0385001601d8009001a001400540159e760d44119400580660014006801f002a09a400d8f250e1e3c8200dc01b003e05ec021401b8066007c00a817f00d2078c002800d02a2006a00ac009002a032a00fc00d0012045c2ed80330076179c26f86cf24be483400a850908661b34062801f00c900ce02480330012018422c404980921f0c9fc40498ba600ec004800d08ee12dc0078049009611a400685d3007611dc25b804100a65a3c231404b8ba6003401d8477096e4d2c024804100a6012c0bd968f018a0edc0ae406785160312025c0090d8a1b349fd800d033e073c0f687bb03a90126024806700d60024006803b0ba611dc25b800f26961b3400281b300960494207406b8ba600340338009007611dc25b800f08d2067a033c00900764d2c36287c301b50126002800d05ea02ba01dc009016100ce3dd806880130a6c22f800d053200240c4818d117e269437881410a0e13dc367899c8013012414d8033000a003401d8389001100ee14c829b08be00ec028c287120d00ee14d8033001a00ec028806d05320a1c44085db0092280c4bc807700ea13dc012853101ea0dac12886f1029e07c43e4831d053e242c08c927e8077003414d8033110201ac283803b097204ac128403b85320144143897900d6141c0068005053600cc440845f053201440338f3b02621bc40f3806d009222bc447886123d2161c21284430c4a027444b87ed00760a1c0728bf111560fc41cb806f0702060402b809680df37d4141406b853600fe14c828708be241a01dc03f007606aa033c059018e04d4b47803d118d014614c82870536117c48385db053600cc0068477096e0274028818b0092141c45788970fda019c0a081a480cf01b49084051801a176c14d80330d9e05040c54049850e0a6448f40058efa001201cc33300e2021200cc0a301b2035200ac13501222102002c067002a001410781d900a211e400c84190072) (ReplayFast.packedGroup 6 0x34004807308be000422a832301da069c00e9470803300140108017001a0064039845f000211542c480650be6223c8e1886100520c8c14480f1024600bc91e946680530014039845f000211540478a39021200a44ca402f800a01cc8e18589000249dc091812102120cac014c3ff12bd0086002800d0032002400780730b12000403285f3111e470c0104017800a003400c800900e6162400080650be6223c8e18017001e00862138995006651c44af4017800a005c00c800d00e6117c00084550b1201942f9888f2386109c4068c771f6e28e44af80f107fa533200fc995294e243a00bc00508be00348ed85e70012007479d801f0022052407081870d7a5a3c02f8059034654dc2398017004207ec32489d70efe028a010c0050b12000403285f3001a027402c801900123cec00f807308be115444791c3111a21a41268427132a26bc47d84910f5e1e640a54017800a052479d81870d7a5a3c02c845f23b6017ca9b81a3002e179c008808701ee275c07f859101450026002845f00021154010804b001205fc0c391db0d7a0994b4780c300be2c140d140218002162403285f3112e1fb4002845f000211540398055046e08f46fe80e523b602d407a8149030e0ba411d835b03a1006622f817f000a006400685890002117c019802f1e76007c010802923b6061c35e968f01861e8c0c08b8513ba2532014c005001a00640178f3b003e008401481c505da01cc22f800108aa162403285f3112e1fb444791c310c2121c7f5916d0306156c083810328ce110c0d8922707ea1004072880f013e1f4a010c00500523cec0e282ed00e6117c00084550b1201942f9888f2386218465c80210ab61574a33844300720a0c0d8864f07e609cc202817306d900e600280291e760714089807308be000422a858900ca17cc44b87ed23b605240c386bd00065a3c24480c300be03940c09203034606c41cb819907864dd43d78d4e805f001400c800d000200cc014807308be11542c480650be6225c3f68421003a052407081870072008420180030896122437d802f01c900e60028019001a01cc22f800108aa162403285f3112e1fb47298e5f1cba12240728dd1005f09f40ab814f0a9e242a014c00500e6117c00084550b1201942f988970fda02840728287016a247c873818080430b641728fb6803f01740f381eb2d1e00f414440198002162403285f3111a19bc00c80050002243c22f828d1342277417e4019800a0004006807308be11542c480650be6225c3f6888d0cde222c0668019026a0f343d1807b016a039404e81610bb200ea00cc0050002243c00f8999299207a2006c3a5001a008401485af0b6a00e40028589000201942f9888d0cde065c0068021005200c42d785b5111606f401792010672010456383ed0032267c4cc82fd04260c1401240418b12000403285f3111e470c485890d2d8e03c49054019801a11cc2c4800100ca17cc44688690a022c743378197004200a422f83ed02fe00143b081bd0b7616bc2da8001022615f410989851306006411f4039800a00044a5891f10720fb40de802f24021d8443a895504920ce40898257008201fa014c0050062000422f8029129626bc28081bd066e55a405b40298b12000403285f3111a19bc445819700522b1ca5383ed12e223ac4af847f04ae06f4b638a4900ea025a014c0050002243c47d890b10860cda010c005001a11cc2d785b50b12000403285f3111a19bc434888b019a248440889a30a022c7401081992992217c04a801988be0c2489e939501be00740078173009a02641bf814f075a0062010c589000201942f9888f2386117c010896d061244f4078930102fe02440c089c080430004490858900ca53f42f9400d801a00e4010843d000a168c2c4800100ca17cc44580cd016a56842f3878308be095c005806d00b20ff402089cd140200a43c28789129621d4280822113960772014c0050b3e162400080650be6223433788691242268c4b6850109161e5c29b4021807200340008065005200840274039801a056404d802180021e1448f83ed12a900360068077000201940ac802909ca16242f9888b037a00bc04d803909ca162400080650be6222c8bd804512f220e4a53897312e248040c08339261200844bb40458b12000403285f3111a19bc43484c907ee00b4a388044813700040328159005216242f9888d0cde21a404d4077800201940ac80290b1217cc446866f10d201dc04dc92112f60fdc0169471012b065c4b64077800a01dc3b0875302b2032c000806509ca16242f9888d0cde222c8bd845f11ae1ea41cb81ff00f65b1c0cb81f280ef00040328159005213942c485f3111a21a44458871037a00bc3c0832300ee2484408897b08ea4aac1fb84230ab600b4a5f80e280ef0c8c01781bd02b2032c05a800100ca00a42728589012a01dc46b839700f65b1c0ff802f02b202d427285890be622343378869111621c404d83f724b600b4211855b297e061204dc001032e260a03bc589000201942f9888b10e215643ac802124b601da04ac589000201942f9888b22f621c49b487a90eb2008403bc971067225da006c0050b12000403285f3111645ec006898d1346243c0148ac7087a12344cc80c101861b643d48753008d003622f817f01ea003421e8193091a024400280310426)))) (q (q (ReplayFast.packedGroup 6 0x84c0534005800a018a000c00504c60002057c18f000102b698780008153001412d8000814f00040028254814b001420840a380020014121409f800a1c32003c0070001026e00080050435026600282190001025e36e8000812b0014505409192220002047c001000a07da045c001000a0792043c4eb0001021600281de8103130c000407f800200140e9407d91b2000203bc005255d01d600281bb000101be002808a80d300140db4067ab5a0002032c001000a067202fc19b0001017600281950001016e0008005281901669b3800080ab48ac0004053800a4a1a027d3f900010136150800080970a6c00040498db60002023c6b1000101163578000808300148898000807f00144d14039800a268201ac0050e9100ce0028998805f00144ca402b800a2642014c4ff0001009628180008047142c000401f800a252a00ec2930001006e0348000801b0014487400b8712000a004c2a30003117c0bf80050016162400487430002117c09a80650be62234434801b224a00344a589cb129a26bc28081dd0bb20cdc036807301e2095c82f816119d62552006c005004a006c005858900020074006801e803b00243a1800b0b120004012912500360072006c00d00121d0c0058589000201942f9888d119a0094b1383890f0a006c09d888f2386222c8bd85d90b22008c2a580f100f60cdc1cb88fb24ca4f9c2ae897123760922011c0050062003400490b700450096002800b00121d0c89283a50062006c0068589000201942f9888d141227044d1896d124225a4280937b0bb21d343a780f127ca008e016805a803b257ca53890a803700c41d2800b0b1200243a18001224a006c4b68921004a2e1401a401b800a002c0048743224a00c400683390ec204ec2c4800100ca17cc446801b0e922534485850126f62e14264818103de260c06180c117722d94023868100a5006e0028113006200343b083a5038a002c2c4800100ca17cc4478861111645ec2f580090e8600948158397006a108caf28b850f1207fc4a589b1136a247c2f082130a021b94371875508890036002800b0b12000422f80650be6223446680090e86006c0068915003a0b0c1d289392c4e09ac03381d6803b003400d800b0b1200041d28939294e2432006c01b0016162400080650be6223c8e196b1001a0a3447d400d80620004006801d051a242c0b98024803b002c2c480090e8600aa00dc001003324ec146891e801b002c8ba80088017000422f800d12ba0074002800108be00344ae80f91322172c00d800929f2006447c800b020a0ffc10f400d88be05fc00280090e9e176401f801b0156029400c85e7001a000422f89a51376053c82f861b005a06fa00dc00108be01f400d895d003b00142c2800108be254400c800d00da26944c880090e8657a49b0887f1106218c35f812708821d840c080c3018249fc023855b08aa485a00dc00500fa04d400c85e7001a00242ec8161216e01bc0054019874a000422f86c10002117c00e800508be008c000896f1322006c00c4023800a000422f896f132223e41d281050d8210d448340198032241a00dc023003600d2011c00108be2694012401b8002117c1cb83cd0d821e2400d401d92ba03e400e402182a6020200ec0050002117c4c885cb0b0a25bc23a82c5001a01b4004874308c2326443c855b10e2131405d890680330ef4220400d8002117c4a8804300320024000845f0042110400689c306620072010c01900120c9c00ec7770109003609d8009001a1d3c2c8874d0bb2000422f8951074a1b043c289a506721ff4101925304021874007816911e208ac1bf80fb029e05fc00d8a250f610066002800d0002117c4a883a50d821e144d2899100e6095c4b7817f120e006c1de8397004a1102006c00508be00041d286c112a226444ae819710f221c4006807304ae25bc15a8906801b002422f87770ee600044a8895d032e220c35f8879019a4d84093808508820cc44e18203120e2d940f7801c8013000422f8009001a0d34002800108be0024006895d12a21d2c4c88197003221e4066936101f2241c00e85eb030200d408980911ef634dc7bf827b04da0ffc7c78f51074a002c5999010803b000422f88f9074a041497c86c08033000422f800912a200344ae819711061afc07c80192416270a00cc0050002117c004800d12ba254400c819711061afc0938441074a1b043c288370d5626443a5825d255e21f446894e106721a0414481e101d90066002800108be0024006895d12a21d2c4c8819710fa2344a70802d10fe21b4036807300e2270c1648165000a003495783fd0002117c00489511322173c162802312dd0036000845f001226944a885d900320034036807300e20c244e1913d23520b2407d8043005a02cc180867302fe02446ac40198012000422f8327066211044e183a513b90036a3880052d8e03f4078800108be00244a889910b9e0ff400681210fe221a446680190d6e0e2405092390925006622f817f001e00b42a080fb0a5617ac03d8171003222cc1d680dd0af90066002800108be0b3c2be8213075a0b140d34017800a1adc1c48cc500050036002841d0092001422f800108aa0ff4004899112a22cdc4359683005a28ac0a780871e7500260008065001a01cc00c85d900123edc9188a388013001400c8021002e) (q (ReplayFast.packedGroup 5 0x1a6434b869b045a013caa082e8802b003435580050b16165400c806d004a17540bd85e5003e00ac2e78785005e005c00a88eb0ec248043a180410f361a5c34d88d309b621942b584530216450c460401580560064002806d02f61d64019917b002900ce2c587ef084d00be006801f00561e142e786ab0032001400885950bca041400e802f00661fbc465967d223100ce88e88fa805f00343c285cf00ca1aac9008743008218f43cd869b0d3a232c97181db0279007e0068019000a3cec2c5802502f60c8c3bb802d067202ac43a89af128218b486a4005801a1654012817b0f4e007c00282d30bf200bc192804e800b17e4006802502f61e9c00f802f000a0dc402d80750d361234027402f801a009402f804e800b165400f8005013200640bd84070aee00f4017804d128500be00c806d026500162b58005080d007e00f802b803a247a00fc00d0bf200940228003003e1df43b9906500470b64856401f801a00942fc817b0f4e013c0068025008a17e40018595064a012c016800f242a419200cc00d003e17e4011802b0d2a0b4c00c402b801a1e9c012817b009d008e00687a7004a05ec022804f001a0bd401282130d2a0f6c169877300be1f5c023401f804a01cc2fc8a2a802f00344b98081009223e403e80871181005604b88aa801b0034004801e801b002400a8033002e00fc082800d25f2434402a40178f8600560158023002a00bc04a8109006e03c400b40158056008c07a801b0eba00542c49125170a00d40ad809f02fd005e015802324b2223c8e182ed0212005c04a9118802f00ac0119259111a19bc44791c300a65ac401c8589119a0bb40de82d3002e025403b842700761d0c036945900ce01e4007810d1f6501de3c0875d0035014e2c49300802b1d0c3a58017006a14ac2c894712d8e1e0407e8053002901c602285f080af015c00d402d8012005e00b802d00870074483402d802e008c3b8801b01ea1ddc92c8589111a223c33791c3005a00ec29594712d8e03f4078801526020ce4017402d80464964446866f032e162402285f102fe054c03d8a3f0149005601c801500e2010c0168420802f005c00e800c806705ec01940178eee03d43e1877f0efa1754022802502f617e400b804f00ee0c94052874b12cd013e06589fd0122013c79240a5803a242a03bc077008e18fc052805e808f000c02390ac802f01143bb852b28e25b1c0a3809b002e000c856800f008f0b8c7e5400b8132011c00540ab83e23cea034c0690dee05f2053c045087101e605480a6808318f4020403d8bca09d403c80ab007a088a02fc63f00be016c24640a7814e00b4109818480c7) (ReplayFast.packedGroup 4 0x5fa003c00500221d84000815b0f8602240e489510322113c10486a3005a020c0468007041a45cc29d820303fa035c10540078f860ec40bf40018bda001c009800101120182000c001000e004c02e90b5027e23ca009c001000e1d74009869702fa23ca009c00d0026000402096c7003a247c1fd890a802700040098075037a001c3ae80410f0200b401540138bda0004003875d0d2e0052008c01d1021001e2f6801a8003003401480010022001c00b8ef0800f012c0034011805600342f6801b000202840098029008a000c003801d005a242c9369064800f17b4000800704ca045405481bd0022006c3ae821701ea1a0403580f300ad00560be817e802700840bf4001801a17bc44688690052027400083fd002e123a000c00d029e055c2f6801b0bde223443485c720be0004052802b001a053c04e8045015a34942398012800300340ab814f20be02742f6801b0eba17bc446802901261d0c3b9877500021534053894c800317b40bf8153010a05f4203806f00020912008c0a900c5001600287a7003500162fc800d0032001400885e50b2a0054013801f004a1af4085876d015d009e00680251b5e005e0478045003a068200acf3b0efa1dcc01381f5129d00460068019000a3cec008802502f617943d3805d002a1e9431a81f50146))) (q (ReplayFast.packedGroup 3 0x4d8400040078f86010c2c4800d000200a4038802a80030004003800500a21f0c0058920800f00040498005000e003c00886c1124200b43b9800d004a001449080450baa17942fc8013013618d44b6807f0e9636c2009c00300465242008c00d00021f0c04481c912a21dcc3be844f0d46011411480750c7619ea007c00d000e000404980110bd21f0c4a8834d008a00b42ec859101161dcc33d800f235100460068001012600140094007801a00040498005000e0044009c6c1124228244e085e50baa1654016930b008a00944b6808b29210046003803100021f0c3ae8951069a00b429585d90b221e043a7874d00d2) (q (ReplayFast.packedGroup 1 0x1c4908045102200042f285d50b2a002c4b6852b06fe016400188cb00ba0894ae2809b019a07e402d812d026a1ebc102816d10bd002e00380051242) (ReplayFast.packedGroup 0 0x12001c00d800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38430 : (runProg 6 (evenMask 217) (s38430,get4 s38430 0) p38430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h64 h76 h78 h80 h87 h90 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z7593,(R u1 Z3 1)⟩,⟨(R Z1040 u88 88),(R Z4704 u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1744,(R Z5696 u126 126),Z1744,Z1744⟩,⟨(R u113 Z2506 113),Z6789,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3713,Z7782,(R (R Z192 u72 72) u76 76)⟩,⟨Z1160,Z5284,Z1160,Z1160⟩,⟨(R u109 Z1936 109),(R Z5788 u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2669 124),Z6910,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨Z1391,Z5404,Z1391,Z1391⟩,⟨(R u8 Z2064 8),Z6062,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2837 u87 87),Z7047,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4528,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1528,(R Z5533 u87 87),Z1528,Z1528⟩,⟨(R u43 Z2243 43),Z6506,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3102 124),Z7279,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7619,(R u65 Z30 65)⟩,⟨Z1095,Z5207,Z1095,Z1095⟩,⟨Z1782,Z5719,Z1782,Z1782⟩,⟨(R u49 Z2523 49),Z6830,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3774,Z7821,(R u8 Z263 8)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5317,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1979,(R Z5821 u126 126),Z1979,Z1979⟩,⟨(R u113 Z2719 113),Z6946,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4324,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1412,(R (R Z5429 u87 87) u126 126),Z1412,Z1412⟩,⟨(R Z2099 u72 72),Z6174,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u128 Z2871 128),Z7158,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z931 u90 90),Z4566,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1577,(R Z5552 u87 87),Z1577,Z1577⟩,⟨(R u45 Z2310 45),Z6588,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3182 u64 64),Z7421,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3599,Z7710,(R u65 Z65 65)⟩,⟨(R u24 Z1111 24),(R Z5227 u87 87),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1856,(R Z5745 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6852,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z341,Z3837,Z341,Z341⟩,⟨(R u26 Z1308 26),Z5352,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z1996,(R Z5848 u126 126),Z1996,Z1996⟩,⟨Z2763,Z6984,Z2763,Z2763⟩⟩,⟨⟨(R u109 Z660 109),(R Z4380 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1467,Z5474,Z1467,Z1467⟩,⟨Z2196,Z6306,Z2196,Z2196⟩,⟨Z2942,Z7216,Z2942,Z2942⟩⟩,⟨⟨Z986,Z4604,Z986,Z986⟩,⟨Z1594,(R Z5572 u87 87),Z1594,Z1594⟩,⟨(R u109 Z2328 109),Z6718,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7457,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,Z7746,(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),Z5260,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1880,(R Z5766 u126 126),Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z6884,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3885,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u26 Z1324 26),Z5381,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2047,Z5988,Z2047,Z2047⟩,⟨Z2801,Z7006,Z2801,Z2801⟩⟩,⟨⟨(R u78 Z722 78),Z4476,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1506,(R Z5501 u126 126),Z1506,Z1506⟩,⟨(R u107 Z2226 107),Z6372,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7249,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u24 Z1007 24),Z4659,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u24 Z1630 24),Z5664,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6749,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3328,Z7532,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7599,(R u1 Z18 1)⟩,⟨Z1064,(R Z4715 u126 126),Z1064,Z1064⟩,⟨Z1756,(R Z5703 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6797,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7787,(R u65 Z221 65)⟩,⟨(R u24 Z1205 24),Z5294,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1962,Z5801,Z1962,Z1962⟩,⟨Z2673,Z6914,Z2673,Z2673⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4240,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1395,Z5411,Z1395,Z1395⟩,⟨(R u8 Z2068 8),Z6078,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2841,Z7089,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4539,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1537 26),(R Z5537 u87 87),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6540,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u45 Z3121 45),Z7285,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,Z7688,(R u1 Z37 1)⟩,⟨(R u24 Z1099 24),Z5213,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u43 Z1793 43),Z5724,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2527 49),Z6839,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z3799,Z7835,Z283⟩,⟨(R u26 Z1255 26),Z5326,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1984,Z5827,Z1984,Z1984⟩,⟨Z2731,Z6955,Z2731,Z2731⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4331,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1419 12),Z5446,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6198,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2878,Z7191,Z2878,Z2878⟩⟩,⟨⟨Z936,Z4573,Z936,Z936⟩,⟨Z1581,(R (R Z5557 u87 87) u126 126),Z1581,Z1581⟩,⟨(R u109 Z2315 109),Z6638,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3232 u64 64),Z7438,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z7724,(R u65 Z69 65)⟩,⟨Z1115,(R Z5231 u87 87),Z1115,Z1115⟩,⟨Z1864,(R Z5752 u126 126),Z1864,Z1864⟩,⟨Z2574,Z6857,Z2574,Z2574⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3868,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1312 26),Z5362,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2021,Z5856,Z2021,Z2021⟩,⟨Z2773,Z6988,Z2773,Z2773⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4396 u87 87),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1487,Z5480,Z1487,Z1487⟩,⟨Z2202,Z6316,Z2202,Z2202⟩,⟨(R u26 Z2964 26),Z7220,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z992,Z4620,Z992,Z992⟩,⟨Z1611,(R Z5577 u87 87),Z1611,Z1611⟩,⟨(R u45 Z2332 45),Z6723,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z7466,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,Z7759,(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),(R Z5266 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1885,Z5770,Z1885,Z1885⟩,⟨(R Z2650 u60 60),Z6892,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1329 26),(R Z5388 u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2051,Z5996,Z2051,Z2051⟩,⟨Z2809,Z7014,Z2809,Z2809⟩⟩,⟨⟨(R Z748 u16 16),Z4496,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1513,(R Z5508 u126 126),Z1513,Z1513⟩,⟨(R u107 Z2230 107),Z6410,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),Z7255,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1019,Z4674,Z1019,Z1019⟩,⟨(R u80 Z1654 80),Z5668,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6754,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3378,Z7536,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7603,(R u65 Z22 65)⟩,⟨Z1077,(R Z4730 u126 126),Z1077,Z1077⟩,⟨Z1772,Z5709,Z1772,Z1772⟩,⟨(R u113 Z2514 113),Z6807,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3761,Z7792,(R u65 Z231 65)⟩,⟨(R u24 Z1210 24),Z5302,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1967,Z5807,Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z6936,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4252,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1401,(R Z5419 u87 87),Z1401,Z1401⟩,⟨Z2078,Z6102,Z2078,Z2078⟩,⟨(R u24 Z2850 24),Z7131,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z883,Z4550,Z883,Z883⟩,⟨(R u78 Z1553 78),(R Z5542 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6558,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3150 109),Z7401,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,Z7695,(R u1 Z41 1)⟩,⟨Z1103,Z5217,Z1103,Z1103⟩,⟨(R u107 Z1827 107),Z5733,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),Z6843,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3813,Z7844,(R u78 Z293 78)⟩,⟨Z1292,(R Z5331 u87 87),Z1292,Z1292⟩,⟨Z1988,Z5834,Z1988,Z1988⟩,⟨Z2749,Z6963,Z2749,Z2749⟩⟩,⟨⟨(R u45 Z633 45),Z4353,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z5464,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6210,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,Z7195,Z2893,Z2893⟩⟩,⟨⟨Z959,(R Z4581 u126 126),Z959,Z959⟩,⟨Z1585,(R Z5561 u87 87),Z1585,Z1585⟩,⟨(R u109 Z2320 109),Z6666,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,Z7445,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7735,Z88⟩,⟨Z1129,Z5248,Z1129,Z1129⟩,⟨Z1870,Z5756,Z1870,Z1870⟩,⟨(R u49 Z2588 49),Z6863,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3876,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1316 26),Z5372,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2029,(R Z5864 u126 126),Z2029,Z2029⟩,⟨(R Z2782 u126 126),Z6995,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4406 u87 87),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1494,Z5490,Z1494,Z1494⟩,⟨(R u43 Z2212 43),Z6334,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7225,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u24 Z996 24),Z4635,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1620 u87 87),(R Z5583 u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2356 109),Z6729,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z7481,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3680,Z7770,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 Z1152 24),Z5270,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1889,Z5775,Z1889,Z1889⟩,⟨(R u124 Z2659 124),Z6899,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z459,Z4210,Z459,Z459⟩,⟨Z1365,Z5393,Z1365,Z1365⟩,⟨Z2055,Z6012,Z2055,Z2055⟩,⟨Z2818,Z7023,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z756 80),(R Z4508 u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1517,(R Z5524 u87 87),Z1517,Z1517⟩,⟨(R u107 Z2235 107),Z6422,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7261,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z1029,Z4680,Z1029,Z1029⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5679,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R Z2457 u16 16),Z6760,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3433,Z7578,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,Z7612,(R u65 Z26 65)⟩,⟨(R Z1090 u87 87),Z5196,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1778,Z5713,Z1778,Z1778⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,Z7803,(R u65 Z239 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5308 u126 126),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1972,Z5813,Z1972,Z1972⟩,⟨(R u113 Z2712 113),Z6940,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4294,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1408,(R Z5424 u87 87),Z1408,Z1408⟩,⟨Z2087,Z6146,Z2087,Z2087⟩,⟨(R u24 Z2859 24),Z7141,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z921,Z4558,Z921,Z921⟩,⟨Z1573,(R Z5546 u87 87),Z1573,Z1573⟩,⟨(R u45 Z2299 45),Z6580,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3176,Z7413,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,Z7703,(R u1 Z45 1)⟩,⟨(R u24 Z1107 24),(R Z5223 u87 87),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1837,Z5739,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z6848,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3820,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1302 u90 90),(R Z5335 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1992,Z5842,Z1992,Z1992⟩,⟨Z2756,Z6967,Z2756,Z2756⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4368,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u124 Z1448 124),Z5468,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2177,Z6294,Z2177,Z2177⟩,⟨(R u113 Z2928 113),Z7199,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z982,Z4586,Z982,Z982⟩,⟨Z1589,(R Z5566 u87 87),Z1589,Z1589⟩,⟨(R u109 Z2324 109),Z6694,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3244 128),Z7451,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z7741,(R u65 Z115 65)⟩,⟨Z1139,(R Z5256 u126 126),Z1139,Z1139⟩,⟨Z1876,Z5761,Z1876,Z1876⟩,⟨(R u113 Z2605 113),Z6871,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3881,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1320 26),Z5376,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2041,Z5964,Z2041,Z2041⟩,⟨Z2787,Z7002,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4420 u87 87),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1500,Z5495,Z1500,Z1500⟩,⟨(R u43 Z2222 43),Z6350,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),Z7242,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u24 Z1002 24),Z4648,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1624 u87 87),Z5658,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6740,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3323,Z7497,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3707,Z7776,(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1156 24),(R Z5275 u126 126),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 Z1924 109),(R Z5781 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,Z6906,Z2664,Z2664⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4220,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1387,Z5399,Z1387,Z1387⟩,⟨(R u8 Z2059 8),Z6044,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2830,Z7031,Z2830,Z2830⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4515,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1521,(R Z5528 u87 87),Z1521,Z1521⟩,⟨(R u107 Z2239 107),Z6438,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3093 124),Z7269,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z1036 u88 88),Z4692,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5691 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6783,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3460,Z7588,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,Z7595,(R u1 Z8 1)⟩,⟨(R Z1041 u88 88),Z4706,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1745,Z5698,Z1745,Z1745⟩,⟨(R u113 Z2507 113),Z6791,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3715,Z7783,(R (R Z193 u72 72) u76 76)⟩,⟨Z1161,Z5286,Z1161,Z1161⟩,⟨Z1939,Z5791,Z1939,Z1939⟩,⟨Z2670,Z6911,Z2670,Z2670⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4237,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1392,(R Z5406 u126 126),Z1392,Z1392⟩,⟨(R u8 Z2065 8),Z6066,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2838 u87 87),Z7073,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4530,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1530 26),(R Z5534 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2244 43),Z6510,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,Z7281,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,Z7623,(R u65 Z32 65)⟩,⟨(R u24 Z1096 24),(R Z5208 u87 87),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1784,Z5720,Z1784,Z1784⟩,⟨(R u49 Z2524 49),Z6833,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3793,Z7828,(R Z272 u14 14)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5322,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1981,Z5823,Z1981,Z1981⟩,⟨(R u113 Z2720 113),Z6950,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4328,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1413,(R Z5430 u87 87),Z1413,Z1413⟩,⟨(R Z2100 u72 72),Z6178,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2872,Z7159,Z2872,Z2872⟩⟩,⟨⟨Z932,Z4568,Z932,Z932⟩,⟨Z1578,(R Z5553 u87 87),Z1578,Z1578⟩,⟨(R u45 Z2311 45),Z6594,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3183,Z7434,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3606,Z7714,(R u65 Z66 65)⟩,⟨Z1112,(R Z5228 u87 87),Z1112,Z1112⟩,⟨Z1859,Z5746,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6853,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z344,Z3854,Z344,Z344⟩,⟨(R u26 Z1309 26),Z5353,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2017,Z5849,Z2017,Z2017⟩,⟨Z2764,Z6985,Z2764,Z2764⟩⟩,⟨⟨(R u109 Z663 109),(R Z4384 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1468,Z5475,Z1468,Z1468⟩,⟨Z2197,Z6310,Z2197,Z2197⟩,⟨Z2946,Z7217,Z2946,Z2946⟩⟩,⟨⟨(R Z988 u87 87),Z4605,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1599,(R Z5573 u87 87),Z1599,Z1599⟩,⟨Z2329,Z6720,Z2329,Z2329⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7458,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,Z7754,(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),Z5262,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1881,Z5767,Z1881,Z1881⟩,⟨Z2626,Z6886,Z2626,Z2626⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3886,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u26 Z1325 26),Z5382,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2048,Z5990,Z2048,Z2048⟩,⟨Z2802,Z7007,Z2802,Z2802⟩⟩,⟨⟨Z724,Z4480,Z724,Z724⟩,⟨Z1507,Z5502,Z1507,Z1507⟩,⟨(R u107 Z2227 107),Z6386,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),Z7250,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u24 Z1008 24),Z4660,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u24 Z1636 24),Z5665,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6750,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3339,Z7533,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7600,(R u65 Z19 65)⟩,⟨Z1065,(R Z4716 u126 126),Z1065,Z1065⟩,⟨Z1768,Z5704,Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z6798,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,Z7788,(R u65 Z225 65)⟩,⟨(R u24 Z1206 24),Z5298,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1964,Z5802,Z1964,Z1964⟩,⟨(R u124 Z2674 124),Z6915,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4246 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R Z5413 u126 126),Z1397,Z1397⟩,⟨(R u8 Z2069 8),Z6086,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u24 Z2844 24),Z7098,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4540,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1543 u14 14),(R Z5538 u87 87),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6550,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u109 Z3143 109),Z7287,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,Z7689,(R u1 Z38 1)⟩,⟨Z1100,Z5214,Z1100,Z1100⟩,⟨(R u107 Z1815 107),Z5725,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3800,Z7837,(R u78 Z290 78)⟩,⟨(R u26 Z1258 26),(R Z5328 u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1985,Z5828,Z1985,Z1985⟩,⟨Z2734,Z6960,Z2734,Z2734⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4332,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u12 Z1421 12),Z5453,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6200,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2880 128),Z7192,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z941,Z4574,Z941,Z941⟩,⟨Z1582,(R Z5558 u87 87),Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z6646,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),Z7440,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z7727,(R u65 Z70 65)⟩,⟨Z1126,(R (R Z5233 u87 87) u126 126),Z1126,Z1126⟩,⟨Z1866,Z5753,Z1866,Z1866⟩,⟨Z2575,Z6858,Z2575,Z2575⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3873,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1313 26),Z5363,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2022,(R Z5858 u126 126),Z2022,Z2022⟩,⟨Z2776,Z6990,Z2776,Z2776⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4400 u87 87),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1488,(R Z5486 u126 126),Z1488,Z1488⟩,⟨Z2203,Z6320,Z2203,Z2203⟩,⟨(R u26 Z2965 26),Z7221,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z993,Z4624,Z993,Z993⟩,⟨Z1614,(R (R Z5579 u87 87) u126 126),Z1614,Z1614⟩,⟨(R u45 Z2334 45),Z6725,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7475,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3674,Z7760,Z139⟩,⟨(R u24 Z1149 24),Z5267,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1886,(R Z5772 u126 126),Z1886,Z1886⟩,⟨Z2651,Z6893,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1330 26),Z5389,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨Z2810,Z7016,Z2810,Z2810⟩⟩,⟨⟨(R Z749 u16 16),Z4498,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,(R Z5521 u87 87),Z1514,Z1514⟩,⟨(R u107 Z2232 107),Z6414,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),Z7257,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1023,Z4676,Z1023,Z1023⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5670 u126 126),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6756,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3388,Z7555,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7606,(R u65 Z23 65)⟩,⟨Z1078,(R Z4732 u126 126),Z1078,Z1078⟩,⟨Z1773,Z5710,Z1773,Z1773⟩,⟨(R u113 Z2515 113),Z6808,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z7797,(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5303,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1968,(R Z5809 u126 126),Z1968,Z1968⟩,⟨(R u49 Z2688 49),Z6937,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4272,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1403,(R Z5420 u87 87),Z1403,Z1403⟩,⟨Z2080,Z6118,Z2080,Z2080⟩,⟨Z2852,Z7138,Z2852,Z2852⟩⟩,⟨⟨(R u26 Z894 26),Z4552,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u78 Z1559 78),(R Z5543 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2273 107),Z6562,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3151 109),Z7402,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7697,(R u1 Z42 1)⟩,⟨Z1104,Z5218,Z1104,Z1104⟩,⟨(R u107 Z1828 107),Z5734,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z6844,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3816,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1293,(R Z5332 u87 87),Z1293,Z1293⟩,⟨Z1989,(R Z5837 u126 126),Z1989,Z1989⟩,⟨Z2750,Z6964,Z2750,Z2750⟩⟩,⟨⟨(R u45 Z634 45),Z4355,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u12 Z1430 12),Z5465,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2155,Z6216,Z2155,Z2155⟩,⟨(R u49 Z2902 49),Z7196,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z960,(R Z4582 u126 126),Z960,Z960⟩,⟨Z1586,(R Z5562 u87 87),Z1586,Z1586⟩,⟨(R u109 Z2321 109),Z6674,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3238 128),Z7447,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,Z7736,(R u1 Z89 1)⟩,⟨Z1130,Z5249,Z1130,Z1130⟩,⟨Z1873,Z5757,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z6867,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3878,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u26 Z1317 26),Z5373,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2032,Z5865,Z2032,Z2032⟩,⟨(R Z2784 u126 126),Z6997,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4408 u87 87),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1497,(R Z5492 u126 126),Z1497,Z1497⟩,⟨(R u43 Z2213 43),Z6336,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,Z7238,Z2999,Z2999⟩⟩,⟨⟨Z999,Z4636,Z999,Z999⟩,⟨Z1621,(R (R Z5586 u87 87) u126 126),Z1621,Z1621⟩,⟨(R u109 Z2357 109),Z6737,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,Z7483,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3683,Z7771,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 Z1153 24),Z5271,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1890,(R Z5777 u126 126),Z1890,Z1890⟩,⟨Z2660,Z6902,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z463 12),Z4212,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1371,(R Z5395 u126 126),Z1371,Z1371⟩,⟨(R u8 Z2056 8),Z6022,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2819,Z7024,Z2819,Z2819⟩⟩,⟨⟨(R u80 Z758 80),Z4512,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1518,(R Z5525 u87 87),Z1518,Z1518⟩,⟨(R u107 Z2236 107),Z6426,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7263,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z1030,(R Z4686 u126 126),Z1030,Z1030⟩,⟨Z1678,Z5683,Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),Z6762,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3434,Z7579,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,Z7614,(R u65 Z27 65)⟩,⟨(R Z1091 u87 87),Z5198,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1779,(R Z5715 u126 126),Z1779,Z1779⟩,⟨(R u113 Z2519 113),Z6814,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3767,Z7804,Z244⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5309,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1973,(R Z5816 u126 126),Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z6941,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4312,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1409,(R Z5425 u87 87),Z1409,Z1409⟩,⟨Z2089,Z6148,Z2089,Z2089⟩,⟨Z2867,Z7142,Z2867,Z2867⟩⟩,⟨⟨Z922,Z4560,Z922,Z922⟩,⟨Z1574,(R Z5547 u87 87),Z1574,Z1574⟩,⟨(R u45 Z2300 45),Z6582,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3179 u64 64),Z7414,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z7706,(R u65 Z62 65)⟩,⟨(R u24 Z1108 24),(R Z5224 u87 87),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1849,(R Z5741 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z6849,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3821,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1304 u90 90),(R Z5336 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1993,Z5843,Z1993,Z1993⟩,⟨Z2757,Z6969,Z2757,Z2757⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4374 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u124 Z1457 124),Z5469,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2178,Z6296,Z2178,Z2178⟩,⟨(R u113 Z2930 113),Z7200,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z983 u87 87),Z4588,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1590,(R Z5567 u87 87),Z1590,Z1590⟩,⟨(R u109 Z2325 109),Z6713,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3246 128),Z7453,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7742,(R u65 Z116 65)⟩,⟨Z1140,Z5257,Z1140,Z1140⟩,⟨Z1877,Z5762,Z1877,Z1877⟩,⟨(R u113 Z2612 113),Z6872,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3882,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u26 Z1321 26),Z5377,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2043,Z5970,Z2043,Z2043⟩,⟨Z2795,Z7003,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z714 78),Z4470,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1501,(R Z5497 u126 126),Z1501,Z1501⟩,⟨(R u43 Z2223 43),Z6364,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7244,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z1004,Z4652,Z1004,Z1004⟩,⟨Z1625,(R Z5661 u126 126),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6742,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3324,Z7499,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3708,Z7777,(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1157 24),Z5276,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u109 Z1925 109),Z5782,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 Z2665 124),Z6907,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u78 Z492 78),Z4224,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1388,(R Z5401 u126 126),Z1388,Z1388⟩,⟨Z2060,Z6050,Z2060,Z2060⟩,⟨Z2834,Z7032,Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4516,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1523,(R (R Z5530 u87 87) u126 126),Z1523,Z1523⟩,⟨(R u107 Z2240 107),Z6442,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7270,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z1037 u88 88),Z4694,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5692,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),Z6784,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,Z7589,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7597,(R u1 Z11 1)⟩,⟨Z1042,Z4708,Z1042,Z1042⟩,⟨Z1754,(R Z5700 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z6793,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,Z7784,(R u1 Z200 1)⟩,⟨Z1167,Z5288,Z1167,Z1167⟩,⟨Z1943,Z5792,Z1943,Z1943⟩,⟨(R u124 Z2671 124),Z6912,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4238,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1393,Z5408,Z1393,Z1393⟩,⟨Z2066,Z6068,Z2066,Z2066⟩,⟨(R Z2839 u87 87),Z7076,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1532 26),(R Z5535 u87 87),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6518,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u45 Z3108 45),Z7283,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,Z7628,(R u65 Z34 65)⟩,⟨(R u24 Z1097 24),Z5210,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u43 Z1789 43),Z5721,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z6835,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3794,Z7833,(R u78 Z281 78)⟩,⟨(R u24 Z1223 24),Z5323,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1982,Z5824,Z1982,Z1982⟩,⟨(R u113 Z2725 113),Z6953,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4329,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u26 Z1414 26),Z5443,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R Z2101 u72 72),Z6182,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u128 Z2874 128),Z7160,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z933 u90 90),Z4570,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1579,(R Z5554 u87 87),Z1579,Z1579⟩,⟨(R u109 Z2313 109),Z6620,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3184 u64 64),Z7435,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7721,(R u65 Z67 65)⟩,⟨Z1113,(R Z5229 u87 87),Z1113,Z1113⟩,⟨Z1862,(R Z5748 u126 126),Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6854,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3861,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1310 26),Z5356,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2018,(R Z5852 u126 126),Z2018,Z2018⟩,⟨Z2770,Z6986,Z2770,Z2770⟩⟩,⟨⟨(R u109 Z664 109),(R Z4388 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1471,Z5476,Z1471,Z1471⟩,⟨Z2200,Z6312,Z2200,Z2200⟩,⟨(R u26 Z2953 26),Z7218,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z989,Z4607,Z989,Z989⟩,⟨Z1602,(R (R Z5575 u87 87) u126 126),Z1602,Z1602⟩,⟨(R u45 Z2330 45),Z6721,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7459,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,Z7755,(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),Z5263,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1882,Z5768,Z1882,Z1882⟩,⟨Z2628,Z6890,Z2628,Z2628⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z3918 u87 87),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u26 Z1326 26),Z5384,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2049,Z5992,Z2049,Z2049⟩,⟨Z2805,Z7010,Z2805,Z2805⟩⟩,⟨⟨(R Z746 u16 16),Z4484,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,(R Z5504 u126 126),Z1509,Z1509⟩,⟨(R u107 Z2228 107),Z6394,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),Z7251,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1017,(R Z4668 u126 126),Z1017,Z1017⟩,⟨(R (R Z1648 u16 16) u64 64),Z5666,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6751,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3372,Z7534,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7601,(R u65 Z20 65)⟩,⟨Z1067,Z4718,Z1067,Z1067⟩,⟨Z1770,(R Z5707 u126 126),Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z7789,(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5299,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1965,Z5803,Z1965,Z1965⟩,⟨Z2677,Z6933,Z2677,Z2677⟩⟩,⟨⟨(R u107 Z551 107),(R Z4248 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1398,Z5414,Z1398,Z1398⟩,⟨Z2076,Z6088,Z2076,Z2076⟩,⟨Z2846,Z7099,Z2846,Z2846⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4546 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1547,(R (R Z5540 u87 87) u126 126),Z1547,Z1547⟩,⟨(R u107 Z2269 107),Z6552,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3145 109),Z7288,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7691,(R u1 Z39 1)⟩,⟨Z1101,Z5215,Z1101,Z1101⟩,⟨(R u107 Z1818 107),(R Z5730 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),Z6841,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3810,Z7838,(R u78 Z291 78)⟩,⟨(R u26 Z1261 26),(R Z5329 u87 87),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z1986,Z5831,Z1986,Z1986⟩,⟨Z2742,Z6961,Z2742,Z2742⟩⟩,⟨⟨Z618,Z4338,Z618,Z618⟩,⟨(R u26 Z1424 26),Z5456,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6206,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2883 128),Z7193,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z957,Z4575,Z957,Z957⟩,⟨Z1583,(R Z5559 u87 87),Z1583,Z1583⟩,⟨(R u109 Z2317 109),Z6654,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),Z7442,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,Z7728,(R u65 Z71 65)⟩,⟨Z1127,(R Z5234 u87 87),Z1127,Z1127⟩,⟨Z1867,Z5754,Z1867,Z1867⟩,⟨(R u49 Z2576 49),Z6859,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3874,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1314 26),Z5366,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2025,Z5859,Z2025,Z2025⟩,⟨Z2779,Z6992,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z702 78),(R Z4402 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1489,Z5487,Z1489,Z1489⟩,⟨Z2204,Z6330,Z2204,Z2204⟩,⟨(R u124 Z2975 124),Z7222,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u24 Z994 24),Z4632,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1617,(R Z5580 u87 87),Z1617,Z1617⟩,⟨(R u45 Z2335 45),Z6726,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R Z3314 u126 126) 128),Z7477,(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z7763,Z141⟩,⟨(R u24 Z1150 24),Z5268,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1887,Z5773,Z1887,Z1887⟩,⟨(R Z2653 u60 60),Z6895,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4198 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,Z5391,Z1360,Z1360⟩,⟨(R u8 Z2053 8),Z6008,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2815,Z7018,Z2815,Z2815⟩⟩,⟨⟨Z750,Z4500,Z750,Z750⟩,⟨Z1515,(R Z5522 u87 87),Z1515,Z1515⟩,⟨(R u107 Z2233 107),Z6416,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7259,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z1024,Z4677,Z1024,Z1024⟩,⟨(R u128 Z1664 128),Z5671,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨Z2435,Z6757,Z2435,Z2435⟩,⟨Z3399,Z7562,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7608,(R u65 Z24 65)⟩,⟨Z1088,Z5193,Z1088,Z1088⟩,⟨Z1774,Z5711,Z1774,Z1774⟩,⟨(R u113 Z2516 113),Z6809,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z7798,(R u65 Z233 65)⟩,⟨(R u24 Z1212 24),(R Z5305 u126 126),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1969,Z5810,Z1969,Z1969⟩,⟨(R u49 Z2694 49),Z6938,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4274,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1404,(R Z5421 u87 87),Z1404,Z1404⟩,⟨Z2081,Z6134,Z2081,Z2081⟩,⟨(R u24 Z2853 24),Z7139,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u26 Z901 26),Z4554,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5544 u87 87),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6574,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R Z3153 u126 126),Z7406,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7700,(R u1 Z43 1)⟩,⟨Z1105,(R Z5220 u126 126),Z1105,Z1105⟩,⟨(R u107 Z1830 107),(R Z5736 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),Z6845,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨Z1299,(R Z5333 u87 87),Z1299,Z1299⟩,⟨Z1990,Z5838,Z1990,Z1990⟩,⟨Z2751,Z6965,Z2751,Z2751⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4362 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1444,Z5466,Z1444,Z1444⟩,⟨Z2175,Z6218,Z2175,Z2175⟩,⟨Z2916,Z7197,Z2916,Z2916⟩⟩,⟨⟨Z970,(R Z4583 u126 126),Z970,Z970⟩,⟨Z1587,(R (R Z5564 u87 87) u126 126),Z1587,Z1587⟩,⟨(R u109 Z2322 109),Z6676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3239 128),Z7448,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7737,(R u1 Z91 1)⟩,⟨Z1131,Z5253,Z1131,Z1131⟩,⟨Z1874,(R Z5759 u126 126),Z1874,Z1874⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3879,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u26 Z1318 26),Z5374,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2035,(R Z5868 u126 126),Z2035,Z2035⟩,⟨(R Z2785 u126 126),Z6999,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4414 u87 87) u126 126),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1498,Z5493,Z1498,Z1498⟩,⟨(R u43 Z2214 43),Z6338,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3011 43),Z7239,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4642 u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1622 u87 87),Z5653,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6738,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3320,Z7484,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z177,Z3684,Z7772,Z177⟩,⟨(R u24 Z1154 24),Z5272,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z1892 45),Z5778,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),Z6903,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4214,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1383,Z5397,Z1383,Z1383⟩,⟨Z2057,Z6034,Z2057,Z2057⟩,⟨Z2821,Z7025,Z2821,Z2821⟩⟩,⟨⟨Z767,Z4513,Z767,Z767⟩,⟨Z1519,(R Z5526 u87 87),Z1519,Z1519⟩,⟨(R u107 Z2237 107),Z6430,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7265,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z1031,(R Z4688 u126 126),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5685 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6779,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3437,Z7584,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,Z7615,(R u65 Z28 65)⟩,⟨Z1093,Z5203,Z1093,Z1093⟩,⟨Z1780,Z5716,Z1780,Z1780⟩,⟨(R u113 Z2521 113),Z6815,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3769,Z7813,Z247⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5312 u126 126),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1975,Z5818,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6942,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4313 u87 87),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1410,(R Z5426 u87 87),Z1410,Z1410⟩,⟨Z2092,Z6160,Z2092,Z2092⟩,⟨(R u128 Z2868 128),Z7149,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z925,Z4562,Z925,Z925⟩,⟨Z1575,(R (R Z5549 u87 87) u126 126),Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z6584,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3180 u64 64),Z7417,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z7708,(R u65 Z63 65)⟩,⟨(R u24 Z1109 24),(R Z5225 u87 87),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1850,Z5742,Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z6850,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,Z3825,Z320,Z320⟩,⟨(R Z1305 u90 90),(R (R Z5338 u87 87) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1994,(R Z5845 u126 126),Z1994,Z1994⟩,⟨Z2759,Z6982,Z2759,Z2759⟩⟩,⟨⟨(R u109 Z657 109),(R Z4376 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5471 u126 126),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2179,Z6298,Z2179,Z2179⟩,⟨(R u113 Z2934 113),Z7206,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z984 u87 87),Z4596,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1591,(R Z5568 u87 87),Z1591,Z1591⟩,⟨(R u109 Z2326 109),Z6714,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3250,Z7455,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,Z7744,(R u65 Z117 65)⟩,⟨Z1141,Z5258,Z1141,Z1141⟩,⟨Z1878,Z5763,Z1878,Z1878⟩,⟨(R u113 Z2613 113),Z6879,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3883,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u26 Z1322 26),Z5378,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2044,Z5972,Z2044,Z2044⟩,⟨Z2796,Z7004,Z2796,Z2796⟩⟩,⟨⟨(R u78 Z715 78),Z4472,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1503,Z5498,Z1503,Z1503⟩,⟨(R u43 Z2224 43),Z6366,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7246,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z1005,Z4656,Z1005,Z1005⟩,⟨Z1626,Z5662,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6745,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3325,Z7518,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3710,Z7778,(R Z190 u72 72)⟩,⟨(R u24 Z1158 24),Z5281,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1930 109),(R Z5784 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2666,Z6908,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z503 78),Z4228,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1389,Z5402,Z1389,Z1389⟩,⟨(R u8 Z2062 8),Z6052,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2835 u87 87),Z7043,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4520,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u26 Z1524 26),(R Z5531 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2241 107),Z6494,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7274,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z1038 u88 88),Z4696,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1731,Z5693,Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z6787,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,Z7590,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z7598,(R u1 Z14 1)⟩,⟨Z1063,(R Z4713 u126 126),Z1063,Z1063⟩,⟨Z1755,Z5701,Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6796,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,Z7785,(R u1 Z206 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5291,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1956,Z5796,Z1956,Z1956⟩,⟨(R u124 Z2672 124),Z6913,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4239,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1394,(R Z5410 u126 126),Z1394,Z1394⟩,⟨(R u8 Z2067 8),Z6072,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2840,Z7087,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4537,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1534,(R Z5536 u87 87),Z1534,Z1534⟩,⟨(R u43 Z2247 43),Z6526,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3115 45),Z7284,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z35,Z3551,Z7630,Z35⟩,⟨(R u24 Z1098 24),Z5211,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u43 Z1792 43),(R Z5723 u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),Z6837,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3795,Z7834,(R u78 Z282 78)⟩,⟨Z1254,(R Z5325 u126 126),Z1254,Z1254⟩,⟨Z1983,(R Z5826 u126 126),Z1983,Z1983⟩,⟨(R u113 Z2726 113),Z6954,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z589 12),Z4330,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z5444,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6190,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2877 128),Z7189,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z934 u90 90),Z4572,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1580,(R Z5555 u87 87),Z1580,Z1580⟩,⟨(R u109 Z2314 109),Z6624,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,Z7436,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z7723,(R u65 Z68 65)⟩,⟨Z1114,(R Z5230 u87 87),Z1114,Z1114⟩,⟨Z1863,Z5749,Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z6856,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3866,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1311 26),(R Z5361 u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2020,Z5853,Z2020,Z2020⟩,⟨Z2772,Z6987,Z2772,Z2772⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4392 u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1477,(R Z5479 u126 126),Z1477,Z1477⟩,⟨Z2201,Z6314,Z2201,Z2201⟩,⟨Z2963,Z7219,Z2963,Z2963⟩⟩,⟨⟨(R u24 Z990 24),(R Z4616 u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1610,(R Z5576 u87 87),Z1610,Z1610⟩,⟨(R u45 Z2331 45),Z6722,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7465,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,Z7757,(R u65 Z128 65)⟩,⟨Z1146,Z5264,Z1146,Z1146⟩,⟨Z1884,Z5769,Z1884,Z1884⟩,⟨(R Z2649 u60 60),Z6891,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3926,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1327 26),Z5385,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2050,Z5994,Z2050,Z2050⟩,⟨Z2807,Z7012,Z2807,Z2807⟩⟩,⟨⟨(R Z747 u16 16),Z4488,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,Z5505,Z1510,Z1510⟩,⟨(R u107 Z2229 107),Z6406,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z7253,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1018,Z4672,Z1018,Z1018⟩,⟨Z1652,Z5667,Z1652,Z1652⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6753,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,Z7535,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7602,(R u65 Z21 65)⟩,⟨Z1076,Z4720,Z1076,Z1076⟩,⟨Z1771,Z5708,Z1771,Z1771⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,Z7791,(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5301 u126 126),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1966,Z5806,Z1966,Z1966⟩,⟨Z2681,Z6935,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z554 107),Z4250,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1399,(R Z5417 u126 126),Z1399,Z1399⟩,⟨Z2077,Z6094,Z2077,Z2077⟩,⟨(R u24 Z2847 24),Z7101,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4548 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1548 78),(R Z5541 u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2270 107),Z6554,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),Z7290,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z7693,(R u1 Z40 1)⟩,⟨Z1102,Z5216,Z1102,Z1102⟩,⟨(R u107 Z1819 107),Z5731,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),Z6842,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3811,Z7843,Z292⟩,⟨Z1280,(R Z5330 u87 87),Z1280,Z1280⟩,⟨Z1987,(R Z5833 u126 126),Z1987,Z1987⟩,⟨Z2748,Z6962,Z2748,Z2748⟩⟩,⟨⟨(R u45 Z631 45),Z4344,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 (R u12 Z1425 12) 26),Z5463,(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6208,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2889 u88 88),Z7194,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z958,Z4576,Z958,Z958⟩,⟨Z1584,(R Z5560 u87 87),Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3236 u64 64),Z7444,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3619,Z7733,Z87⟩,⟨Z1128,Z5247,Z1128,Z1128⟩,⟨Z1869,Z5755,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6860,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3875,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1315 26),(R Z5371 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2026,(R Z5862 u126 126),Z2026,Z2026⟩,⟨(R Z2781 u126 126),Z6993,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4404 u87 87),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1493,Z5489,Z1493,Z1493⟩,⟨Z2206,Z6332,Z2206,Z2206⟩,⟨(R u124 Z2986 124),Z7223,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u24 Z995 24),Z4633,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1619 u87 87),(R (R Z5582 u87 87) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2337 45),Z6727,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,Z7479,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3677,Z7764,(R u8 Z148 8)⟩,⟨(R u24 Z1151 24),Z5269,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1888,Z5774,Z1888,Z1888⟩,⟨(R Z2654 u60 60),Z6898,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z455,(R Z4200 u87 87),Z455,Z455⟩,⟨Z1362,Z5392,Z1362,Z1362⟩,⟨Z2054,Z6010,Z2054,Z2054⟩,⟨Z2816,Z7022,Z2816,Z2816⟩⟩,⟨⟨(R u80 Z755 80),(R Z4506 u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1516,(R Z5523 u87 87),Z1516,Z1516⟩,⟨(R u107 Z2234 107),Z6418,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7260,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z1025,Z4679,Z1025,Z1025⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z5678 u126 126),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R Z2456 u64 64),Z6758,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3432,Z7564,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7610,(R u65 Z25 65)⟩,⟨(R Z1089 u87 87),(R Z5194 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1775,Z5712,Z1775,Z1775⟩,⟨(R u113 Z2517 113),Z6810,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,Z7801,(R u65 Z237 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5306,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1970,(R Z5812 u126 126),Z1970,Z1970⟩,⟨(R u113 Z2708 113),Z6939,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4288,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1407,(R Z5423 u87 87),Z1407,Z1407⟩,⟨Z2086,Z6140,Z2086,Z2086⟩,⟨(R u24 Z2856 24),Z7140,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z906,Z4556,Z906,Z906⟩,⟨Z1572,(R Z5545 u87 87),Z1572,Z1572⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6578,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3163,Z7412,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,Z7701,(R u1 Z44 1)⟩,⟨(R u24 Z1106 24),Z5221,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1833,Z5737,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6846,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3818,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1301 u90 90),(R Z5334 u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1991,Z5839,Z1991,Z1991⟩,⟨Z2754,Z6966,Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4366,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u124 Z1446 124),Z5467,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2176,Z6226,Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z7198,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z971,(R Z4584 u126 126),Z971,Z971⟩,⟨Z1588,(R Z5565 u87 87),Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z6682,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3241 128),Z7449,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7739,(R u1 Z100 1)⟩,⟨Z1138,Z5254,Z1138,Z1138⟩,⟨Z1875,Z5760,Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z6870,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3880,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u26 Z1319 26),Z5375,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2038,(R Z5871 u126 126),Z2038,Z2038⟩,⟨(R Z2786 u126 126),Z7001,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4416 u87 87) u126 126),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1499,Z5494,Z1499,Z1499⟩,⟨(R u43 Z2221 43),Z6342,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3016 43),Z7240,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4644 u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1623 u87 87),Z5654,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2360 109),Z6739,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3322,Z7492,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z183,Z3688,Z7774,Z183⟩,⟨(R u24 Z1155 24),Z5273,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1918 109),Z5779,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2663 124),Z6904,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u12 Z474 12),Z4216,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1385,Z5398,Z1385,Z1385⟩,⟨(R u8 Z2058 8),Z6042,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2827,Z7027,Z2827,Z2827⟩⟩,⟨⟨Z776,Z4514,Z776,Z776⟩,⟨(R u26 Z1520 26),(R Z5527 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2238 107),Z6434,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7268,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z1035,Z4690,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5686,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6782,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3439,Z7586,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3525,Z7618,(R u65 Z29 65)⟩,⟨(R Z1094 u87 87),Z5204,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1781,Z5718,Z1781,Z1781⟩,⟨Z2522,Z6829,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z251 8),Z3773,Z7815,(R u8 Z251 8)⟩,⟨(R u24 Z1219 24),(R Z5313 u87 87),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1976,Z5819,Z1976,Z1976⟩,⟨(R u113 Z2718 113),Z6944,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4315 u87 87),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1411,(R Z5427 u87 87),Z1411,Z1411⟩,⟨(R Z2097 u72 72),Z6162,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2869,Z7152,Z2869,Z2869⟩⟩,⟨⟨(R Z930 u90 90),Z4564,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1576,(R Z5550 u87 87),Z1576,Z1576⟩,⟨(R u45 Z2309 45),Z6586,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3181 u64 64),Z7419,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,Z7709,(R u65 Z64 65)⟩,⟨(R u24 Z1110 24),(R Z5226 u87 87),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6851,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z326,Z3830,Z326,Z326⟩,⟨Z1306,(R Z5339 u87 87),Z1306,Z1306⟩,⟨Z1995,Z5846,Z1995,Z1995⟩,⟨Z2760,Z6983,Z2760,Z2760⟩⟩,⟨⟨(R u109 Z659 109),(R Z4378 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1466,Z5472,Z1466,Z1466⟩,⟨Z2195,Z6300,Z2195,Z2195⟩,⟨(R u113 Z2937 113),Z7207,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z985 u87 87),Z4600,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1592,(R Z5571 u87 87),Z1592,Z1592⟩,⟨(R u109 Z2327 109),Z6717,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3263,Z7456,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,Z7745,(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),Z5259,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1879,Z5764,Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z6881,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3884,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1323 26),(R Z5380 u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2046,Z5978,Z2046,Z2046⟩,⟨Z2797,Z7005,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z716 78),Z4474,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1505,Z5499,Z1505,Z1505⟩,⟨(R u43 Z2225 43),Z6368,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7248,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u24 Z1006 24),Z4657,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u24 Z1627 24),Z5663,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6746,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3327,Z7526,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3712,Z7779,(R Z191 u76 76)⟩,⟨Z1159,(R Z5283 u126 126),Z1159,Z1159⟩,⟨(R u109 Z1931 109),Z5785,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2668 124),Z6909,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4232,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,Z5403,Z1390,Z1390⟩,⟨Z2063,Z6058,Z2063,Z2063⟩,⟨(R Z2836 u87 87),Z7044,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4524,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u26 Z1526 26),(R Z5532 u87 87),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7276,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z1039,(R Z4702 u126 126),Z1039,Z1039⟩,⟨Z1742,Z5694,Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z6788,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,Z7591,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38430 ok38430)
