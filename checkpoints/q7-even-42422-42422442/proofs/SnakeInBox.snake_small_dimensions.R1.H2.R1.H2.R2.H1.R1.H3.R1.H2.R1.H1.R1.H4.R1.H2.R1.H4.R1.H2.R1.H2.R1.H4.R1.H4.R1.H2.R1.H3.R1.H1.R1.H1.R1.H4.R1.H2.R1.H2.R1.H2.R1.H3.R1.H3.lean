import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s19866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862963498122637312024) (lf 57349) (lf 57349)) (node (lf 128104984289417) (lf 954863185017077814) (lf 128104984289417) (lf 128104984289417)) (lf 53331750395921) (lf 3408201)) (node (node (lf 110511187435657) (lf 900814488306286620) (lf 110511187435657) (lf 110511187435657)) (node (lf 32439284441139) (lf 9127755784) (lf 32439284441139) (lf 32439284441139)) (lf 14564368537) (lf 878304191582781456)) (node (node (lf 114908697059465) (lf 7379535385880762466334) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592287) (lf 127554489745446) (lf 4362592287) (lf 4362592287)) (lf 16040927463) (lf 878307492936286266)) (node (node (lf 12550660251) (lf 7084387488397454164012) (lf 12550660251) (lf 12550660251)) (lf 99135164195684672269221896) (lf 14093884494345342271550) (lf 7822176171160722800656))) (node (node (node (lf 7158066364012550996100) (lf 7084369463003828371480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 7527172407557188288576) (lf 59926672416811) (lf 59926672416811)) (lf 1008921229322191048) (lf 3473749)) (node (node (lf 11476885643) (lf 954863182198259740) (lf 11476885643) (lf 11476885643)) (node (lf 12148170917) (lf 104463000387596) (lf 12148170917) (lf 12148170917)) (lf 122059885199514) (lf 89620399243288)) (node (node (lf 1220629) (lf 1008893186406088734) (lf 1220629) (lf 1220629)) (node (lf 864796144299327646) (lf 11812044848) (lf 864796144299327646) (lf 864796144299327646)) (lf 128108407095464) (lf 1008913531800387648)) (node (node (lf 999903581552459926) (lf 8265096202707324796972) (lf 999903581552459926) (lf 999903581552459926)) (lf 99740291179273090748661770) (lf 3375377) (lf 7600869285471334072336))) (node (node (node (lf 13221666949) (lf 864774699795087384) (lf 13221666949) (lf 13221666949)) (node (lf 4228210727) (lf 927851482857455688) (lf 4228210727) (lf 4228210727)) (lf 118761551708308) (lf 3228003)) (node (node (lf 918828891447050372) (lf 954873077803057180) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 450601) (lf 7674728317161321299980) (lf 450601) (lf 450601)) (lf 12986944728738600517712) (lf 13087260700)) (node (node (lf 954862087250813074) (lf 6863008542915004121128) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1663171) (lf 15570206824) (lf 1663171) (lf 1663171)) (lf 7449976937) (lf 1008922877850550356)) (node (node (lf 8412490009117514285188) (lf 837768495193604148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114912724033677) (lf 3408159) (lf 7527136352371890192400))) (node (node (node (lf 40134926016521) (lf 927828389891653660) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703017) (lf 14966669354) (lf 3288703017) (lf 3288703017)) (lf 1630359) (lf 3506553)) (node (node (lf 927828394321764490) (lf 7379472335485979164702) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12953542837) (lf 114359142055956) (lf 12953542837) (lf 12953542837)) (lf 1892515) (lf 878307491996762156)) (node (node (lf 1253401) (lf 900812292907139112) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 7010555475006696325162) (lf 1630279) (lf 1630279)) (lf 8523800691) (lf 810727101253779472)) (node (node (lf 2751766537) (lf 7084387493895012302902) (lf 2751766537) (lf 2751766537)) (lf 8781650092566125265038) (lf 3359035) (lf 900803493189877784)))) (node (node (node (node (lf 1204357) (lf 8264916047727113371672) (lf 1204357) (lf 1204357)) (node (lf 1044931881915957384) (lf 7600923351756606799930) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5436416017) (lf 3391821)) (node (node (lf 7379454313395251101828) (lf 1008900880973791260) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 133603213631667) (lf 8781397851398063046664) (lf 133603213631667) (lf 133603213631667)) (lf 761931) (lf 918841536031588368)) (node (node (lf 114910844559501) (lf 7527136360068471586846) (lf 114910844559501) (lf 114910844559501)) (node (lf 34638576148511) (lf 97867943788586) (lf 34638576148511) (lf 34638576148511)) (lf 16040911047) (lf 954865381221548067)) (node (node (lf 1279072873654468628) (lf 7379562415175108132908) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 114912455614601) (lf 3162371) (lf 6862963493724590800912))) (node (node (node (lf 4630585349) (lf 819738703521300504) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 7600977398250670227520) (lf 26941055082509) (lf 26941055082509)) (lf 1745107) (lf 3539287)) (node (node (lf 42333143965709) (lf 918836583665713180) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309043) (lf 130851279847436) (lf 4228309043) (lf 4228309043)) (lf 6241820749) (lf 94568939094044)) (node (node (lf 46731190542357) (lf 7084324435803647606824) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565935550622) (lf 107764890763326) (lf 105565935550622) (lf 105565935550622)) (lf 13429720636300764741676) (lf 954873085252239432)) (node (node (lf 303139) (lf 7084369478396991160372) (lf 303139) (lf 303139)) (lf 13893197963) (lf 3178773) (lf 7084369458605781860368))) (node (node (node (lf 2617319431) (lf 918817895323631640) (lf 2617319431) (lf 2617319431)) (node (lf 7449600043) (lf 7822347340931912024140) (lf 7449600043) (lf 7449600043)) (lf 729111) (lf 3285391)) (node (node (lf 2080514063) (lf 954876376337989660) (lf 2080514063) (lf 2080514063)) (node (lf 434201) (lf 1071933684510982156) (lf 434201) (lf 434201)) (lf 15101272273) (lf 878304192522305566)) (node (node (lf 2080579607) (lf 819747499614322728) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115941660810297348) (lf 8560036937906308562980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315726385) (lf 123158389571680)) (node (node (lf 1035927981128999074) (lf 7822284277342989189172) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 112713499443340) (lf 3522847) (lf 7822320286348798918672))) (node (node (node (lf 79791760605864921497911300) (lf 810740295393411100) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362477609) (lf 15972810835) (lf 4362477609) (lf 4362477609)) (lf 6510288981) (lf 3383707)) (node (node (lf 9346855575561) (lf 6862999530218191224862) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953493677) (lf 9933062164) (lf 12953493677) (lf 12953493677)) (lf 1990851) (lf 837768491234181172)) (node (node (lf 84122707067016) (lf 954855488435683368) (lf 84122707067016) (lf 84122707067016)) (node (lf 15503794375) (lf 8781695107665167712298) (lf 15503794375) (lf 15503794375)) (lf 16577781943) (lf 927820693310242832)) (node (node (lf 7046832169) (lf 7379562420672666271798) (lf 7046832169) (lf 7046832169)) (lf 53331750412365) (lf 3375425) (lf 6641539518842936737816)))) (node (node (node (node (lf 1204359) (lf 7084360455804573614104) (lf 1204359) (lf 1204359)) (node (lf 7181131819) (lf 900822188511789114) (lf 7181131819) (lf 7181131819)) (lf 114912858316945) (lf 3359055)) (node (node (lf 1006739467) (lf 900818886352863260) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 8781695088973470040072) (lf 1482805) (lf 1482805)) (lf 1007699) (lf 107212584484888)) (node (node (lf 936845489248256140) (lf 7822320294045380313118) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 69823216705567) (lf 127554758180906) (lf 69823216705567) (lf 69823216705567)) (lf 860261) (lf 1008913531397734458)) (node (node (lf 1302559) (lf 8265006130714777223212) (lf 1302559) (lf 1302559)) (lf 8560262142083443769540) (lf 3318163) (lf 7822194185559232315408))) (node (node (node (lf 9463472261) (lf 7600896311467144855576) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 7822347334334842257472) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1744981) (lf 3375457)) (node (node (lf 112709673787531) (lf 900825483422728220) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107989974220161190) (lf 7010501415318493364236) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 778319) (lf 107214866432028)) (node (node (lf 117108257235091) (lf 7822194198753371848744) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581247) (lf 127556503011396) (lf 1581247) (lf 1581247)) (lf 909391) (lf 954875282128011340)) (node (node (lf 1368227) (lf 8264961099116549947444) (lf 1368227) (lf 1368227)) (lf 59928551661581) (lf 3408153) (lf 7084387473004291375120))) (node (node (node (lf 11208302727) (lf 954846692342661144) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567661928462) (lf 954876379156611150) (lf 11142328850567661928462) (lf 11142328850567661928462)) (lf 581655) (lf 3482023)) (node (node (lf 87420906365067) (lf 6346436652957855711262) (lf 87420906365067) (lf 87420906365067)) (node (lf 11511056562061215858712) (lf 93468018163726) (lf 11511056562061215858712) (lf 11511056562061215858712)) (lf 1892581) (lf 774711497837576227)) (node (node (lf 10268893331) (lf 837761898123837480) (lf 10268893331) (lf 10268893331)) (node (lf 125908377215173) (lf 8560081973902582349860) (lf 125908377215173) (lf 125908377215173)) (lf 1657384043480219696) (lf 6862873421732043227152)) (node (node (lf 2751782949) (lf 7600959377255090946100) (lf 2751782949) (lf 2751782949)) (lf 100949364644900102929465358) (lf 3162407) (lf 7822347307946563190800))) (node (node (node (lf 84122371432583) (lf 927833887449874460) (lf 84122371432583) (lf 84122371432583)) (node (lf 106114751766673) (lf 78074452492296) (lf 106114751766673) (lf 106114751766673)) (lf 6510288969) (lf 3506559)) (node (node (lf 82209907429028706310520840) (lf 7600869293167915466782) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 105565599989932) (lf 104464611000356) (lf 105565599989932) (lf 105565599989932)) (lf 7852630117) (lf 1008905279020367907)) (node (node (lf 118757524684936) (lf 810742499382820908) (lf 118757524684936) (lf 118757524684936)) (node (lf 8486430125394151096454) (lf 8781505960878864318514) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1693418338862825560) (lf 6862900443329807499280)) (node (node (lf 92919941079177) (lf 8265006136212335362102) (lf 92919941079177) (lf 92919941079177)) (lf 5436465225) (lf 3506497) (lf 711652312464211992)))) (node (node (node (node (lf 1335435) (lf 7822230218754297856024) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 927843786276061242) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 123709085556937) (lf 3539279)) (node (node (lf 13624254603) (lf 98964502642716) (lf 13624254603) (lf 13624254603)) (node (lf 3557072917) (lf 91268860657676) (lf 3557072917) (lf 3557072917)) (lf 104576584825608356753915930) (lf 878307490654584856)) (node (node (lf 3422724115) (lf 7822347315643144585246) (lf 3422724115) (lf 3422724115)) (node (lf 8523341855) (lf 104465416306736) (lf 8523341855) (lf 8523341855)) (lf 7047028777) (lf 918841539252813888)) (node (node (lf 10551960982613777367054) (lf 8265042159511796252716) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8560262142083443769480) (lf 3178761) (lf 6862999522521609830416))) (node (node (node (lf 10000375941) (lf 7527136356769936703512) (lf 10000375941) (lf 10000375941)) (node (lf 3288686607) (lf 1008911878103760960) (lf 3288686607) (lf 3288686607)) (lf 102762974726248130400632852) (lf 3490145)) (node (node (lf 774698310208405636) (lf 1008911876090232860) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421721) (lf 8781415867995595816972) (lf 3691421721) (lf 3691421721)) (lf 1827023) (lf 113262784528412)) (node (node (lf 117110136316053) (lf 7527082322370501181480) (lf 117110136316053) (lf 117110136316053)) (node (lf 565315) (lf 130855843250256) (lf 565315) (lf 565315)) (lf 131407344877774) (lf 954876383787122766)) (node (node (lf 88255274414891845003001860) (lf 7527109350565335220276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 100344827939109294114947084) (lf 3440925) (lf 7822257235954015617040))) (node (node (node (lf 1122313) (lf 837756396002066460) (lf 1122313) (lf 1122313)) (node (lf 401449) (lf 1071933684510777356) (lf 401449) (lf 401449)) (lf 2023641) (lf 3375481)) (node (node (lf 113810124972175) (lf 6641602572536254922782) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819325107) (lf 90169885884436) (lf 12819325107) (lf 12819325107)) (lf 1876131) (lf 878307491728326696)) (node (node (lf 10671546515) (lf 864783495888109608) (lf 10671546515) (lf 10671546515)) (node (lf 7822338331541218279556) (lf 8560081975002093977638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852433461) (lf 684626316653428752)) (node (node (lf 2751782921) (lf 927840487741177908) (lf 2751782921) (lf 2751782921)) (lf 131405666967695) (lf 3457327) (lf 774702701744455704))) (node (node (node (lf 92918464454789) (lf 810742494416699420) (lf 92918464454789) (lf 92918464454789)) (node (lf 105564995944592) (lf 96766150443016) (lf 105564995944592) (lf 105564995944592)) (lf 5973286937) (lf 107212047613968)) (node (node (lf 79724190736521) (lf 7084369466302363254814) (lf 79724190736521) (lf 79724190736521)) (node (lf 35738356244511) (lf 11006738468) (lf 35738356244511) (lf 35738356244511)) (lf 15638241477) (lf 864791194952532022)) (node (node (lf 3959660571) (lf 7600878308063751618604) (lf 3959660571) (lf 3959660571)) (lf 44535120437257) (lf 8255266875) (lf 6346436645261274316816)) (node (node (lf 128104447402121) (lf 900819989488533558) (lf 128104447402121) (lf 128104447402121)) (lf 5436465169) (lf 3260741) (lf 7527028270378879615000))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084324427007554584600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792726454291169416) (lf 1008906380545622070) (lf 792726454291169416) (lf 792726454291169416)) (lf 5436448785) (lf 3424585)) (node (node (lf 110512261177481) (lf 918828887084204060) (lf 110512261177481) (lf 110512261177481)) (node (lf 63225878470707) (lf 8781388844198808289288) (lf 63225878470707) (lf 63225878470707)) (lf 15101272265) (lf 864780748316999696)) (node (node (lf 114910844559503) (lf 7822257243650597011486) (lf 114910844559503) (lf 114910844559503)) (node (lf 8523358271) (lf 130853024677926) (lf 8523358271) (lf 8523358271)) (lf 16577798375) (lf 900827140340645946)) (node (node (lf 837756402512576650) (lf 7379535393577343860780) (lf 837756402512576650) (lf 837756402512576650)) (lf 99135754527523827993837576) (lf 115457101795695841518534718) (lf 756683910691487760))) (node (node (node (lf 1089541) (lf 7379517368183718068248) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 7600959383852160712768) (lf 24741897609229) (lf 24741897609229)) (lf 941365585509941392) (lf 3539285)) (node (node (lf 13624500363) (lf 100064014286876) (lf 13624500363) (lf 13624500363)) (node (lf 12148170901) (lf 107761535320076) (lf 12148170901) (lf 12148170901)) (lf 6510321749) (lf 107212585287704)) (node (node (lf 15944596496403) (lf 6641602578033813061672) (lf 15944596496403) (lf 15944596496403)) (node (lf 105565935583414) (lf 130853695766576) (lf 105565935583414) (lf 105565935583414)) (lf 16040943787) (lf 105564056043584)) (node (node (lf 999903581552459918) (lf 954857687458938924) (lf 999903581552459918) (lf 999903581552459918)) (lf 13893214411) (lf 3408145) (lf 7822230214356251344912))) (node (node (node (lf 13221798021) (lf 7822320290746845429784) (lf 13221798021) (lf 13221798021)) (node (lf 2886000655) (lf 8265096218100487585864) (lf 2886000655) (lf 2886000655)) (lf 117112082825364) (lf 3342691)) (node (node (lf 918828891648401540) (lf 109959619084316) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 450585) (lf 882782500026875916) (lf 450585) (lf 450585)) (lf 1585320401457348696) (lf 878294296917508126)) (node (node (lf 954862087049461892) (lf 7084369471799921393704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 15972810860) (lf 1613893) (lf 1613893)) (lf 7449976881) (lf 116559172321364)) (node (node (lf 8412526040113556504708) (lf 7379562419573154644020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114362968260804) (lf 3440927) (lf 7600923328666862616592))) (node (node (node (lf 40134926082057) (lf 954849988058529820) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416605713) (lf 13959422032) (lf 35737416605713) (lf 35737416605713)) (lf 2023575) (lf 3187075)) (node (node (lf 927828394321764486) (lf 8264916051025648255006) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1581243) (lf 127553281785876) (lf 1581243) (lf 1581243)) (lf 1990891) (lf 1008913530458210348)) (node (node (lf 1677910025) (lf 7822338313941447966760) (lf 1677910025) (lf 1677910025)) (node (lf 5302198343) (lf 792727000153718826) (lf 5302198343) (lf 5302198343)) (lf 8523800679) (lf 837748699420655632)) (node (node (lf 7046766629) (lf 7822257256844736544822) (lf 7046766629) (lf 7046766629)) (lf 8781650092016033906830) (lf 3391803) (lf 918817891967795224)))) (node (node (node (node (lf 1335429) (lf 774702707247513624) (lf 1335429) (lf 1335429)) (node (lf 1044931881915941000) (lf 7822284280641524072506) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6510223377) (lf 3457357)) (node (node (lf 7379454317793297612932) (lf 94566456066076) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6863008549520194945170) (lf 7674638242969750470664) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1007709) (lf 927848735286345744)) (node (node (lf 114910844559497) (lf 7600923336363444011038) (lf 114910844559497) (lf 114910844559497)) (node (lf 69823216705591) (lf 104465013653546) (lf 69823216705591) (lf 69823216705591)) (lf 16040911015) (lf 954865386523361338)) (node (node (lf 1279072873654468620) (lf 7527136367765052981292) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 128106595147913) (lf 3187075) (lf 7084324422609508073488))) (node (node (node (lf 1409392645) (lf 7084387477402337886232) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416805) (lf 7822338327135587500096) (lf 59926672416805) (lf 59926672416805)) (lf 1728707) (lf 3359067)) (node (node (lf 42334217707533) (lf 927843783054671900) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405351) (lf 9396191244) (lf 3691405351) (lf 3691405351)) (lf 6241820701) (lf 107213926793244)) (node (node (lf 46732801187861) (lf 7379472340983537303592) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 127556100358206) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 1008916280780783688)) (node (node (lf 319523) (lf 7379517383576880857140) (lf 319523) (lf 319523)) (lf 8634004080183119200394) (lf 3277077) (lf 7822239221555506102288))) (node (node (node (lf 4765048839) (lf 7822347312344609701912) (lf 4765048839) (lf 4765048839)) (node (lf 7449436175) (lf 8265096220299510841420) (lf 7449436175) (lf 7449436175)) (lf 680007) (lf 3375473)) (node (node (lf 43432789811215) (lf 113258154016796) (lf 43432789811215) (lf 43432789811215)) (node (lf 532521) (lf 76973599457292) (lf 532521) (lf 532521)) (lf 123709958062288) (lf 878307491057238046)) (node (node (lf 3691192343) (lf 7084387486198430908456) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115943859833552900) (lf 8781397866791225835556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1657385143260479568) (lf 684626310076760080)) (node (node (lf 1035920284480454790) (lf 8265006135112823734324) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 114362968211596) (lf 3178789) (lf 900799098767605776))) (node (node (node (lf 79791760605869319544422404) (lf 864783491727163420) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670225) (lf 15973638254) (lf 3288670225) (lf 3288670225)) (lf 5973385289) (lf 3408255)) (node (node (lf 26939175854093) (lf 7084360459103108497438) (lf 26939175854093) (lf 26939175854093)) (node (lf 1581237) (lf 91270471270436) (lf 1581237) (lf 1581237)) (lf 8929278100447367282850) (lf 878304193998700596)) (node (node (lf 972861642219094152) (lf 6715425585324827770924) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13490512007) (lf 1044928579823796266) (lf 13490512007) (lf 13490512007)) (lf 135805928259766) (lf 954842291477118992)) (node (node (lf 57727649128457) (lf 7527136373262611120182) (lf 57727649128457) (lf 57727649128457)) (lf 5436465229) (lf 3408193) (lf 6862900447727854010392)))) (node (node (node (node (lf 1335431) (lf 7379508360984463310872) (lf 1335431) (lf 1335431)) (node (lf 837764100167843978) (lf 7822338323837052616762) (lf 837764100167843978) (lf 837764100167843978)) (lf 123709085573321) (lf 3440975)) (node (node (lf 9597722763) (lf 918833285130780700) (lf 9597722763) (lf 9597722763)) (node (lf 3557187605) (lf 78074720927756) (lf 3557187605) (lf 3557187605)) (lf 1007691) (lf 878288798956634136)) (node (node (lf 936845489248256136) (lf 900806795349000222) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4228309023) (lf 11409391658) (lf 4228309023) (lf 4228309023)) (lf 860233) (lf 107214866989114)) (node (node (lf 10551960965571011592206) (lf 864785694911365164) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 7969930299079227113608) (lf 3326211) (lf 8264916043329066860560))) (node (node (node (lf 10000343173) (lf 7822257240352062128152) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 927847084810944576) (lf 11611234445) (lf 11611234445)) (lf 64327135043605) (lf 3408225)) (node (node (lf 112709673787525) (lf 918839882200645660) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974220161174) (lf 738667311950757900) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1040479) (lf 105564055535644)) (node (node (lf 117110136283283) (lf 8264916056523206393896) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575601) (lf 13154222148) (lf 12953575601) (lf 12953575601)) (lf 8523735119) (lf 954875284275494988)) (node (node (lf 1400995) (lf 819754096684089396) (lf 1400995) (lf 1400995)) (lf 100344827939109294114947140) (lf 3473689) (lf 7379535378184181071888))) (node (node (node (lf 13355786375) (lf 1008889887871205400) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 1008922873220038740) (lf 1450033) (lf 1450033)) (lf 974871) (lf 3506545)) (node (node (lf 113809185431691) (lf 6641584558137745408030) (lf 113809185431691) (lf 113809185431691)) (node (lf 1531963) (lf 96766553096206) (lf 1531963) (lf 1531963)) (lf 1925349) (lf 774711505823563816)) (node (node (lf 10671562903) (lf 7379562412976084877352) (lf 10671562903) (lf 10671562903)) (node (lf 117111478853765) (lf 855774096402137124) (lf 117111478853765) (lf 117111478853765)) (lf 7852679219) (lf 7084234350616960499728)) (node (node (lf 22542605918217) (lf 8265042163909842763828) (lf 22542605918217) (lf 22542605918217)) (lf 100949364644900102929432590) (lf 3227943) (lf 8265096187314162008080))) (node (node (node (lf 110510650499207) (lf 954855485616750620) (lf 110510650499207) (lf 110510650499207)) (node (lf 106114751733905) (lf 90169080578056) (lf 106114751733905) (lf 106114751733905)) (lf 794713) (lf 3539327)) (node (node (lf 10035389090457605750796) (lf 7822230222052832739358) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1564735) (lf 107763145932836) (lf 1564735) (lf 1564735)) (lf 7315693637) (lf 1008913530995081268)) (node (node (lf 118757524668552) (lf 7084369473998944649260) (lf 118757524668552) (lf 118757524668552)) (node (lf 1646665) (lf 1044942872938086468) (lf 1646665) (lf 1646665)) (lf 8523833459) (lf 7084261372214724771856)) (node (node (lf 128104447402149) (lf 864791192469504054) (lf 128104447402149) (lf 128104447402149)) (lf 44535523123217) (lf 3522881) (lf 6346436649659320827928)))) (node (node (node (node (lf 1597579) (lf 8264952076524132401176) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 8265096210403906191418) (lf 1417261) (lf 1417261)) (lf 114912724066449) (lf 3375445)) (node (node (lf 10403045515) (lf 864791188308672540) (lf 10403045515) (lf 10403045515)) (node (lf 7852171301) (lf 93467883945996) (lf 7852171301) (lf 7852171301)) (lf 1728715) (lf 918841536568459288)) (node (node (lf 10134659219) (lf 927828393113272350) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405471) (lf 107763951239216) (lf 106115691405471) (lf 106115691405471)) (lf 128108541542600) (lf 927847087293972544)) (node (node (lf 86441664369572064459407374) (lf 900814491930394668) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8560262142083443753096) (lf 3293449) (lf 7084360451406527102992))) (node (node (node (lf 11074117765) (lf 7600923333064909127704) (lf 11074117765) (lf 11074117765)) (node (lf 3288653839) (lf 7600977402648716738632) (lf 3288653839) (lf 3288653839)) (lf 102762974708232082422267924) (lf 3514795)) (node (node (lf 918813498284261508) (lf 105561572507676) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 450613) (lf 792710507479302156) (lf 450613) (lf 450613)) (lf 1826975) (lf 116559171977244)) (node (node (lf 117110136283269) (lf 7600869298665473605672) (lf 117110136283269) (lf 117110136283269)) (node (lf 614467) (lf 13959594064) (lf 614467) (lf 614467)) (lf 16040935630) (lf 1008919579315667022)) (node (node (lf 99517145063557) (lf 7600896326860307644468) (lf 99517145063557) (lf 99517145063557)) (lf 100344827939109294114897932) (lf 3473693) (lf 8264979093723850162192))) (node (node (node (lf 13745036271623) (lf 864777994168942620) (lf 13745036271623) (lf 13745036271623)) (node (lf 4362477585) (lf 14161313828) (lf 4362477585) (lf 4362477585)) (lf 1777815) (lf 3408249)) (node (node (lf 113810124955787) (lf 6715389548831227346974) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819325099) (lf 93468420816916) (lf 12819325099) (lf 12819325099)) (lf 1925351) (lf 1008913530189774888)) (node (node (lf 12282159251) (lf 7527172394363048755240) (lf 12282159251) (lf 12282159251)) (node (lf 8412634141899923931268) (lf 8781505954281794551846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13724904574675183108148) (lf 711647907975233552)) (node (node (lf 7046766631) (lf 8265096207105371308084) (lf 7046766631) (lf 7046766631)) (lf 8781650092566125297862) (lf 3162419) (lf 810731499300290584))) (node (node (node (lf 92919001325701) (lf 819749693805658140) (lf 92919001325701) (lf 92919001325701)) (node (lf 105564995911824) (lf 104462731952136) (lf 105564995911824) (lf 105564995911824)) (lf 729113) (lf 878288798419763216)) (node (node (lf 97316511015053) (lf 7822239229252087496734) (lf 97316511015053) (lf 97316511015053)) (node (lf 69823350956091) (lf 11006804004) (lf 69823350956091) (lf 69823350956091)) (lf 15638241445) (lf 927848737836482614)) (node (node (lf 3959676955) (lf 7822239236948668891180) (lf 3959676955) (lf 3959676955)) (lf 57729259970569) (lf 14093884496544902529118) (lf 6641584550441164013584)) (node (node (lf 97318121808009) (lf 7822338321638029361206) (lf 97318121808009) (lf 97318121808009)) (lf 5436448841) (lf 3293509) (lf 756688308737998872))))) (node (node (node (node (node (lf 1106053) (lf 7379472332187444281368) (lf 1106053) (lf 1106053)) (node (lf 1044931881915957412) (lf 7379562422871689527354) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 6510223433) (lf 3457353)) (node (node (lf 110512261243017) (lf 927836086473162780) (lf 110512261243017) (lf 110512261243017)) (node (lf 92487031301390908245950482) (lf 6494001586253917896712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 15101272217) (lf 878307490117713936)) (node (node (lf 97316510998665) (lf 837756400565698590) (lf 97316510998665) (lf 97316510998665)) (node (lf 69823350956063) (lf 11141021734) (lf 69823350956063) (lf 69823350956063)) (lf 15638257863) (lf 918841538850160698)) (node (node (lf 1279038238836817932) (lf 8264979109117012951084) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 99135754527527676485877768) (lf 1843393) (lf 6641602564839673528336))) (node (node (node (lf 1409359877) (lf 7600878297068635340824) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 7822320312737077985344) (lf 59926403964965) (lf 59926403964965)) (lf 1008921229322158224) (lf 3359063)) (node (node (lf 1155085) (lf 864793387331960860) (lf 1155085) (lf 1155085)) (node (lf 12148056213) (lf 127552744914956) (lf 12148056213) (lf 12148056213)) (lf 6510321741) (lf 107212987154460)) (node (node (lf 46731190509587) (lf 6715389554328785485864) (lf 46731190509587) (lf 46731190509587)) (node (lf 864796144299327646) (lf 11812110384) (lf 864796144299327646) (lf 864796144299327646)) (lf 15772246187) (lf 107215269642304)) (node (node (lf 999903581552427150) (lf 1008900882987483180) (lf 999903581552427150) (lf 999903581552427150)) (lf 13758980235) (lf 3457297) (lf 8264952072126085890064))) (node (node (node (lf 7231862348606289805445) (lf 900803496814116888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449436199) (lf 954873080621727816) (lf 7449436199) (lf 7449436199)) (lf 729159) (lf 3178861)) (node (node (lf 1171471) (lf 954875276826345500) (lf 1171471) (lf 1171471)) (node (lf 532533) (lf 936825695555420172) (lf 532533) (lf 532533)) (lf 1585320401457348688) (lf 819744752982736926)) (node (node (lf 954862087250813060) (lf 7822239234749645635624) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 46734412161093) (lf 950380) (lf 46734412161093) (lf 46734412161093)) (lf 7449944113) (lf 116561319805012)) (node (node (lf 88859811120682653817520134) (lf 7527136372163099492404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 936861435992506508) (lf 3473695) (lf 7822284257551779889168))) (node (node (node (lf 79790579942186610048679940) (lf 86869874556956) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4362477613) (lf 15570108499) (lf 4362477613) (lf 4362477613)) (lf 9076798002143725928598) (lf 3416479)) (node (node (lf 927828394254614662) (lf 774706005782396958) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1532085) (lf 9932996628) (lf 1532085) (lf 1532085)) (lf 1925315) (lf 107213927465004)) (node (node (lf 1677893641) (lf 918826691416653864) (lf 1677893641) (lf 1677893641)) (node (lf 6912811079) (lf 855777394937020458) (lf 6912811079) (lf 6912811079)) (lf 8523800631) (lf 864770297587531792)) (node (node (lf 57727112224777) (lf 8264979114614571089974) (lf 57727112224777) (lf 57727112224777)) (lf 1712209) (lf 3506491) (lf 954846689523630104)))) (node (node (node (node (lf 1597573) (lf 6715425574329711493144) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 864793391492759610) (lf 3959791659) (lf 3959791659)) (lf 114912858317001) (lf 3490125)) (node (node (lf 7379454317793767399558) (lf 837768490630152220) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8929043885775664726162) (lf 8560081958509419560968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 761883) (lf 1008913528579162128)) (node (node (lf 792713258540826760) (lf 7822284265248361283614) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4228341791) (lf 107763548586026) (lf 4228341791) (lf 4228341791)) (lf 1908841) (lf 954865381221621818)) (node (node (lf 10478164980977407000588) (lf 7600923344060025405484) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 128107132035269) (lf 3252619) (lf 7379472327789397770256))) (node (node (node (lf 2483200005) (lf 7379535382582227583000) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 8265060184905422045248) (lf 59926672416781) (lf 59926672416781)) (lf 1990867) (lf 3391835)) (node (node (lf 42334217805837) (lf 954865381221548060) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691405335) (lf 6272631652368769122316) (lf 3691405335) (lf 3691405335)) (lf 6241755165) (lf 98966985670684)) (node (node (lf 83418980840614172431630340) (lf 7527046293573482151976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175926223028272) (lf 130854635290686) (lf 175926223028272) (lf 175926223028272)) (lf 8523735119) (lf 109962102554696)) (node (node (lf 417827) (lf 7527091336166825705524) (lf 417827) (lf 417827)) (lf 1679437) (lf 3293461) (lf 8264961079325340647440))) (node (node (node (lf 9597689991) (lf 927825094578389016) (lf 9597689991) (lf 9597689991)) (node (lf 7449403407) (lf 954875279644983372) (lf 7449403407) (lf 7449403407)) (lf 679959) (lf 3408241)) (node (node (lf 5301739535) (lf 1008922871206674460) (lf 5301739535) (lf 5301739535)) (node (lf 532505) (lf 90169483231246) (lf 532505) (lf 532505)) (lf 942183) (lf 927848736225869854)) (node (node (lf 2080563207) (lf 7379535391378320605224) (lf 2080563207) (lf 2080563207)) (node (lf 117111747322053) (lf 6494019616045590200356) (lf 117111747322053) (lf 117111747322053)) (lf 1657385143260282928) (lf 6346364587667236257808)) (node (node (lf 1035927981061849222) (lf 864790092957876276) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 100949364644900102929465414) (lf 3260709) (lf 7822338300747308433424))) (node (node (node (lf 79791760605869320014209030) (lf 900812289282998300) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4362477585) (lf 1071984262045827155) (lf 4362477585) (lf 4362477585)) (lf 729173) (lf 3441023)) (node (node (lf 26939175854089) (lf 7379508364282998194206) (lf 26939175854089) (lf 26939175854089)) (node (lf 1581229) (lf 93469494558756) (lf 1581229) (lf 1581229)) (lf 7315726437) (lf 864790095440904244)) (node (node (lf 118757524684948) (lf 7084360466799689891884) (lf 118757524684948) (lf 118757524684948)) (node (lf 15503843527) (lf 1044931877821808688) (lf 15503843527) (lf 15503843527)) (lf 974965) (lf 79173293146128)) (node (node (lf 7046766601) (lf 7600923349557583544374) (lf 7046766601) (lf 7046766601)) (lf 44535523155985) (lf 3440961) (lf 7084261376612771282968)))) (node (node (node (node (lf 1597575) (lf 7527082313574408159256) (lf 1597575) (lf 1597575)) (node (lf 1053944578930204834) (lf 918836587021303866) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 114912858284177) (lf 3457359)) (node (node (lf 10403029131) (lf 927840484519739420) (lf 10403029131) (lf 10403029131)) (node (lf 7852171315) (lf 81373255860236) (lf 7852171315) (lf 7852171315)) (lf 614427) (lf 878301993096364056)) (node (node (lf 936845489248239752) (lf 7822338308443889827870) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8523341879) (lf 11409457194) (lf 8523341879) (lf 8523341879)) (lf 860201) (lf 900827140743299136)) (node (node (lf 10551960982613777399830) (lf 7527172396562072010796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8560226109437932765320) (lf 3350935) (lf 774698309201002512))) (node (node (node (lf 11074084997) (lf 837753102030815256) (lf 11074084997) (lf 11074084997)) (node (lf 11879686309) (lf 8265096213702441074752) (lf 11879686309) (lf 11879686309)) (lf 102762974726248130400632900) (lf 3440993)) (node (node (lf 112711552868493) (lf 927847081589604380) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107986125593821334) (lf 6494019602851450667020) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 778271) (lf 107215269134364)) (node (node (lf 99516071190661) (lf 774711503340535848) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581233) (lf 13154287684) (lf 1581233) (lf 1581233)) (lf 131407344877774) (lf 112161125810252)) (node (node (lf 1466531) (lf 7084387492795500675124) (lf 1466531) (lf 1466531)) (lf 100344237589254090412032012) (lf 3375389) (lf 7527109330774125920272))) (node (node (node (lf 11208351879) (lf 774706000279355420) (lf 11208351879) (lf 11208351879)) (node (lf 4362477613) (lf 950356287794053132) (lf 4362477613) (lf 4362477613)) (lf 103367511432038938879508502) (lf 3277173)) (node (node (lf 87420906365063) (lf 7822176178857304195102) (lf 87420906365063) (lf 87420906365063)) (node (lf 11585104751532957909018) (lf 130851414065166) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1990885) (lf 774711499381112872)) (node (node (lf 10268893319) (lf 7527136365566029725736) (lf 10268893319) (lf 10268893319)) (node (lf 125908377247941) (lf 8560226089090658467876) (lf 125908377247941) (lf 125908377247941)) (lf 135256239390898) (lf 7526956208386795044880)) (node (node (lf 57727112241189) (lf 900818889976905780) (lf 57727112241189) (lf 57727112241189)) (lf 100949364644899552838074382) (lf 3375405) (lf 954842294296150032))) (node (node (node (lf 92919001325703) (lf 1008898681950502940) (lf 92919001325703) (lf 92919001325703)) (node (lf 864788446778294416) (lf 91268592222216) (lf 864788446778294416) (lf 864788446778294416)) (lf 6510288921) (lf 107214463729699)) (node (node (lf 10035389090457605750792) (lf 810734802801426462) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35738356244535) (lf 114360215797796) (lf 35738356244535) (lf 35738356244535)) (lf 7315693605) (lf 98966986276916)) (node (node (lf 1269787) (lf 7379517379178834346028) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 8781695128555888640080) (lf 40136939708425) (lf 40136939708425)) (lf 8523833451) (lf 7822131135164449013776)) (node (node (lf 97318121824393) (lf 7600959378354602573878) (lf 97318121824393) (lf 97318121824393)) (lf 6510223439) (lf 3547567) (lf 6641584554839210524696)))) (node (node (node (node (lf 1335443) (lf 810731504266543128) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 954865384040333370) (lf 26941055131685) (lf 26941055131685)) (lf 123709085556881) (lf 3391829)) (node (node (lf 11476787339) (lf 918834384642424860) (lf 11476787339) (lf 11476787339)) (node (lf 7852171285) (lf 96766418878476) (lf 7852171285) (lf 7852171285)) (lf 1728667) (lf 927848735823216664)) (node (node (lf 10403094675) (lf 8265096195010743402526) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372703) (lf 114361021104176) (lf 106115691372703) (lf 106115691372703)) (lf 128108541542568) (lf 927848738507571264)) (node (node (lf 105014032031887) (lf 918828890439909420) (lf 105014032031887) (lf 105014032031887)) (lf 1663051) (lf 3326217) (lf 7379508356586416799760))) (node (node (node (lf 13221601413) (lf 7822284261949826400280) (lf 13221601413) (lf 13221601413)) (node (lf 7449485351) (lf 7822338331533634011208) (lf 7449485351) (lf 7449485351)) (lf 118761551708356) (lf 3539297)) (node (node (lf 7527046280383705464964) (lf 918844280247222300) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362526745) (lf 8781442889593360089100) (lf 4362526745) (lf 4362526745)) (lf 1843297) (lf 116561319460892)) (node (node (lf 810731505810817156) (lf 8264952085320225423400) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1614019) (lf 15570141288) (lf 1614019) (lf 1614019)) (lf 16040902862) (lf 113262784921678)) (node (node (lf 6641602578041397330052) (lf 7822257255745224917044) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912724082885) (lf 3522845) (lf 837748703984304144))) (node (node (node (lf 13745036271621) (lf 900806791724777500) (lf 13745036271621) (lf 13745036271621)) (node (lf 532529) (lf 14966620196) (lf 532529) (lf 532529)) (lf 1728711) (lf 3424633)) (node (node (lf 113810124955783) (lf 6862963501421172195358) (lf 113810124955783) (lf 113810124955783)) (node (lf 12550824107) (lf 96766955749396) (lf 12550824107) (lf 12550824107)) (lf 1990887) (lf 878300894926897196)) (node (node (lf 10671546503) (lf 7600959370658021179432) (lf 10671546503) (lf 10671546503)) (node (lf 8412670170696942895236) (lf 8560226090190170095654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1040503) (lf 756683904920027152)) (node (node (lf 57727112241161) (lf 954862085505450036) (lf 57727112241161) (lf 57727112241161)) (lf 8191291231262545068174) (lf 3522869) (lf 837753097467166744))) (node (node (node (lf 110511187370117) (lf 837764092583575580) (lf 110511187370117) (lf 110511187370117)) (node (lf 864788446778294416) (lf 114358336749576) (lf 864788446778294416) (lf 864788446778294416)) (lf 15101272277) (lf 810737552788455440)) (node (node (lf 114908697059469) (lf 819742002056183838) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362592311) (lf 93469628776486) (lf 4362592311) (lf 4362592311)) (lf 15369543845) (lf 1008913531129298998)) (node (node (lf 10671579283) (lf 8264961094718503436332) (lf 10671579283) (lf 10671579283)) (lf 57729796874249) (lf 14093884496544902398014) (lf 6862945479326081286160)) (node (node (lf 128104984289445) (lf 7822347328837284118582) (lf 128104984289445) (lf 128104984289445)) (lf 44535388905489) (lf 3342661) (lf 6641602569237720039448))))) (node (node (node (node (node (lf 1138821) (lf 7600833261072361553944) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 7527136375461634375738) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 53331750363153) (lf 3244363)) (node (node (lf 7379382255801213173892) (lf 954857684640038940) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92487031319405306755432466) (lf 8560036922513145774088) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 14564270233) (lf 900827137522073616)) (node (node (lf 114908697043081) (lf 7379562407478526738462) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341815) (lf 96768432144426) (lf 4228341815) (lf 4228341815)) (lf 15638257831) (lf 927848738104918074)) (node (node (lf 10478164980977407000588) (lf 837764097147093036) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 99135754527527676485861384) (lf 1835200) (lf 6715389541134645952528))) (node (node (node (lf 2483101701) (lf 7822239225953552613400) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 900825487046672448) (lf 59926403964941) (lf 59926403964941)) (lf 696403) (lf 3424599)) (node (node (lf 24740957921293) (lf 900822184887795740) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 9396125708) (lf 1499191) (lf 1499191)) (lf 6510321693) (lf 107213658325020)) (node (node (lf 29139004497941) (lf 6862963506918730334248) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565935583390) (lf 127555295051826) (lf 105565935583390) (lf 105565935583390)) (lf 7315497005) (lf 918844288233209928)) (node (node (lf 8191210140077751713934) (lf 6863008549512073887796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15772278987) (lf 3522833) (lf 810727106220032016))) (node (node (node (lf 1006706695) (lf 7822338305145354944536) (lf 1006706695) (lf 1006706695)) (node (lf 4228210703) (lf 1008916276150272072) (lf 4228210703) (lf 4228210703)) (lf 974937) (lf 3244397)) (node (node (lf 1140973579) (lf 112158642372636) (lf 1140973579) (lf 1140973579)) (node (lf 434217) (lf 1044912086612508684) (lf 434217) (lf 434217)) (lf 1585320401457315920) (lf 878301993499017246)) (node (node (lf 1237015) (lf 8264961092519480180776) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 6494001601647080685604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315726417) (lf 123156242088032)) (node (node (lf 819747502366670982) (lf 7600923348458071916596) (lf 819747502366670982) (lf 819747502366670982)) (lf 114362968260748) (lf 3490079) (lf 864770301748576272))) (node (node (node (lf 79791760533807327459983364) (lf 774711497837576220) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288702993) (lf 1728620) (lf 3288702993) (lf 3288702993)) (lf 1777753) (lf 3359103)) (node (node (lf 1187857) (lf 6715425577628246376478) (lf 1187857) (lf 1187857)) (node (lf 1532077) (lf 130851816718356) (lf 1532077) (lf 1532077)) (lf 1925283) (lf 837768490630152227)) (node (node (lf 10330573011789929414664) (lf 8265096200508301541416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893181639) (lf 8781587021274110623786) (lf 13893181639) (lf 13893181639)) (lf 16577880247) (lf 900799095143366672)) (node (node (lf 3288670217) (lf 837769594705231926) (lf 3288670217) (lf 3288670217)) (lf 44535523156041) (lf 3350935) (lf 83571339657240)))) (node (node (node (node (lf 1138823) (lf 6862999526919656341528) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 7822320309438543102010) (lf 3959775243) (lf 3959775243)) (lf 123709085573325) (lf 3539277)) (node (node (lf 7379454317793767399556) (lf 864790088797028380) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8929061900174174208146) (lf 8560226073697495678984) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 680011) (lf 107212048416784)) (node (node (lf 936828446616682632) (lf 864777998329970718) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8523341883) (lf 114360618450986) (lf 8523341883) (lf 8523341883)) (lf 860263) (lf 954870335869190202)) (node (node (lf 1279072873654419468) (lf 7822284272944942678060) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 114912455598217) (lf 3285391) (lf 7600833256674315042832))) (node (node (node (lf 4630683653) (lf 7527109335172172431384) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 918839885556187200) (lf 59926403915789) (lf 59926403915789)) (lf 1728659) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 102263037575196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855784546461073558) (lf 6493992581253686394892) (lf 855784546461073558) (lf 855784546461073558)) (lf 794719) (lf 107214463729692)) (node (node (lf 99516071190675) (lf 7600833269868454576168) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953575601) (lf 114362363281476) (lf 12953575601) (lf 12953575601)) (lf 1040495) (lf 109964250038344)) (node (node (lf 1351843) (lf 7600878312461798129716) (lf 1351843) (lf 1351843)) (lf 59928820162629) (lf 3375385) (lf 819734305474789392))) (node (node (node (lf 10134560903) (lf 8265096191712208519192) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567661961230) (lf 1008918475173527628) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 974919) (lf 3457393)) (node (node (lf 5301854223) (lf 116556688949276) (lf 5301854223) (lf 5301854223)) (node (lf 335897) (lf 91268994875406) (lf 335897) (lf 335897)) (lf 106994141370981130044981282) (lf 107212987940894)) (node (node (lf 3691241495) (lf 8264979106917989695528) (lf 3691241495) (lf 3691241495)) (node (lf 112713432342661) (lf 7010528450110397169700) (lf 112713432342661) (lf 112713432342661)) (lf 1657385142991847472) (lf 6641512492847125954576)) (node (node (lf 1384489) (lf 7527172400960118521908) (lf 1384489) (lf 1384489)) (lf 100948774286038799349235726) (lf 3309861) (lf 918813497277120528))) (node (node (node (lf 79791760605869320014209028) (lf 918826688060915740) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318390276241) (lf 76974940848136) (lf 97318390276241) (lf 97318390276241)) (lf 5973385241) (lf 3473791)) (node (node (lf 44531361898505) (lf 7527082316872943042590) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482925) (lf 96768029491236) (lf 1482925) (lf 1482925)) (lf 7047258181) (lf 927848737702264884)) (node (node (lf 972861642219094152) (lf 8264952087519248678956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893165191) (lf 8781695110963702595632) (lf 13893165191) (lf 13893165191)) (lf 958569) (lf 6641539514444890226704)) (node (node (lf 97318121824421) (lf 7822284278442500816950) (lf 97318121824421) (lf 97318121824421)) (lf 53331750412361) (lf 3473729) (lf 7822131139562495524888)))) (node (node (node (node (lf 1204363) (lf 7600869289869380583448) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 7822347331036307374138) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 123709085573265) (lf 3490127)) (node (node (lf 11476770955) (lf 954862082686615580) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 90169349013516) (lf 64324987412517) (lf 64324987412517)) (lf 1007643) (lf 878304192119652376)) (node (node (lf 1204243) (lf 918821193858514974) (lf 1204243) (lf 1204243)) (node (lf 69823216672799) (lf 97868346441776) (lf 69823216672799) (lf 69823216672799)) (lf 7047028777) (lf 918839888039215168)) (node (node (lf 10551960982613777399822) (lf 7600959372857044434988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8560262138234951729288) (lf 3514795) (lf 6715425569931664982032))) (node (node (node (lf 13221568645) (lf 7379562404179991855128) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 954868682575216704) (lf 11611185293) (lf 11611185293)) (lf 102762089264516544363790356) (lf 3473761)) (node (node (lf 112711552835717) (lf 954868679756480540) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220062870) (lf 7010528436916257636364) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1843423) (lf 112161125400604)) (node (node (lf 117108257235077) (lf 6862999535715749363752) (lf 117108257235077) (lf 117108257235077)) (node (lf 1597507) (lf 127557308317776) (lf 1597507) (lf 1597507)) (lf 16040935654) (lf 112163273293900)) (node (node (lf 1351717) (lf 7379535397975390371892) (lf 1351717) (lf 1351717)) (lf 100344827885064449117683724) (lf 3391773) (lf 7600896307069098344464))) (node (node (node (lf 13355835527) (lf 810734797835190300) (lf 13355835527) (lf 13355835527)) (node (lf 401453) (lf 116007872856076) (lf 401453) (lf 401453)) (lf 1777863) (lf 3309941)) (node (node (lf 113809185431687) (lf 756691607272882206) (lf 113809185431687) (lf 113809185431687)) (node (lf 11585104751532957843482) (lf 8781587005880947834894) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1876163) (lf 878296496611885096)) (node (node (lf 12282175639) (lf 7600923341861002149928) (lf 12282175639) (lf 12282175639)) (node (lf 8412670172896167502018) (lf 8781695104366632828964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852564565) (lf 7822104113566684741648)) (node (node (lf 3288670247) (lf 918833288486420532) (lf 3288670247) (lf 3288670247)) (lf 114912858300559) (lf 3506477) (lf 756688302966538264))) (node (node (node (lf 84122371432581) (lf 92367432777756) (lf 84122371432581) (lf 84122371432581)) (node (lf 105564995944616) (lf 93467615510536) (lf 105564995944616) (lf 105564995944616)) (lf 729161) (lf 878285499884830736)) (node (node (lf 10035389090457605734408) (lf 6863008537417445982238) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362592315) (lf 127554355527716) (lf 4362592315) (lf 4362592315)) (lf 7852564549) (lf 107214464335924)) (node (node (lf 2080612379) (lf 7527091331768779194412) (lf 2080612379) (lf 2080612379)) (lf 57729796874309) (lf 8523833403) (lf 711647914417700880)) (node (node (lf 128104984289447) (lf 8265042165009354391606) (lf 128104984289447) (lf 128104984289447)) (lf 53331750412305) (lf 3178821) (lf 7379454317788934766616)))) (node (node (node (node (lf 1597587) (lf 6863008534118911098904) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1008908579568877626) (lf 26941055131661) (lf 26941055131661)) (lf 123709085524113) (lf 3424597)) (node (node (lf 13624270987) (lf 927841584031383580) (lf 13624270987) (lf 13624270987)) (node (lf 11363716796102272647188) (lf 97865930522636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1663131) (lf 1008913529116033048)) (node (node (lf 12013707411) (lf 954849990877544478) (lf 12013707411) (lf 12013707411)) (node (lf 105015911309471) (lf 127555160834096) (lf 105015911309471) (lf 105015911309471)) (lf 128108541313192) (lf 954870336271843392)) (node (node (lf 999886538786652302) (lf 927836089694666796) (lf 999886538786652302) (lf 999886538786652302)) (lf 5302231115) (lf 3178765) (lf 7527082309176361648144))) (node (node (node (lf 11074183301) (lf 8265006119719660945432) (lf 11074183301) (lf 11074183301)) (node (lf 7449485327) (lf 7822347338732888768584) (lf 7449485327) (lf 7449485327)) (lf 972894631594852500) (lf 3162467)) (node (node (lf 918828891648401546) (lf 927851479636181020) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 532535) (lf 855760902262603788) (lf 532535) (lf 532535)) (lf 12986944728738600517712) (lf 123158389325852)) (node (node (lf 954846693886673028) (lf 810740300359565352) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630403) (lf 130857453863016) (lf 1630403) (lf 1630403)) (lf 131407344877774) (lf 1008922875703066708)) (node (node (lf 8412526040113757855906) (lf 8264979113515059462196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 112713566560397) (lf 3359007) (lf 7379562399781945344016))) (node (node (node (lf 40133852274697) (lf 918821190502694940) (lf 40133852274697) (lf 40133852274697)) (node (lf 401425) (lf 14161362986) (lf 401425) (lf 401425)) (lf 1728663) (lf 3449251)) (node (node (lf 927820697673220230) (lf 7084324430306089467934) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550758555) (lf 104463537258516) (lf 12550758555) (lf 12550758555)) (lf 1892547) (lf 864785697394393132)) (node (node (lf 12282224791) (lf 7822320299542938452008) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172895966150788) (lf 8781695105466144456742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974903) (lf 774698303697944592)) (node (node (lf 3288670245) (lf 1008905281033994292) (lf 3288670245) (lf 3288670245)) (lf 8781650092566125297806) (lf 3277113) (lf 864774695634042904))) (node (node (node (lf 92919001391241) (lf 864785690750451740) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466419) (lf 127552476479496) (lf 1466419) (lf 1466419)) (lf 14564368585) (lf 878300893047848976)) (node (node (lf 97316511015049) (lf 7084387480700872769566) (lf 97316511015049) (lf 97316511015049)) (node (lf 35738356211743) (lf 96768163708966) (lf 35738356211743) (lf 35738356211743)) (lf 7047274535) (lf 864793393975787578)) (node (node (lf 10671579275) (lf 819749698637578284) (lf 10671579275) (lf 10671579275)) (lf 99135754527527676485877828) (lf 14093884496544365527102) (lf 7084306408210998558736)) (node (node (lf 128104447385737) (lf 8265096208204882935862) (lf 128104447385737) (lf 128104447385737)) (lf 6510223437) (lf 3375433) (lf 6715389545532692463640))))))
set_option maxRecDepth 524288 in
private def p19866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fe4196466386220536259814c8c7305dc604461788e612bc25384c30c6219a433385f0826704ec0998020834f12ec0af8181034d17c6187857c8b7f144c1c245b782f2049c0c4459f8152061a158c3a309410abe09584ab0ab22f1a075c2af08c60ac2015c02b0b0a03aa0a6cb8d032903ae433893301d60534493458982ae05a6240816c829b11cc25784a7098618c43348667095e24d4092c55d022315dc297857a81d7249404888d1126a0c642ae893308e612bc2538c0b0985024625d8bde805724a43f9809111a212d401584b7090a132c4948935060a03ac3bc827d04da1de446880c90a5e2b4c59183d901c103ae2ae83e50a42107420b892b125a24bc1b1839f0a5a185c2c04091805612dc242892502ae24a4600892701221de449a84b30aba0bec2bb826d0afa02be5dd832c812300ac25b84cb0a42105c495851f125e144c49a852d0a762cfa015c9290fe6219c49984af1252307c31c863b0be218cc33285b70c6219a42df84a70da623440bb802b0ef20b14491818b05ca249c17c819701d60cb2015c0e702ee24940ab84af1252307c31a865f0c0618e431d85f10c6619942db86310cd216fc25384730da21b5436b818903160294015816902da01640408481125624c4095812512460b9449382f917aa065c1968451029a03140488253000604442c483e50cc60e042cf8345015d1b5e2578c1f0c6619942db84a702420622369c867097624940ab8c01124e12bc60f86330cca16dc2538bf1024218c433486671862069432b81a102fa1b4c31e85f50b4e1de4062892502ae24a40b4816d00b2121c495840704da03d2369c6d30dae03540108c3380ee05ca618c2f3126a15742bb857c985f055c242816c8fe70b343f94c2d81022e9a615cba30cb501c603b8071004130a60b8816d0066303a613c6650bc51896334862508a92f8624b8be08883120422045f38bea17ca60ec66f1833194430a4925924a306446882bf125230744338c2582ee12d423984a7098618c433485bf18470c4c5bf4c2181522a9a60fc473094e130a60dc4af0abe15dc185857d17ca130a60cc867126a249460d8c19183b16144994c19896611cc25384c30c6219a433383150966157c2be85771832249a60dc925057e24a260ccb8502a60b0c3f94c1785022e2260ac139088112fe2388405097d304e06c8b9298230d1459741bf89f606fa5c2c4bb1709303e25d831d181e01340d24c0f89760c745f5865702fa0082606c471080e13025c2c31b1709302e31886690cce14bc2c04bdd894e2f72604c305096614bc12e832d0bd219a42df8667032a114c2c04c078a5e153a602cbdd029218f40ca85c98bea1722601c41d0995300618f8b84972f0d8c1cf8b9697772eec3334bed97da16fa5f3c039027a005c06045c78b8e2f9c1964bff81b20f725fec42908812fee1a6843c97f317c45e1819697ef10a421e4bf58c7618e25f9c11f05152fc60bc818897732efc2d8408f82ee05245dc8194811b0234002808e97df096c1964bc7884e2f1a5e4c4b317912fb6334863097d712ec18e815f03412f2626186310cd216fc3338bc897d305fc068819e97cf18ec2f8461d979618725f2c63117c719a43334be18966159418b857c97bf0c7c0af8b8497bb11d42614bdb8a5e15fa5ecc25d06592f5e1b3839897ab12d417c817b03292f4e3198b8097a30e1c5e7c61d179b1994300461f8cbe187a5e5c6650cd52f260ca84530af92f1e21c861f0cbe16e40c44bc582ae05b25e1c63b0b8d2f065cd8188977f19942db4bbd80b203d2330c6390c7619825ddc6690bd12ee60c48bb78b7e19a42da4bb582a62e125d8c4b71761195e0bf81a08cab0d3421f42338366025c11982168c8b03ec05c40c38142128205fc0bf000e030a2fdc62f0bf50efe1df84a086d70dac010463f89ba135428e4349867210cc1a445f988fe119227bc33909ee10cc1a545db835e00fc15281c28b57198c2ed45918b22195a267c4cf0c8a198c31f435f867a0d7a2c7c6490ca9162e08c8553035a17dc2fc858b0b1e176c2d58285058604b2321c1af007608dc0de45d380aa072a2e8c6630ba116362c685d28b2b133c2ca86429767141c28e45ad867a010c27e835a8b2316442d64525835e010c27e81c08147149405182168c83163432084ce976311f42654baf8b42038e33485be81c3038400780e28413082410184fb0a35181632886048a4312dc241841f0995147e29084d10a3d2eb625b842908fa11925d5c4b7081e0e8c1ee43e189720f821cdc17f00410e561cd845707292ea6243816e974f121c0b84ba58c662e8e332861c974312ac21b8b9f830e2e7630f865f0b712e6e2db86650c652e661cf83b4840f06bc0d88206972f14b430bc671079a165e2cb8616972b120c2098367150a2e441cc83a70a0214da5c9c4b906ce0e8c20683dc972312dc20983e186ce0f82542c367096e104c1ee453d950a076c54645238a46086229dc53d09b614ea5c7c4b502f615dc0cb8b8d8afa2e2e2e3863b0ce12e260bc82d482e705cc22d816885bf0b7c0508216970f09b420180a901e52e0e25a817717052e160c081a097070bfc5bf4b81895e11a425184c296ff053c0ca4b7d895e102c23a84c696f71294257840108ea12fa04cc095013212825bcc4e709a600fc0e1428d823e0a325bbc0390175) (ReplayFast.packedGroup 6 0x165c3294125824221fc0948c4d131d04464018991181e18c45f1812508a6052c0a4897311be02444c08993095e0442092c8031322303c3188be301c60b0c4b9887f0b7e049446f45bf82ee31140ca436186c616fa0fcc1590041056e0cf8181064501e62c38bb1131e3154328880315c20b0c4b9836114fa01e4041813f1312056c08f81f9056a11645f98c1083f307e42898b3686c3200c0b185871762263c62a82c312e621fc2558a6308de109c290898906c2264c46f855d01222604088866b0cda2e8c62dc59306ea10da092c4af01222604092899298b30e8c1ed4c578a620f42608c98b06b2304262ac803025221fa629c57706120532628c4c1174a10e2627c12117f9313623e8bfc98972fec61dcbc30ce21156297858086c3200c0a48177096a016423d8427095604a41b08989188a2fec2e085c9174610dc21c83750ada11521b0c4271006052425a847b0906264c2ae831917f617042e18ba30b2610dc1b08c3a988b0c644c94c3d89f20d6a61ac5410799306e60d8570983f010c27e81c29837113c1bf4c0f88f60a12606c39f07992e865fb8bfd02760d6a5c7c04106b519a6297857a8ccb14bc18a85808cbf14b41e6465d89f20d5a328c61510fd19260198037087d18be2588c448c5b120461e462b82be303a047c4b5011d162e14a858a8c53109c5d0462782f630d22fac4731835160e1888b8e898f12bc6064347895e307a0cbc4b5032d0a1625784c6835b06b41424287835a0a1a19cc339068d0d2e19c834a8877109c21d43cf89620f3a21cc427087110d62138434898b12bc262457d896615f20cdc4b50335064e25a8192833312d40cc457f896615fa2bdc4b30af50f56259858287a712c41ea43d189620f4a1e6c4b1079906e625883d0835306a40dc45dd8bea1772305c6510c15169632885a48b27197c2c946098cbe1972303c6650c0d17f63328608893319a424c45e18cd217822f3c5e70bf9166e317859a8bbf19242ef44998c561262303c62d0931115631484548b27189c22a43a18c0e0e82001c593000531262ae86638aee05ec33141c589fe06ae0d581c4897f12bc25f4c37829e065625a8194898312bc260492588fe2492601c15303411606259858097e712dc60146578976195a2e9c1b517e513de01784f68aab06c42e945238366148a0e1c1af03850d5e19e835686bb0cf41ae442d885a155216fc1b305bd07060d781c0837b06bc0de41cd83620732109c1b30425132e25b84ca839706c40e541c9836207220e3c1b1038d110e2148442887f10a421f43ab86820eaa1acc33d06b12dde04a8b7686b70cf41ad43dd89720f721b8c33f06e108660d98218842b06cc10a42178366085a1efc4b907bd0f6e25c83da87c712e41f1428f836a0a3a145c1b505150a360da828c834b12ec0d2419f8976067a0d0c4bb0341068e25d81a2863f120c61b41a7863e069a051c1b30145311e0a8816a86d30da42324c45832612541e74c4386ce10541cc4c3187ea30c45bf4c4187460f1a1a8c42906a130fe61385c0987b05b40b8813100e12fa625d8be898770d0c1c94c39873a02941e34c37896e30da5e6c4b70a5a263420984ca973309ac2a7463b814a0f12306c63b0c190e061b18b9907022f343044bcf979e0dfa5eec4af17b9034606880d5004130de20c84ca898712bc2614bb5896e2ed260bc1390b112fee25a814903292f7e255812917e106fe0d781be8ef30bdc19646158ef218525edc5e90659180e32f86028b7b17d42de46678cd212cc333857c979718c43348667179315dc1878b9789662f6a36ac57709660c2c2b2857c8bc7159436a85f11796178a433c4a70aee05e41888bc90892111c0a646d58aee0c2c60b461580561b545ef898102f200ac5cb88df096a30e44c88515090a264c2bb83110aba15f4333866b0cde19a433286510c5a185461b878b04d62e3c0a680c501961124226898d058e25b4433898f095612641ce8a85131201842048bfa986f121425b8521099626241f28417083a26344c5852d06c630da61ccb9711be2f7c4c08179094e30d44c94c37873e0f3261ac4730aee0c445e44b97972e264a5ffc4bb06ce10545ff4c3181b22632611c48110cd2e5e25d8bdf130200ac2ae8c230a2a121426583e5172e1e2c13585f10cce19a4325854f0a5a2634209898908ee01845fd45f18aee12cc2f84b978976121426583e50aee12cc290830f082e10744c4857d131a2e5c4c54c238c2e264221bc427086d185e2ae85770c2d3056054818a98170624602cbbf0bd52f7e3bc8bde98030d8c1c24bfb8bfe16841c280f501ee0d841b180c5015226345d5898a97f318442d04bdf978e0b944b64bc7858e00aa2cfc4ad0b3d2e362558bc696ff0ffc20283f5131626245c9898c9513129c0bb8a83896a3012220c429088124d63c380a912ed24ce12c854e926312d418b8b7e925f12d461145a3977e168a2d3c5f50b4d07565488a8303aa2a22308c6690c2124b601880b8925712cc2ae852f0a9e16045f1864a9253125c2458188924f109c236812b0ab212ac21c492588522fea491c0a907da03ca32ac4290ca9193e01e80b8887b1944327435186a210f2468c2c10055219e2148c148a7b2d640f6853c8fe712ec5da4779859600aa36bc66f0bb319442ec46d5859e200a369c12903111b4625a825b0192)) (q (ReplayFast.packedGroup 6 0x5760ac81a5034605741cd4cb98126037a65bc475098532d60c081a288c3116c230839681af0dbc06b83dc82b305f40ac81a08ca7128c3294cb387d230d61cf81b883f305740fc465f87f60e7c1b1865e87670fec1cf8c350765210e2368477108532c62988a5095c3105c5704caf8a262752655ccab06320c3c47b4cad8a2624aa655c313060e0c544824ca788e6329a654c58117ca1302653c46d08f6213a282c5050a0611925e8c3fb17a116fe25483b90b7e10e2652c5650ccf199c2604ca3868a10da650c55d0abe20a264ec55d0abe280a64cc48d0916053264bc40b0989314e2538347173631f2603c08517a7055c5d3496d92da0e425d2c30d011d199e333863093272e944934145977e2f4a0a0c14500120502283c507039926362ae898b8632312a320c007010d165606485828743097c603405b8c820e82001c59500b6000a4c4cb9b17b924be0bb892f01c618c45ee497397c218c24b6c03706bd237e1a084a080c3018407a487f8b4e03d23c5c4a309811b8612f80c901e91b7e18681968b6300ec0e1444d819616c40dc43818196064a074c17b061a2fea03cc0790b0e121436f86e101d22ec41f28381026204dc43f844d131618544c98c531312321c4c6878b11be054c0b8807502ff008406dc17f01b6067a3c5c44d131601e4074838110fe161c5d8848507ca264c6298989190e263420b878b015202fc28984770aba1854256813912da04840bb8aa5030e0aec2dc89730c12055c2b88171053607fc54b4c878a2611dc2ae84b3073e0d8c29683cd0c263064644866f092215ea498c1771261314e03c8c8701d1113603c80e9070221fc09b81310b0e2ec41f28429090a12dc36f86e1063e2fcc20789890f16263430a89930a261574296844d11be054c0b8807500420e940bf84a0889b11dc1b184b102ee032c1e886130c3232242e4844d03252f3e06282f30349263e0bb8194870301e42c380e9090a2ff2074c98f00f2161c2428c991316264c236855d10fe185464e80e912da15644938ba30cb615c428982bb18a503a60908615131e11b403c8587090a132c1f284a90702237c5e78989068a144c2cb8bd106c601644c68171082e055c3c58973062e03a25e7c17700f2161c24284cb010a148420981710f1626340a380a901962f3a629c98912e6021464143fd829e314a1c0c61500f2054c4c784a90b0e121464b817117d205fc02c80850f16067c4c480a907fa036c23583450702263264fc60d0ce1327664c8c9c985730ac2b84c9d9316263c03c887f0c2a05cc03f808500f61e2c05f898906b202a464dc345154532664c7842700f2161c242831f099626241f2840f08d6263425883631326144c2ae852d19123186309866d18c132263018593070a051c6444c9780f2161c24286df0dc204bc09a887f0042185403a8170992b054c0b64c93809a037a648c3430791323e2da80e30c2218ee31d8192991b248c2a183b88c5303240cb40e9895605dc21b86290c3603a407181969917024c05c4c8980b205c2643cc2312da21fc30a8085174e055c15d8972990b0d9c1ed4c8382ae05c2640c493077131fe3048603183531f60bb818898f7118c0b64c7986c6303263bc0d70041194e329843898df2fb42604c5780fe05ca267c4cf0a51313e03f8170885b0f44076854e85130a242164c3786c6315a5e6c46302e1260660c86369007054c0b8463b88a20f3a184c30902f630da2d9c52d07a206e422885b1892a064a1c3c051040901e62c380790f160e1c204840313120c7c4c543878b0e200c03c878b18ee16c423e8c4f0c76262402f851318f2059c2d98605070e0d0c5fb463b8b0e11f443f8bb100f21e2c18f898b017e02a455580a917ee0e342b78aa48b63263c5e6898918ee21fc401812900f21e2c02f85870a262f444c584ab058625cc63c81670b5e16c42d980e3177e2e8c3028c6f086e0e144c0834306c605e44c68187081e0e8c31d4c79900601e43c5805f18ee144c161897308a2114c0a4838511be17fc0488be3130217c44c94bcd90fe161c03c878b063e120c4c580bf099602a44c98413179a14ec5544c6f900601e43c5887f0122237c0a4817718dd31de23d880298eb3064337858097a30d142548bd1086d31ce065858298bb31743374c71879a30742bd462f86c6032c3178603070931be064819298a705ec6294c6b8aba31aa636cc190b8931ae296857a98d300dc01883ca98cf0d0c1e14c65878600f41ae464f8786024c3274c63807202e2630c3cd18bf124c2bd40bd813202f25f0c0e317c62f844984c5d983206e262ac55d0af518be2e186130c5d31462198570988b15dc5cb4c318a661602608c3a50789264601b835880f301e44c88c11131614841fd89889823264403c880317e60f9422b831f13120fc44c683a317560f6c06280d90a56237c0a489930aba0c642c08671178606625bfc31915112646401899108ea01e45bf8c31018a237c0a4887f181f129c26181770c62038c0c94bcf830e2edc0c94a6397ca130a329cba30c66130a328cc1d07990ece1a28437076616fe3058620824b128c2ac8c5082230f4460e857e80f301e4088841f1312144c20b898d06c6200c23c841d13160494164896d0b2e263c23e8ba117ee264c26884d309f214b429a8b3e8b2f12a41a28bcf086d152e1e6854b0297) (ReplayFast.packedGroup 6 0x10d25c6c46d0ab22e326d7c2cd0fb52e360bb812b1719203615f82c5059a20324a2c2cb057e25124afc51312bd342e18b8d0a9b5b273415d89f29b57273416389589b53270c1638952886b12a41a28513086918862288194876b186c3108be30c160ed42be43698ad20da26d3c0c90632357221ac477086905be0ab816e9753055c36bc0851751093e36b824e990315740bd83110aee2e5c335866d184e18242b8829505a9306e2968c750cbd196e5de883c8c1f100c055860f077118160558527154d10d621a86211746181432d8c1a977b0d1432e4b91972232040628bbc86d70cfc1b5460f81e6169c3074da5858626a261ac52d186a186460c85c90cde064c24b8c5492db104c1b3848312da32025d7c50d19010ee620180ab0a4e0ee2597cbaf01e51976597865d166d112e22586069b471ec462487c69b4332044e14a85818a2a126cfc417176136764da8c491399366e1cf8d4e9abf038c5f18d5e87c310541f04d998a260fec2a74c6d87d6033c0cd8c6d1a2d12661cf86110932365e2258c0c9b2b137c274856b1aa5364e26c84e10a35364626b84df0a351416282851a87c7137c19f84e506820f8a6c7c4d909c206c40d7851b04090ed624983b49b1b055c15b4d8b856e03ac2b3828e86af0d641ab85ad006e13e41054d89873e353c33545518a4e15426c3c55d08a9361608f828e987b144c61e4d838a4e360613380ab157535fe5f186648777028c25043b7876e12241dd4a038576280a2cac55d0b2930f612f892a871b0e3461e426b92d209ac3ea43d787ae12826becd7d103a0b0c4d94d7d85920aec4144d7b859e1ff26bcc45908b60aca6bbc417075531de1cf83e90a6633942c040d381a631da6b5c55d063235aa6bac55d1ac517e625c83670bf10e1e1c3820a9ae70c3c3334387870e021a6b8c31118890ea61b383a89adf2f8c2f84d6d841a0b5a6b5ca830af935a62528cb69acf19240b54d65858a0b344094d638292198a6b0c5131911279e17f82f913cd345e2988c349903120c2098bd684d309a468b464d8c9619345f185fd0afa2eb62458c8086db15a41b68bac9abf2e5c24b8bfa9abb038c5f18197092e2e5a6adc17b05f234ea6acc39f1aaf0d8c6a44d558abe15744f94d53867e10ac2324d2d8a4e1532623c4810262311a63dc45918f50ad60ab82b502e10e660408d311a590d7e1cc839309f20d7a6a8c66b184e0b526a7c4270952181a66dc51319b501be61a814b0a9d01b609c8c56800301b4000806e9a9b15746a5c52d0b02307461a46c782ae313a362c6c50d8e00826a4c55d0aee351e2968c709a8b120c20984ca9a87105c265845708b60f7424f819e994712a46514d418a2a144c3fb4d3f86862d5a60ac4ad18292f462358bd0824b11cc092459788d6165a368c3010da1343e0858d0e8ccb15943324c7d894e31f2665c0351995210e23d8842813b02741094b8582a62e121a8c47f06a134f62bb82fb172d34ae2968cbb0afd179616a85e5184e2f0c3358d2a9a77171c0cb45f9885217e21e6c3ef06c60f3269cc1810976128269bc181033d34d60a9817117d201c2699c39f19e9339e2bb8ce6856b116415a4d3189be135c28e4c9f87d6327a5abc47d17ed0f6e1a084e5067e137c20b83da96970cf41a0841d0785077619e833f09be135c241841f07220e4c041851c83ab2d5c0ea81dd03ca2d2a692c41b1a4934be0428d2c87b714dc1ed43e38a6e0f8a5afc1fb03812d5e5488b5f03a62d5a696c33d067e121c1cb446188c22e9a695c17b1a530c442be8d2788a60652692c33d067e020424383929a4707f468a4d218e6e1cbc1a287448753034c1d483dc87670d8c2568479068a04a421b85970c3618441d94d1f97ba2f9436a4d1d898a2fb40cb4d1b8b9219cc6184a838916125c5414d19861a239268bc2550055085e0d9821709ca008204bc0970425345627d803b0381344e18282f91069344627d81ff006a0702687c20104f9343645088ad0616233a685c31113c134263018c00839701540e3405180a2072a683c051038d0ff62b283fc835701240d54d05860a2542681c09d0a45061e0bb84a7030d340623982848f1711a43c54cff875e256a285c50b0aa933f6187831911b933ee03485e70b3933e62428bf299ef14cc2bf4cf586c60fbc1e74cf38a6233c61fa81b894770ffc1fa8405147533be29583e288e311c41f784c08137047404d802099db11c41424ceb888a11442608bed032933a60af831d034931fe23b851318fd339e1fa852d19ca15ec223844f098226041e64ce58cde19c460c8bf5079a338e22284c099c3120403b813702d5337e23884050ccd33765a18b230a922cfa65ec473050a32f431b495f8a2a257a66dc51510d9336628a802a99af006c00680c0926b24d443d4cd58b4e18f2669c0a901ed318e04c8c6299a32e6c0c54ccf9782130a666c07b15cb01d40104989844a2b922dbc9890b6d332e0fd81bc9993026432880b8998f11b41574cc58072050a0c7c4ad015a06320c2c185091a063a281c5030ad5330e23984c2998312942604cbf894a0ffc2604c99807e010c21f4973829e157c2398317193225cc2614cbd887a153265dc4930799327e1cf852d0772327c2bd4b0384ce2a7232ac47f0ca908ee11d8b028ca300e401e843e873714cc1b1839f0ca20f52068c15901a2))) (q (q (ReplayFast.packedGroup 6 0x308c4e589c50a422ec44e689c307ca105c64389c68cbb264c5c0465b8a5a31d46064625894a31da2d7c2bb13e10ece22c8bcc82a30544097816a865314b445a426f828e09bc1d983290b5e204431285211b9e20dc421883d0a26210449385590aba30aa312c329028e16bc40883b304de05dc41f8473094e130c3198635177e2e8c3048927107a189428985c30aba2102312c925106d170e2b8829d031116be1728329028e0ecc2c388410aba20ac5f984570b0603145d580cf10750ca61378177028e0ca4164898d13990ca6172814704de161c1d98521083a2ec42e18149065204a425581770b5e2e9450645af86321574213847b029212d42d7456d861a27821d9c1470b0e14841d98839106e0fec28988410ada20ec20b8bb10cb515b628983fb073e0d8c2968d590a9620ac29382e700f10ece1378177028e0ecc4c68a2e8767051c13785870a4215b42e1847b029212d431283fb0a260ecc2ae865f05920b9432e489f858627ba32ec1411392271c0948ae087670fec51b83450766197420b8a328c4b051c29085c302920ca41a283fb0a2619741d984170c49170e0bb8a270aba289c6ef8c4a8adb05240a3856d145e312450382c905ca27122b6c5c30b0e15b417281471762105c44f82c9138d227e25a8147029211ec164889f139915b65d884170292051c2b68624917b0b0c4f9462594663124504456d828e052428984b508f60d8c2b682c91b3915b65d883e5189a04ec5ab8343071a0dfc5328b410bfe15b431248b992b2255c44fc55d0cbd170e2c38bb1082e0f940a48521028e289c5108a23019e30d2060c099018109be0a387df029211ec13785870a4210745f988b11762115c45d88b7084e170c452889d85920b9444745c38aba12d40bd83110aee2e5c33686710b262f0c1b1819b0b8622d2137c1470fbe11ec0a484b5116622ec2ae826f0a4222c428983fb0cbe22d420b8bb1177a22da32fc3fb0cbe14b41cf83630c2631c4248859284df09bc3ef43578592223a194ca371892282a17fcc2705ad081e6c9820684df22e46b4863117c635aa0a3c2ff028e09bc44e8329057e22f41ab8cf9090a132c1f28417113e0b144d68c87135d227e15f82c513650dd601384f503510d5e15f82c518ae37044d8414785fe144c44e832904de01fc15f817706ae094c2c3848502e2051c18085c686af315c0908c2300fe0dcc44f858719f212141ab84cb07ca0b940c889e7064a29ec58c8b2905de09941ba897b0b2e25da45ec26f0652227e36384850b0d09be44e8177058a0b341378c09103909be137863911390c9e02c838484df0b9415f82cd10520bfc194889d0b0e144c1808177032209741968d3b0bd217ac0628bd5177e051c45e826f064e202c44f8dcd08b22fcc42448bd85de2c844058527109210745f98b1d08ae0fc46e348a382ee34f42bb85830cd619cc61385f31b61227e5958b1903ee0ada44ec2ff065222f42c38cf9090a1b1c26583e5082e0afc451889d190e227a45ecdaf05ca36bc1668d130fba1f9c69e86730be621dc17787d890ef09941964875845e2c823fdc4fd06b9188650189de86530bfc1b981910596147c15f86211292144c18283291655188617f86210ff60dcc28f81570a26161c24284cb02e2042c58f82e704d11fee17f83730a3e1fec1658621032221d42898b2b10ee055c1924877858a0dcc28f858719f21214265817107ca105c0858107163e2a9459e822d0c2a0bbc49b8939127e356449d487585f23412438c12117e11fee165862105fe1fe443a8cf9090a132c43b83e5082e21bc64388708ff312f42c347e185f20c1445740b5816a37223ebc03f0379188617f83730b0e147c16682cb0ff6350418287d702ee37a4297825d0ce22cfc4958bc30a760f941fd819709961fe40628dd485ff1f842c384850a42132c20b862100fe1b1c17f817702e2051c45e855d060a06542e486730b020afc29689f4917b0afc4fc42ff8fc2161c24286210d8e132c20b83e50a4233e446188bd117e0bfc436c0cf1a9918862c387e1090a132c20b83e50a4233e44368177059625844ae895b0aba0c1429685810cde19c460c8bc30c423032436c2cb10d90bfe17f830511450116243813700892fb65f6834693cf0c144f347e18b0e148416687e102ee30244224de99b0e1fea5eacbe301c62f5441a8305172e125c0ca4de793722e4c4dd4187821a0484052818697a702045e94de58632065a4f5c2bb13d52556163895498b702940c64c47988e00822e1c0c5175516be6af8bfb0b5e186c2e18c5b02cd378e01c813e8c3318642e481929bc309bc0864ddf8632289a6eec2c313d5376e1638946947f10141fa8a3e9bb3106c1a683c49baf0cb4602818a9bab115c5d54dd380f6374609a81729b9f10745d84dcd895a02b40c54b2f965e065a2f2c17b0bc9372e20380f686ab0d542214dc9874610441e34dc7975621326e2c0c5032d36d62988db49b870b0c4504d5b814e062a64cc0cb1ab50d4e32880ba808b0d4c3248651193201122e3c5c7032931e61f38c789b6f18c46db814c80e70d3423f836b00e60e4a6e0c12118a536fe13680cb1a7536f624086c69b77103c2654db9883e2ec26dbc48d098536d62a7814b07a135de20e8d76991f032c1cf8c8f031536ce0bb86d09b630cb411c82d69b5f0b146d7443587f6) (ReplayFast.packedGroup 6 0x5c20dac1b5036203aa277c4ef12b90f3e1cf8923079d0d361a683c28f8b02145d340198a2a2e62009c0130032037a1ebc0cd1b690986134807904c2099c3bf437186e22bba1c4c22716990dc658382231539014e1c4805306e106760ce83d68f73121436347a381f6067a3c8c0d919d106fe0fe81be889b0fe42264235846a332a3bac1531a6d1dae29980cd18ba15ea31cc61117c63034227857a85c3157433040b785c21e8c3c886390f8a02dc5c287750b0a1f4c3ea84730f7219c45fa895b0ed50b8631c87c505c202da3dcc319185503a618680e9187e31823abc2f3172d02de3e687d50f720c3c5e480b70ce21f443ab448d891a19c45e447d197ea2f743b547cd8fa618e42c287c48f230b243ab44578aee0c2c1408d510da902de3dc8c490faa15dc5cb866b184e1dac63087910c721f143ea85770b0a1f4c239855d094e199c1fa87d10c721f143ea85770b0a1f4c239855d094e199c62587cd07ca0e8c1e383c3014a18e43e287d50aee2e5c3358bbf0b0a1f4c239855d094e199c62587cd07ca05e40c68121016e054c0b68457090e3164567835c98c305e46b64c4b8c721f142c283ff0fa5312631c87c50b0a1f4c3dc87750ed6219c3ea4c2b9b0e1f523d5cbdd1afe18c231cc6390c622f8c3ea87818aba170231cc7810c72330c3e947818c721f4c253876a8c731f543c087750c721daa3c0c781057e1eaa3e4c40f07bd1e06615848501221ee43ea84cb05f60f941658781180e1f2461ac25d195930862428c21132530ae166875698432a3c0d04c1184ba1de2604c9f50c61298e2398a631a792fee18288b917b52b3e26884d30a6d0ebe27c835c849b0ebc1bc8338847f2b34578824715d908f608480be847708f4591823b15a908f611e823f049a2bfa11ecad3047a2b3a5fcca950b222a7a5f9c0b9012a067a044c00f000e02220d6c55303592f5615584cc97a3307467b4bcd80820f125dec15302e234d45d2c10102fa067a5aec31d02be300c0be8a8f1b1611642aa82b309ba0a3a1b5c15501aa067a022c081090e0d3432a841b008a0e4c098836b016230425aac3eb1a9508de11b8d148b2304642198553025a16442ad4b2b8022005c06f465b87d6196a0c1c11d03052ca629689f49633128c25284a711892b860bb8d1c93e326bc66a80f293d727ac4f844cd8ba216ac0d584cd035919862398513097e19842b84a8f82e205b40268033013510be217842902852a0e2ae8577061e337a53dc4e9001a0a3c0a18c7b056504de24081371acd299600380de88f31124228838482c711e42288163070928b66808be51a7927d63088be307a927c657781e915ed27ae0ef81e3163d279e57d8ad908662bca24cc61101c6126228ccb93018a09b428c49af894a100426240af815e34f24d6c39f07da03340dc892397f2248a30cc11d02791706181845482b7054c0ad899287ab0f440dc844f18bd0f4e06c8d42833306640cb845108a6125424b83d3183a0f520c9c39f07da032c25680a902ee064c30c85c10b8a17f42d28c8c9327054c0d2495d86f60ce203ec157174e01f4315495b894e130a4aac0bf1841254e1828d5c9287250c18882f91465250e50483051431113630880e3089924ee1f58d1688d711ac651493988ee322249bc3eb190d10b61fc842c926710a4664439b87ce0e6a45fc17b17c6038c2bb8d2890870c6429788be8a3303cc0528518829f053c4214619819618640dc48df880e33b245fc6311173038c5f1857f0b02125c693435586aa070a436c581089e34aa20ac319082912365fa8bc3196e12345fd48438aca0532410c8110dbf0aec410465f858a0b3440e441595060524239855d1abe36da1d4c4150751109621588de850b102c14243cb87920f2c1d1842487bf0e8c1ef45b3819616ca31dc31908a916be21c89c0889b032c226455184ce154228cc3a3081a0f1a226c44d08a20f4221cc17b08711266065863a8873032436f43b5951e2d540e98b5c85ff0bfc335426f985610e20cdc26f033633e42c3419b84de051c25a87f90b5e126423b819b145a28ac24284cb084e28bc1f284170aba28a41b1852d1ac231820cdc26f0b0e121424c84cb07ca105c45f84ad02ee051c28c8d5508ee16bc2898843117201fc32f8c87146227b462b8345029e0c5c0908ca30c360ed407180a5015a066c03c80c51bc1197e51b8a330cbe315a421c843190e0b044f64843858227ca28cc4990b5e09bc0a38587090a132c36383e5082e14642898c871462320c5e2805902422f4228cca3712b228cc5e285190cbf0d8c0908596886b156421a44998b5e09bc0a384b50b0e121429084cb144e28845128417144622c40bb849913d2053c18b8c6c893312a436389530a2a36a436389530a5a0f9424c864b1265126624c857705ca28122d7c7f904de051c32f884313d621b4421814704de1fe432f85af1762105c5d883e50902308c6d68c87057627b245cc477096a250c0a788b88b5f1fe4421814704de16bc32f486d9086051c2c385211762289c51089e907ca105c18b886d1445210e0a3826f0ff2197c24086c71086255212cc2591255210e0a3826f0ff2197c24086c71086161c5d8841707ca24dc1638c8712ad24de1378481028e1b1c6118daa917f09bc0a388bb190e22d2421c26f09021b1c0a38c230b0e14846d4465f8902)) (q (ReplayFast.packedGroup 6 0x3be10d802303c9026607d81e480470004113802704360264011802901de047408d8a9714e6041464582431599046e077811d044e08840fd8243023503be113822115de29e40f880ef04862bfa04cc0010442078404c84ff03550266000822103c202640d5c1ab004e074c000822704362a5c56680fb0381074e0008221004e090c279821b0a4e0ce42f3859d03a607862b78b2483a7073c08e804700d2039c0e0c33504f106ae0f7856f1609047608e8a7503de29ca08ec1f503f62baa077c21b15de2a74569803501dd02660e78001044e0884013821b0486091412080990236151c08e81fb152e2bc4082832f04f104765698b2307b22c7208dc21b14e629e45378a710076024a04cc0490a4e13bc2fb85e70ba216740d582c300d5000604c8b0d09e600041b9802715da086c08d811d037e2fba08ec02715da026458684f300020dcc08d821b12ca245c58a8c090b61046e08e82a5005e2b6a04cc02715da086c27e809914ee34445af8b110a922c1a04ccb15004e2bb410d85250236009c5768043043613f40e182910a4a073c00083730092026456d802502ca01ac2cc81b705422c220dbc11917a902660138aed043613f42ed4001804e2bb4000809903fa2fba08ec2a515b62c5408e83488133000404c8a77004e2bb410d8525161a00a43f18b1109f606fc68a81c1153600fc1d88adb162a13dc08ecb1508660a842c58b088003026453b802715da086c4b28b07122e00ec00082370a4a06f45888b0d054a0dec0f58adb02e605943fb40018436009c5768b151842073c10d802715da259448b803b162a026453b8adb004a000458685ad0ff610c41aa829105422c2408c8165025a16a45ea811b95fa07cc5274001804a073c10d802715da259448b803b162a10cc08d85e70b3a05942c5800116120dec1508b1109f616c208dc0250436009c5768965122e00ec58a84f106920dec58884fb03860a4415081650b222c2204cc02701322bb2077c0f91915026610d8b151a22293a044c105011202e2013c22b044a2c1c1178a9b004e29dc082803114c2299c016c21b013202e2013c225045e2a6c1158b0709ea06dc10d802701de30fc0f0811b005a2b6c01c81d3161e0de408e80bf01720e941e141d38072042405c8017028604f40d6c48117ed046e0db81e101de30fc0138225045e2a6c1158b0709ea086c14883750b9617342e785df0b1e17ec1268b0f021206b42778b1103a62b6c01c82a3168a2c2408d81e503ee2bf415582d1065609e20f2c33504f9074e27b8b14835b086c0d4c3ad017d047607380fb02122b44587804719f60932077c22503a603bc08e81651311047610d822b044a08bc54d81d301de00f40138b0709ea0a640d485cb0b9a163c58a811b8b5605840f282a31612154c11e8431027e005c08b811d023602e40d682870f460a9c15482d316160cbc190423d8aa6156a0f2c161027a045c08f8b09058606b20e9c1cf03ca074c5888afd09f22eca077c225045e2a6c01e802704562c1c27a821b01de0a640d485cf0b3608f4032429985362d12077c0e7007a02fc64583c115a203bc587423d808e2b44049c0930c8900b60f0829906ea173c2cd85fb024201640b98165005a08941178a9b04562c1c27a821b168a08f4599803d06b600060358001008e039c6458ad086b708941178a9b043613d41158b07005a0a640b281e106ea173c2fd8b45047a2ccc01e87f50b3604841b9835b07822c3c1be8b1103ee0ebc57e8c4d0092206c203806486b708941178a9b007a0d6c27c856f185508f612684f7161e0eb411e4c3f96662bca5a2cb15044a2d12533ca5f044a299a599cb33044a2c324c4c98915b530ae588822516792d7e01a8b5e8fc715bc58a47558ade2cc23a5c755015602b43a547558eaa029c3f14c218bb6302627d8a4e97df293c58a4b99968a15bc59e421f843e2a6c10e8a96843f08a410f8aec949f15bc5884a158436259405f891692cb25941168227160d2596589821f1641245e54e8aa704422a6a39bc8c70e6b0cac39a8917033636cc3e747358e6a0b344244735918e2e6452783470c7a17cc39a87cf17de0b144eb82f714291cd65cc8a4f068e18cc5df84a70e6e1cd416289d712ca054c5f48dd318ae04840978189004205d41b54ba59ba600825ccc7370e6a12142658b99174a25940bfc1531ba61f140b8816d084601d4097817e92cb0b2c4b24ba5858a275a5ccc48509961cdc39a8bbc942b0b9450a45c5894e05e40538cd109890f562e486730b8a3064065852d07a901761b181108007017400145bf8b7e11aa5a6c4ab02520be404741f983f21192370cda70b421b82086c27300fe04324aec36307e60f42088c5330221248e604878a8ed70fdc299876b0b02122c67243ef88e60fbc2be8cf50c223064318866f0982122c5cb457d88e6157424984890ccd11c60bb85c7065a114c2f485eb17c62efc494857c879b11c429986310c222f8c62f83cc886f04a421b47d5998635bc31845bf8c36184463c4495892a16fa3e9c32b0b0d1f461cf876a8c5303246f246198aee17c4187866b184e31821f6c15317d22e94038413382ee02a41f68c8e81630c04314407380be372a022c34f093e106c32a8dd9008a047430c80b100e604ca1a7c49f08360d3c05983c487b30f6429d47cd82a630821c5c4650716) (q (ReplayFast.packedGroup 6 0x1aa435583230a5e069406880c501b23384442888707ea248a05ec6650a5e19bc60c82bd0fb21dd406280d9110a0fd41e881b9088a124c2448ca480d7059c03580bd0b0a01e407d81cf0f0e0f4c4bc83f1033225fa0e7c0fb036e25fa01cc403007106a629580c50f9101ae05e806b0352059c46d41a98b0a066a084cbe30b8101ae05e81090b0a01e40e7858500f20afc03541678b0a059a035c48509960f942c2807901f60dcc46d897f035225e4162840f12d602fc4bb8935184625ec0358c9a821302f42c28079059a04220e7c2bf0f0d02f605e888b039e161403c86150f720b144b88c23134612ac3ca848503a623940488987178a05e460881211815074e6d98078839f161403c82cd1015072e1b183f10a5a32ec62a41c98aee17920d5c513167d02f605e81ab0392161424287b900f2132c0158cd906060f9412c41c98b0a01e412e8133058a200417287fc835707240d5874d036e03ea0e4c58500f2121407d84cb07ca06620e0c55d037f05dc31485c90ce617020dbc409033106ae2c2807883330c0c61a4007800e070a0c9c25b0ef1012602489ae82cf0afc03c416587ca1b820a5c36307ce09742988d99029630320aec8bf17b5046e1fc81a8823315342b98575099d045e5f186110a5a0fe443640fb8b0a03ec08c848500f2045c0ae8165023618546a284cb180e0f940b382bf035225e20b3c3050f0e1e3c2ae8d1b1705046e08d815c82cb0574290875f063e220c03c830508060474442841304f206aa0aec1650a42066418f815d1105059630a8085180e01e45d3815302c9045e07d8119022e064c0a38166822f03ec03c8d450f2a045c4cf4193863e26740c98078835709b458e4193890a351429084cb07ca222c3ca899f0197032c136819308a20f3a0d4c3050239066642a8bb50eea024444582f3018a21ec2b2831f11062d546a2888482cf020403c84851906059615f88da82bb21f46a2875f090a132c1f2888b110a15742bb87d0828f054c61641059a92112c33540fb9336161403c811901f6260c09982bf04da09a44ba87b90f1903ee08289951336161408c80fb0aba066c4708bb50eea0f4c17980c516aa265a07dc99501f62202082c58500f204642428cf909961e34207826d020904ce17d80ae825b09b419682f30f99047629683d501960662082c105132d046e0a380788233046405e880481f70eb403c878d017e03ea08cc58500f202f46a28521100e1d3408bc26d0209042615f87fe820b14ec13c8531164503ee054826d01df09e454e40bd8b0a0b3403c409984fa09a454e4093858621ea044c177131901ae017899102e501a61f9862e80cf12ac369406581ce255201cc177019200e2024cb9b1829011e58081e315d5010e5dc8166807713742b4828f056500e612f80a9165d00be0208358805b07240e581c709be00140ae4027895a04ca012c25b004714cc4d64001804e00041138025152e0884577821b004603ec566833515f6090c575802d0ade2bda016c1f704ed008e0138001044e009454b802315e600f452e8a5b005900960118001044e088410d802516362a8c59a8d230ea900960008221043613f402185250bb6070c0e78291054200bc5928add162e04642b78b1f03fe07cc53c8aff02ca00940db80490b3216a4035812d06e610c43fd402f8436149411381fd007200ec0178aa50ade2aaa01dcb370ade2cea01cc21b0a4a07bc0fe84fd16be010c0e182a10522073c2ed854715c62c9c53f8b0102ca00940db80490b320194204806a805f04241e080be805300f41df80bc804700bc02c8001004e00ec011817300520d0c56c816515f6279c221829d103100a61a189e715b2059422182e5041a20ca011c023004e00ec57b8001005e086c1108aef044e2a5c01c8093159a011c01481e503ee090c5754029805213cc073810915ea0de412685e70b3a019c1678068807700bc0148059004613cc00082270442086c0448b1f154a00ec5a080990bb60a9426a8643039e07bc58080ef164e0a54155810502822f9c09e8431075a045c1a584cd0bed04165808b2705562d0414a80590686118415a89ab06f22cdc08480b9002e06b40a140ef823e0a346c2813d05b20ecc6c64099968200a402c834315c605cc0b2829d0866026459382a10886206204cc4f30b210226017802909e600041138221043613ec2ed8089122e2a540df816505220a845fc8aaa8113086c27d85db005213cc68a85b103fa0a441508add164a2c5c0b28590805f008c00082270442086c044802f14f229bc6918a7e805f086c6888b1f154a08d40828b41054a0a84571802f164d02260138a73004e008c57b821b000208845778227152e080408281e48047009c000808900460ddc1bd8227152e086c1108aef01320702044c02306f60dcc00082270442086c2b78b2515022aac0fd8035011100be219802f09e6086c2c581a906950266082810914f9008e000822103c2008c0008099044e086c0778643054a07942868343020a04241ca81730ade2ba4540816503da1fda077c0ef15420cbc13b40ef848209241238a991552142c5494099804614341a18001044e009c10d8a97013203bc11f832f04ea04140848a7315ea0e540f68cfe81df0eb400080270436008c1138a9701322b3407780e7020a29cc014804709de179c2ce81ed00d1) (ReplayFast.packedGroup 6 0x24410141ab849a0264031871102ca018c389852d09ca137c29a8153097612146a984e90ad6132c0ee81ab178907760a98485003600540cf80df0202200a0d5c1dd0e0636440d542198c2619b40e541dd8a420c7c3408b7704322aa204cc24d0976018c0b284e909be11cc14381dd170a054c14682350e06121c6a986b1094e1c4c2b5831d0132069434080c507ee13045948630851b2e14031828c846b018c0ee8b8502ca1ac45c2823483bb018c0f981dd051b157438941dd80c607cc0b281dd0e061ac411ac4a7079a1c4a0eec1f300c60a3434b81dd046a1c3a0eec47303ba194a146c23500c61c3c2ac82eb0dd50a1e12681f300c6059438087130d6215741a3863117c609de29983030b0109d631884c0849b093403186c905c6161a126c165001a139400f801b09be00542c286cb057e0b2c16686c50d861a4c3dc86cf01ca14fc33d8533019a2b52122c0cf15a908f625b8424823b0fe408e419782ee065a11cc3f907a908de0558ac484331ac4054870483bb04a43584193819e3792031c1650326018c1fa81dd041318c468041dd97c608fc360406382ca064c2398179094e0fd426086310c662f8c5df823f00c61a8c253833d03ba06243a281210885077625386d280c707740b280630326129c23983f5098218c45f1823f0d1e171417686e483f7121c19e833f07220e4c0428d3083bb018c00d801503ba121c692808105da0e6466b810d100603920eec1650326129c23983f5098218c45f1823f0e5e064c0b284a705a611cc1fa84c10a260d8c6c886310c6e10f430884e509be14d4272801b043214c42a783d104722da20c9c1dd032507d62968ae683bb1614031419383ba1afc0b28749032615dc2968c6b0e8219b433784811846180c60c843d0de6178c16386fd0db61b1c34681e1180e1caa0c9c6bf00c605943a4857718d619ac5d1892703250776031869f0592064e17586f281771574333857d09461dac05b4099890e1b1c1cc408b8be63042031c08b047a022c0318165032608dc0fa817901321a34258868f041215dc69e8d890d11026604c826d02661d2204cc1f502f211b415784ab059a09b4104813309060774351800d003609b410480bb0266055c0fd86f701521f14177809883bb09b409984b7049a09140ee424d82f21a6c34a80a905ea375a0fac67903ea0fe413686c105f6045c296864b0032153c353850d1a5d08de0318237016e09b40998744846f022c11ac47f067a2fda101c2bf0df907ee3a482090e69064e045806302ca0cf40fd8203068e129c3198bbf17e204840c9847f087d064e0c980b684070fd451686c083f7018c25181fb14c61b020fdc4a314c61a3c0c9c3470c7a17cc0c9408b8116161a0fac2cd0d2107ae19e8b5683bb07ec36782f91b7e066c347408b80c6139426f8535096e36440b28341085612840ba81dd0aee34f4296808b0cd606ac258833d16962d5c0fa872683bb12dc1a0842b094205d4397851308ee05941f886c11b220cf4006834100362d5c3a281dd055e1bdc17780b900d60f240f584231a422b020eec33d16963484598408b9a7a19bc21e8c190cda180c296855d09620b34045836307e2144c0f08b7514da19dc264893881170bec343826d015d018e03182350d09018e0b282030e421c942ae8577046e018c1cc8cf90e2a1c641b183e7073e351a031c16504061c8439282370db2003427284df09ae005434c81dd0a3a14d428a852d0e2a022c0318a90840705941fa82030e4a09262ae82478aee11cc6b9424582a63652120c55d073508fe2bb8c6a846f08dc0b284e509be08fc1b98d910a7214c459f423f846a1a1438a823d83ba161a11bc2350d0a059419e833f0a1a144c38a81dd01061c841cb839508fe106c38f871909460e7c6738724846b05941fc87250aee14b462a867117ea08d46808720846b0594392852d0aee315433686030cde306421e81e10e2a19ac27284df0a6a039c258800d00361ad40bc82090e3202ec1cf80a9095a29643034209867a0d0420c83c283c30fe423b851306c60782101c4a70d6907fe1558b5a83fb31bc4c741fb82f605e435241f7977e2fc20fac39f1a9e1ca20f8c57719ed05960b2869d03e20b3438e416583f61cf40f881f70d9a07d439d848503361a2c641805902ca132a0fbc6b903ea1cec24281fd0df607dc39c873d03e21c7404887071a7a19ac5df84ab10e22f120fbc1fd0df607c438e8c1703ed07f60fa873b096e12140a982a71b2907ee37d81f1057e1c720fac1f10e3a1ae41a3863117c607d43838d3d0e7907de16286ee83eb1ae40f986cd03ea0b9437741f5867a2e3462987390242120421f41f38976060421241f185c61c1c2c2873b0d72129c39e81ef8aba1f520f6c531146507ae05680a70f9d079620585c480b70d8c1b2805a83c310b46004169828600145324139827205a20e9c577172e2f9466141cd8406141c10540fb839a082205ec88b00d602f403c80fb1111073e18a887b01220c3c43e40fb81f60b8c43e40fb8a5e2f24337867118322fd407d887b19d21e44062888507ea33cc1e8848919c503ee5e4867117ea0b0c3ec815301f6059e15d8878817b0c0c0358889017a057c048887d179219c45fa82cd0fb203ec162887881f7308c4438c2d094612fc44040bd90f602f415e87d8817b21ec05e832b02a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd465384c287c70bdc1878a36879f0c1c630433993ba0ce442841a383460f3a15ac50d0a26145446082b510e50f6e20585a10c62237c28c88c0879f0f3c45641dd857e22da0d1c3cf0e1a1c2425381a300660f6c48181dd14160f8c26286310c7a18dc5f185f3087a287412e83030a5e115443b857f0a9e15342b085630aea13b426743e782a6195c5d241dd87b6240c387870b094e11cc1f184c10c6218dc3088be3087a07744f1807d141e287428981cb0742285c3c880b687c7102c20283f5016e283c6098a1687b7129c61289e307aa2872067c0cf186d0f562978319117218c426284bf0816283c5e980b6879f0b8c3fc437982ee28dc18c852f117218c44ad8449088e30ec0ca42b5881a0ad218dc4051959068e0d1831b06f222b21ddc2cd116d0de604888cf06f2218a18dc31b07760f3c1668a0a879f068c04883bb06360b3423a890d0292303c0cd80c9016d0f3629983f513e90eee18d81a305d60eec048813e878306240ba8bea87770b8c50e8b7f12050e5617282c510310c6e0d1883310a2024429787ef063222e4318895b0892111c61d898e8347068c18d82c3059a27ba18dc827057e20f213ac2b91141068e0d189e3115a20cc5ee863117c607763328a1c83470eec0d1839510a1068e01984bd194e09d418d818103460774062839d07460f34464852d07ea0f044fa8c190c6219bc260848b18d50f360628bdd0c6218443d589fd078314b467842758636060425e8ca70fca129c0d181dd018a0e8c425852d07ea27d413a43bb8776214450088cf125e247a1ddc3bb07821eac5bf88fa878322844b988628777209c4b987ee8723029c0c2413f859226f2084cbcb16f902ee23980ba806704245098a4d0066292c58c81ee821304fc0848a2a827f04fc48a8b8501220eec423413f8066292c239813f016e0e443188da7149904fe526855d0066292c239810914560e443188be307822454048813f13f6292418a8c30878329341dfc55d0c750eee16189fa876705dc314439389220e4a019c585006628aa1d8c52f04ba2fea084c8c50066292c52683470aba0424318439b82f61b42019c39b057e00cc4fd43af833602da1cdc2cd108d00ce1958033122a12142658a4d07ca066c05b811b149235140cc8a3c80671cc43998033145612140ab87cd05e6293426583e5033209744958a3d0a2a1f144b14033890a320c3158033185d0e6621c80b6872f01fc4014395858628021c9c48f18e10d960488364847f0aec4a441f1862207c2082c23f073e04120b5c48502a605aa1c8cb1909850e26214865101810df6175800710f10de620a87e4803b12c46cd400b801600740a1435b8256249c5ce818e843b00440028142812f2e7c4934007866a0b8c17682eb012e001c1ad4097812e000410e85b109f62e6217fc1b50f220034068411f9b160adc08f8c7a84530fec1a283b6843b0004114821d164108a60008b12843b087457c4007800e025c0ecc2ff03b22be41148aa685ff2bbc43a8a9c806300c40f38bf2845f05e4112421384260274050c0a1033d08962ae8577041a0c3c17f85f0822b04541e48420842b05d424b87571805001e10a821309a6001a0edc1db045e0e220edcaaf044a2ad20e8c30f062a269a00bc42f0941002600b8009017106f645f85b4806b00d40de41ab8a6a06aa023c04703b6074457b4377881632f21bac53b159e25b21b9c0cd12750dc6325854c86cb05640af81a5032600ec2aa41fd83fa0c3c183894883fb250418a89508223033408841bb83fa24c20b4cb2b02d1043e00282730376073201bc49f0166104406c83c5006e043a06fcccd02e501360a98d371a720e9406f804d10050bd617a893c85bf0b7c1dd435b92ca245a189c35b060e0c4c47f435b8ada23e2113c35b06ca2d3c1138ab086cb08bc1128ab686b72afc5a9822316c90d665ab8b8f18990d565ef8bbf0bd630421a5c001154e2c4c1118af88693322c0028cb886830c7c458433f89f22fda19cc4a70b6d0cbe18680388643129c26342f5928e0a044a7424b84960b5a0fbc1f70bd50b6620783a318ca3102168ccfd1a32261a167c38f1321081610281df005508ae110822b15590ace1598198857b1cdc51742b5890e02145eb42b388060fec3ce42af8b1a191a10fc21f06e10aa61a28ac280c7099c03142a384ba097c34242a1861a123214cc46f086d0a361f1800c85130f6c006428787f216ca137c46d04dd09de133860e849b0fac6ac406f87d601ba122c4030aa108f62b38288846b0c1468542038af630744ae41fd976e30520fac4a703f907a620089f083cf00c464541e3903a04a444c41d9845608b454b41d783ae14f40f481e7150d075e0eb81db03b22a320efc1df03a2075c0ed8b5083bf07d40ef81e316b107d65a381e91691077625d84a108be06820d5ccdd0356150c2a28b3c83572c842a08b1e8327057c6c54165894e2b8209fc31b01b232d2072c263065902660a1802102aa18b200dc55d002b064c5c58276801b139426f8535001a06440b2801b002a0394298824480c7029c079400d8356018c0ee86970d62026438881eb0e1e04a4006801f027e059438984e509be14d40fa41dd83ba02640d582030dfa0b0c34f4203812209320eec24d030208f20d5c24d0976054c0d581dd090a02446ca41dd849a06ac5c280990e42) (ReplayFast.packedGroup 6 0x1484265895f0a3e105c29d81e9167d06a60cd8db3016d06865fd81a91a75061e5f18781057e280206ac05d0b0d00de045805d146e157401b8485030e02dc06a8033007224340d08455016a19bc5128c191a8a0dcc51841a185e60c3c5da8a0a830f121467c85210066132c5128417126e28c201bc05d146e15740458a35006e11cc65f863117c60de44868bc908aa282c17987f281ab0c7c2658a2507ca103c28980d71461022e06a818701160e54419408b90a234f40458672830f0b3406ac05d107a227c06a805d146e157441e809103ba243206ac05d1416061c02e8a0b02f220f451b855d1ac6243406a8033095a068405b8403020a28c45e483e304be19bc05a892b0b4a28942868375172104162bb84b3020906861e985211462093451240d580ba20f451b855d1ac624340d080b707c602d406a41a187a610742908a3103d214ec51283f11671061e02e883d084a28d20bec53107f203340dc8c3901e5035618f8a248167102410c860308f6017c1b0405d81aa02cc02e8863170a22b40be80330b0a23340fa88ce80bb0b8c06a88ad01aa1614466817d00660ffc2528473098218c45f1805c82cb145412c40d585c605940be8033095a02cc06a8585030e286c50e80b7015e18cc5df863117c600cc05484ad042a062a0c3c0b30b0a286c50e817d00660ffc0a9852f08e6157465f8ca90c620bcc30881a5018a036449d8a1681ab02cc0b2817d0066061c05b81a10b0a100c0a9861701aa27fc18586d50cde10f4297825f003232b44b387c5148506862c28403015205e452980af0c6618f45df85a70b3e04840b9805904be03da0c3c1a102fa00cc0c381f583ea2f220c3c5850aee0c3c0c38bc8834305f401980b30b0a059452983ff08e632fc31886110342280411282ed134508c626a851a83432f4c6748791148a03146998a5080ef01dc6e84127977e049a0b2c0b30b0a05940be8033095a06844818a1b07fe13143188be107aa278a0d0c58502fa00cc0d0891d082a07d63388bf508e632fa0d0c1650b0a219c18885771ae2061e3358c2718c206820b2ca1d02ca02dc0be8033065e247a0b2c91f016616140be803314a60c341ff84ad085a13140b2847317a618cc31a80c503ea29145df86030a2611e40938059134605cc1388186844b02b4293820d04ae08c42ea85d70bc218345d683ce8407149c0354039863200e20f4c52f196102ce2c280b2827f19ac33786071832365a067c0a903d102ce17180b310660bac09f40b382fa00cc06784a505d6089444b88cf0c4e080c059422587e62f743188be30671049e0bc8dcc819f286c1758a53019e0c3c093420390c6157410180b70802091a101c17d00661e44464830f0c49079660a81419ade16d2093c84f119a05044ed82b9024e27fc18e8ade83bb05dc4c5417d8b0a0eb401b817d05c6286a0bec58502f9068e684821882fb0eb401b817d03430bb44d0417d875a00dc4668179044a294a08ac185021f168c07b410d8a5a080a080c51301af0d8c12f83d681ab097c3a0873f17920c3c3388bc30872247403e8a43081232b2067c84f1aea247205dc911016b102461e40b384ea1f9202ecd71119d00de01981a3006e017445081dd119e017445082d31a1a02cc06787e502a602ec16080d710e6031406c87c5016902ee467805d11421b54337843d05a6343406787e50aee02dc20583a101760ad4464405d819e1f9405988cf0aee017445b82fb179219c45f18bf501aa02dc080814711810406202819881ab102c1ed828511921114088405d8166033c3f288cf0d761af403e805d118202dc202830f1879033e46780cf021202da067cdc307760176059815f119e15dc35d86bd063a33a43c880d103420314464834f061e0fd402e88c08167233c43180d50202033c05980b6819f22fc31882850892111c33140b397a623042028bd311820c44622866f183232b406782570165040643182a10fc9035e160887304e601fc08983e5083610442be88c11aae232206ac863119e0ff445040b591820fbc46440b3919202d44434037806e1fe2057c4a7192d018605382631bad00de01981a3015e129c1cc8153006e02dc30b87450e86102c0f28473068e268c31986350c7a2efc30486030b4e02cc18e8beb00fa05640d28a45018a2a3c2898459064e0adc4ee805507ce25a4135806081670d1c31a86030c1218cc5df8473094e280416089690f8a2914289832705d2277201bc15302f2129c25e8be90166035c5008473006e13043198bbf058225a403f8c5702420aec4ee810f025e10ac06a8c5b021900de1f283f5006e2942059c31d17d62f4c0598ce90f220bfc24f8101020603f461980410229035e0a984a708e62f243388bf509820f9401b8147147d00de5f483a301b2035c146819f07ba0f7c0be80370a1214dc217c4e700410e6630b891f068e18c40718399085a185c1a386350c0618243198bbf08e6129c5e98a450a26101419382eb13b90c9e0bc8bf10b860484227832702e510b6216891f14022fb4184442d894e219c2fa88fa81670c745f582ff093e30cc0598bcc88571d143a18020884305e46ad40af83461084057842597ba18f42f9863117c630445e48a36815f20f442883e304ba02ba210c1a307e62f743188be305d60ce65e48338882b2f2448f43f3894e12f44288bc90ce2)) (q (ReplayFast.packedGroup 6 0x121416289c102f20bdc2658dd707ca02a44eb831f1b7632bc4ea80d713b104060418101020a0b343ac410583d201ac00d8013014e12ac166822510690406177865e81cf0b3441a408384ba020c16282e501cd03ce16687f081cf024447a40838106039c17282e7065a17bc2d2806b01060b1424288f50f4e1dd405384cb018a03ca073c2f3176a06a2041c2bf059a20a202bc5c1177607da029c46d0a263144131402587f2040200dc32b0106308c00d82c500a6009402b819b017700dc3cc4057804a014c162801b0106308c073812d02f2015c290879f095a2ec46a283e5020a1e8202bc0530106308c162802500ae2ec41f2813b07a602ea09dc0831846009402982c517620f9400d80e7025a05e409d84ad020a06644e8413b8332273a096c47d0f3226e42908d9f136e24dc4dd40e7984633e45d8831f07ca02ee0cc879c804b014c2ae81bf0049013618281a0804b039c02982c50036020c611826d026623a45d880bb137202a40268d45004a26ea026c153184611f421484b7136e013428980db06a6096455240bb883206dc4db4053858a020c611832b00a6066c3d38db300a70b140418c2311ea020c61182c500a6148400d89c102f20c7c37a86f70f4e275c60a8c050259014e0418c2300360b144e088f5058a020c61189d5195e014c3d38cf91b3e027e39b814b13b1014e0418bb107ca308c16286f70dea054c0bc847d04da04b42f485eb0bde200c3e6816d0bc22efc2d2843d00b20bcc09089290a9e092c07a404d88462ec200dc083184611f421484b7009a014c11e8157013e157405d801b0a420d441b482c50cfa19fc3b784eb124a05dc3cf80e10f42104c1d38c8504ba14ac5fd40e1860a30c432d867108a22f0c0ca401b8176027c041804d18460cac162805703361e7400d87a101c20acc3cf40e188fa12dc20783a3078e0b9c499401b858a020c61180bb009a027c02b81770035015e23e876f11da33e46cf805711dd02ee04f855d037e0b1413680e7013e020c0268c2301c223bc201813b0596234c042852f060602ec5d7892a8277020c611804d058a027c07088ef0806066447640e1984624940db88ec819714b42a7864b0c222f8c0e5409f809a020c611832b013e0b143d3819b11e9027e6d9804d0106308c16288f480a7020c611832b00a6066c12d8db300a5015e49b88f080a7020c611826b009b020c23e8429096e07cc0a9818101222ed43ba813709422ec40ce809f00a635dc02683aa80a710a426d84e709c615ac232805700a6311a041c2cd010502c6289840901ae2862041c083189a048405880cb01c20bbc09f40e181c2032c058855d0106313409d81eb08fa069c1e9852117422ec426c81ab01a2094c1798133105e20c460d882c834f038406580b108fa2fdc1a18c4d0242069c03582650e9604cc0c2882f0ea216ec29384030c160eda0d3c2ef010504fe0358265027e04cc3f540e1924a032c0588dcf060609740998751016a20b2058cc4d0242032c41a80e10e6e12b405840e18106032c41a8c4d0242373c3ac82ef05ee0382065c2e501070b3414c81a7058a08ac3f48815103a05dc2ae82cb0fea032c041881d060a170400a8671102e2f0c6e28b9481971fa43a78d450196205a0d3c2cd05321484162874f04da069c40781330cbd069e11582c5102a12b414c85210e9e10a425b818109420e7440681a7018a09dc150c2e700d50a6616682c5102608ac40a83fb03322072116c84502962132115c22b1b9e0b14166874e84570c7c11540f387ca03ca115c65f036e35920edc1db045a08aa0f3c2ed06f903e607c81e6850b12ac14c427580ba22da0bfc39702fd007e00f8a7a84e32e145ae405b8676016a032c3ad00c906c6243838a81970fac065419d89720672016c1b1005909ae15f82c511cd098e28984770705096e15f82c50f2d096619f850484ab307c5ab424d877a2d5a123c121189908960bc82f71bad0856136815c84030fc45b34051807601420d5cb57082e107c20e8359071a134426981aa83ef0c0c5ec40f787d203dc65941e382a62fa425d818103c60dac250842f075503de4c084c481cb102407b40e180d6038460280e483eb0fb4265415d860a05720f4c25b04aa1e520f1c0d90ee906e63d287ad0bc61eea0d4c30105fa23f20c3c059100505a624b859e827f0c14238406180c201aa08bc3f90a5a045c1b8411588ba2eaa070c39100d5037609581e281ab103c62040bb8ede23c44d688ee8143148c68180a0816f0aac58b40b183ee3042045c0db01ba008201bc55d0602228a011c39f07d612b429784b302f22f242bb813e8027022c02e803701aa121401180b101c202dc13680bb02b603140098dbb00662e1c0c385a08027121425b81531b2a01740ad853b03d2004c5918a6b04f605b40b484cb02fe1f34026832281c302c405d8945090a0e5a05dc2bf11f502c60bb819b016e0afc05885c90ce61e04500402381160354242803700ba055c0d481b9016e008c05d8dbb0066100c054826d100605b402c8121022902ee05b8157090a247c18180bb058a0b2c209836711e6235436b8135010a36ec1af4023835206e405b826d02ae121429d81e900460244591827b180e05c41008b3f0a26283c0998a44804702dc136891f01c2246418180bb07f2008c066803308322b5a0dcc4850f72) (q (ReplayFast.packedGroup 6 0x180424c8bbf09122fc2054cda70b69014e0658a328097066c3d4400d801a161402982ed12dd0036006801500f2014c4e588eb139a12cc02583d30a42271c4e1847b0aba14b41b1851307e20864301853b02c629a42c9404b802a273402589c9025212ac2ae82e7136a05e40a08188811700546d2404b802a1e6c2ae808b136a05e402581e51389012e00a804b138e02cc49289c2811700540488da480b712ac2138ba30c0e0a141ce8c9080a70b24006404b88fa36ea00fc3a30699006e16189e0801b0034029808b00360bb4471401b970a054c054805d0956006c18e81b5003e01f417689a512de26642ae804a803702a40a98b850c423274259805d08da12ac21380b1137e1bc40e889b10be205e42bb866b0cda309c5d186070c12006c16b82d5041e0a0c160893d0f8a274c28980b50ae21e94156855718ae164c090846b00b502c649382bb0c3635bc4f240a982a6120409b80a9063a320c0da862b05da1b8a01bc9a5130a05e401b40a98902054c5c280a913be26fc0e889b1179205e42bb866b184e0b5405881b9016a274c16087c5127902a664e8153170a280c05d80a90bc627dc3e28dda81532e1405440bb815215dc5e4830f0cd619b4613860901ae2e22054c2bb13c9022e006858680a70034404801505da20fa006c00d00a5020e289847708121574086821906c6018430180ed070901be4f68d4513d1008e2ae852d00460d8c1c9400d8b0a01ac00a800d11d6243c2ae82e711fe05e42bb830f0be219ac3368bbf184e2e8c30482d5124e243406b89070a421dcc00a8c15124a2422011c55d0966144c10c83631271003603582e7005e0034009855d0b0a0054011806f061e2f243358ba3124e271c1e98d45010501be2558015136a01bc025c12b0ab2144c1374023890a132c00a804b061e2f24011866b1746249c4e28cf90832020e3cd80b51385012e00a89b5124e0aec30f89e10432012a006c06b05ce00bc2c280bb090a132c1f28585002a0034025806f02f20c3c5e481650cd62efc0418d451b76288462684ad024206341e980a90f7d020e5118c0712ad01be5048d451409012e24284cb07ca00540258cf90a4228140118a20809714bc153801500de05e42bb830f1792008c335866f184e176421e801b00961efc18f87c080970594297825f019a04441d0811704a2012c2888529055e0712037c7b1140a097c066831f180e281c4a5851500dd00360a98137090a132c1f280e7001a0f4c06d8c4d0262020c1878165195a02d4151877f0d062b94401408387a6054c38086ff0f62022c04180b4801b0034504871b061e2ef405a87c281cf144c23b821906c6180c0c383848177054c24284b70646365405d87cc80af0c3c596402f8b0a121400a89cd141a05e4017801300ae12ac09589270c4616f40c682c712b21ee460387c7144e00940548a331b760af2017c585002a28340bc84850996054c25b8429026e039c0798a271a8a0da46dc8c070a7628cc3e3827b12b200bc298825f0a2a2dba079c0150e4a1c8c24280f3177a1f1a079c0150e4a1c8c0a9848504be00945198dbb01b60af462684ad01520484098818d0042022c2dd836f033e10f424f8cef1b31039e50687250e4627340a9815b064627cc1ec8159060e0a04145808b03da2dc2070c0910b0a015a065c025144d014e00a80530b0a1fb2029c585002a2044420855d019620ac2bb830f0be219ac3368c27174618245c48927107a035c41b8d451b720c7c41d87531072033402940d788ee144c14a85708197005404888208177005437f86f90bc61bb2058cc4f05820bd202bc0151b59014e5e8893a809b003406c828c806f25f44b78457130900be19f851c803715e410882d6802b1f4c195802f0336014c01782cb009a0c1400d80b1059a15740bb80370b82097429780150ea21df433786710f6e10f45e18197018a015c3d981991b320f943da80cb07bd013617280b1005e014c16280bb01620b14029855d005e05dc18282cd0e9e01343cf80e10f420b2c3bd85c104ba14bc3378671087a2f0c6cc81970f3a031402b404d81620b14029802f02ee0b9c035826517f6013429687a0816300bc0e0805280af02145ca4033895612b4019405380ae006c00980b1005e1ef417c8b4d05961d643c1848504ba0afc3d784ab02ee0cb42e385eb0bda11442298bbf0c12180c0c4812102de2ea402c80530f95032e56782d88163015c16282e50f4d015e6d9802f805e157402b409f87e2018628980ca805f006c0308013016212142908cf909960f9420b8737005e244c48d851306c6165c0908c57178a235c16088fc805f0a2424284cb0a4200bc396839707da258464182c113f100be00d852119f200bc16280130e6e121426584170a260d1404f83970a3e0bbc1018b72805f2644017816a813f33e404f40b181e6018405880d70e6e0f4c290801b00260d5411640d787a6148400d8013083a14ec1aa8845109a0fc42988b388163197c17280e681070bcc4c9406181060b1425b832b0202121412e80d704f201ac03087bd0eee1e9c0a982f7041a084c5b08a5f06462f145b18c63054a076a030c0d700d60cac13c81010036004c2558083016205e417b8060816312144828153042602c450a40d7858a035c17787a681630c7c6dd80b11421035e041810104ba0bbc00d80130956) (ReplayFast.packedGroup 6 0x2f8c4a985fd172e031424584930f920ee4454412d802a04b4099832b0336005409d813f858a226209dc2e700d6046e1628265060a00543b0811b17f60cb444a852b0bd217ac5f189530bfa2e5c062848b09261f241dc8892825b00540968133858a215a096c32b033600541d88127915e0e6c3b64117802a223410a8760822302fc30240f3802a044417280f2822300543f387dd05f6005469e86730be621dc16287d905de1f6a086c279043d04162018527046d03f607e82e505de01ac16680150fce1f74080c265026503f6166801501e70b143ed40ef86221ec2076c4851005003e007864081cf12ec0fc40e1917a210206bc86f059622ca065c8b31162090445a40ad815a229205dc329117500f601e82f7060622ba058c8a50fbe35d445d40ad841a01e2054c8c7068a230a04bc7e1007b229418788ba806f028c1e183c7007a0d7426982328037005400d8179006d023e0af82128117066c47f407d80022d0a01bc015003600dc3358bbf031e377202dc4b3002a006c2bb803702f200cc33540378aee1b5463589ec806704a42558bbf18b6016a013c015107212b400a8839105602b4293855d0aee327c41d83d30fda35c4093866a803f2814504826700c100762bb801d0cd607c2004c0091bc5005e2428c94801b005c0068015003e001c4e6821b000e0bc400a855d004e02440ee88ea804f001c045401f8592005e00b80070019005e2c38585003e003400b803700fa00cc009819b02ee005404e808f017627141338527004e305420189c70b761694305843d19a608a41228059175e270a047c09d02ee04ac04b407d833605dc00a809d00fa02ec4e282670a4e009c60a8403138e16ec2d2860b087a334c1db824500b214341bd8da080fb027410d80bf04aa0bc454b8aab06960a5c16e8a9e806f00dc0bb80130956005407680bb014e02a40c540379b9e086c23e84b7002a24cc01b80a704ce03ba01bc0d50f8624943df84770a260fc410c83630c0634fc1bf4017803e003400a8037090a01f4265801307ca032c00b88eb121204ac2368559015a0d6c2938494802f003400f8037019602c40a98be9090a132c25b821b05e21dd40c0816d020603f40478b79007e35dc00b40b1843602fc04e84850996086c17887f30eea0b6c13c80b1033a297c52a822114ad027600a809c8197121426583e5002a0c7c6dd806f19f212146dd801509960f9418f8089014e02c610d82f10fe61dd416d853b04f214bc1a48ac9157a088455c409d814e02b43e0407d890a086c00a842917620f9403e8cf90512367c6dc806f02a604dc5fe813103c60bc203ec21b04aa005403e80bf013a23ac3b98909014e149c565829b1565027610d80bf04aa09e4047c21b05e21fcc16d821e80fb12145d883e50436005418f8dbb00fa01ba044c7c300461efa03ec42905e2093469c406f9216008c4834037843600543f6881105e2024436f401f801a007c01b800d002a001c51c40658a4e019201bc585002a210400a89cd002a066c3e3848504ce05dc6638a37014e12dc10d802f926603ba00fc01f13be00542c289cc803f003400f8015147224844298b85143e05e40a987490e8e086c01b805d095604ac3108559124e0c7403e802f0c4606940ac803b1af2291c2ee85bd013a09fc147829f031a135411185130a362daa01bc01f10a6005451c89210e8e1d242408a03005f054c614401f8b0a00544208015121e0384017400d801a007c044803700de16144ef406f8592007a01bc00d003e022401b404b8916023a01cc319029205dc047848b0aba053201bc01f002a0b244e6401f8072007c006804b134a25bc40482e3130a00dc6b881570cd62e8c493805d090216543c98c4f178d012e17680398b0e007e006858500d6007c058801500960a8401c80bb00de2e341d740bb83361e6a037c06f02ee00540cd87b10f8235c42bb8311095a19ac61382d51ae219ac5df829317e101be0bb801519f21ec42ae8d710aee0c44335866d184e182416a80d7124a1efa01cc177002a00e407689b51392157445f84ab18e616d40c589c7182a029406a89c4807312140bb8015007226d42ae88bf18e616d44e38c151b76271201cc0cb0aba00e407980e68073055c03780bb06da00541a884130bf207ec2b380390e2e281c2758583074e2a12073c177002a28840738a0481e7005423b8513190200e450340cb890a032c6dd855d002a28244a188bf0392196406b89251445032e2ae8177002a08e42968c7307020a1c2268449183219642da866f124a31ac50289290a260a742b840bb82ee005450480e7145101be00a802718e6281a025c015102202c4025819b0ea5012e2ae801505ce20ac1888c73117e072441d86591a8a035c41b401f816205dc00a801f13520c5c0cd879b03762f840a789c50b6a122c0c5811d014a03544e3401f81da02c400a82e70336007c02585e30f61007e11a80150196047400f80bb00dd03b65c6801281cf06f460a40bb82ee005405d401f802a039c4f489ed0832007a073c0150bc6249450240cb88ee144c64082bb13c102ee2f181bb140d02c600a8841002a27340cd87c705ce2834058832f057902c624284cb07ca00540bb8cc7146e0c7c51384770a2600545068429096e064422081ad02420d0c0588a330562035404a8182816305dc1b1837f0bfe)))) (q (q (ReplayFast.packedGroup 6 0x144c21a8c8104ea216c3248c4d02a6036c0988021058e01d443540198eca22cc20188bb017622d42118639010a192c00c886a803b161400b84bd001a22ec2428dbb063e132c45a88b107ca008a00bc4850b0a006c00e8015002e01fc0408cf90336147c66d82ef09960a24134806b07ca042c20b8b6d0072149c02583ec802f007400a84850b0a006c17282ef184601ac00f81530062132c0128017007a0b2c3ae40178036054c0188585010a01ec03a801708460a9409780db042e043201ec01504fa360c06b4025890a00546dd831f007a00943b6403d863e12146dd84cb07ca005401e88ab0046229a012c01511960094461403d863e12146dd84cb07ca054c0188101002a0bec69e866b002e2e8c090805307920d0c01e88c100c22322029c4851b76054c24f83a51926067a01ec46d087615bc495401f8202161400d803d017e014c26583e5059e007a029c0150eda1d8c0ae875a803f005400f886510be21642ae80ab0a4e0bec565864d0ade091200fc015012e007c0998d450e6e233c05480ab0a4e2b0a01ec1010b0a00f2014cc69096e0e8c06a83c301f202e404a8115005100f600a8dbb063e132c1f28039003e1d9c3b680610ed100e6432886100c2217200fc015012e04cc4578c99119500762428585003600740cd801f0d661ad40fa885a803f006c040807f090a1614177861509960a241f2810b020e105c00f83ed035e06cc10f401f80de243a00ec585003600743b282e505de308c03c8275003e22cc05f80ab0a4e013c6c082cf04fa2b0c04283451161007e45288bb0aee1d942428dbb003e31ac45a401f8cde10f460c866d0c0636ec18f80bb116a0784458401d890a161400d805905ca0bbc6118079002600740a9803109960f9400f809d00721f0434286830a4e05fc02f403980f212ac1f2801f013a054c2428267002e048402980390e461c9401e82bc80a701e437f8701140e00f60bf852704fa360201cc179031a16d42dd8be30b4a31145e780f0803f12146dd831f003e02243e3401f863e12146dd8053063e12146dd855d0c32007a00ec06900f200743e380650579007603c809d1846004c01c80ef0f8200f43b98c450a4e007433587c30bfa35141148036807302fc03c809d1846004c2558059160609f4042803880d3308c00984ab08da109c03c805900d100e60538267007223fc50281770812043c0514039814e099c21085b50b7622fc2d280e5007101a624284cb1b760c7c1f2807d0f8e28344878a27146612d4289806906c6108422989390b7101f6044806f0186007a02fc2610275013e4598079020a1d92025c717002a1ada01ec7b1002a1d8a01cc907002a217201bc7bf002a1d9a019c2df043d00be3248429011a021c1c3804f04b100760bd801c803703f42c2801b117600bc01981630fbe227445d88a50aee02c442d83d30a4200f40654033883a33e43ef82c90586223c44d82e505de02c442d83d30a42023c45a80bb116202b429d8200804f004c626812100722834186804b01d1006e0138585005e03f425e800d05ca0bbc03c8033006e0f4c03c852100360af45138a330a4e144c1fd839f06c605ac2a5401b87a601e400d808f00bd006e02d8013189a048400d40378116066c0a7403380f2148420e8dcf006e004c01983d300fa28345138a330a7608341f8816b16cd01f66e7801300660f4c02fc52f0a7601f2019c08b02f2066c48784b30aee00cc3358bc8804f161401780fd097a017c1e980ed107614840068841106e0b9417782190a2611dc1f88363105601e43018d49004e0dfc1ce841d18cd017e2c2802f01fa12f400682e505de017c03540a38282062a02fc4b700be12140938cf902a205cc0b88313054a04d422f815501820c94051405f83361fb2017c0fd0b0a053401780ed0fbe0b2444780fd0b0a053402f88b30eca0bbc088807880bf017c0a680fd0b0a00bc07687df05920bbc447405f829a03f42c2802f01da1f7c45d83410eca01e4133805f0166056a0a6c4bd001a161407e82e5029a1ec4177814b0f8d0536017858501fa05320a0c185095605020a6c2ef00f203b408e8013029a0586420822f1055047617784b708fa313449982a504f20762017c02f0b0a03f408e888f05920aec3ef81271135047601784bd001900be08e816101fa1614017885b05ca02c208ec0fd0b0a00bc3ef80fd0b0a0b941778164805f161407e811d005e1dcc17281491b4500be1778585023a03f403c8267014e12dc0b7801308fa00ba0b7c16108620536094800984f2002208ec58501fa12dc17282ef00f205944208753105604740a684ab095a004c41c847d126603520b2c079096e12140a8817302e2320c09a82a508be0554192831318c6028e05182268013099c0538add00122a7208ec165023905ae29781ec823b1fb408e883a81df1f1c077877282cb20ac18887ec82c7121426583e50a42105c45880231169056e20788b480b704a402d801a829f08bc487414d8ea61fb4061c1bd0841028e05180c3042d052e11780788283091c009413b84fa2aea096c2c50ec1049e2428c8282030054132826d0ebd017e204805f04f22a2a07ec0fd090a200c00a812d05ca0bbc035812710ca040442c41278656066c172832b002a025c177806b024e04ce132801502ba2fec19687630a5614b42f485eb1156) (ReplayFast.packedGroup 6 0x1041e2853b147600cc0ea83b50a62145c52040298006054c0b88481003205cc3eb8027028e147c0098b85094e00c41798037005200aa01bc0390286004401b4039800a00de0e380468063054c0b98171090214bc0058b850ba6051c28f804d180605640d2802d01a2127c66280d9020601041e2853b147600c40ea8022804f000c0a3851f0032004c5c280271a0e00d40ef820503fa00a4019c23f127d00a612b822f06362532013c003028e147c00c801302e61f5c198802d000e0812011c94104922522010c7890f0e178c3ca40138006004c1488033003f054c18e81a5170a05640c98055036a2fac2c4813701360cf40d640138006054c18e81a5018a05640da8beb170a129c00c819300aa004c00f8589026e026c19b8675006e1bda00fc4a70006006402e8b810c662efc00f81210781007e0a9831d034a2e140ac8657036a05b46bc828f09d2037c1384013801e2e143d381ef0f31003e18e8159036a2e140a98147001e004c0108365007605c40b9803f04e635e41058231051d000e25e858705c6008c164801f004600645ee8633177e129c00189c108420bb44b8400397ba18dc21e8633177e18c45f1840b0052000c2978bc90dd21b9c01e40038052102c5ee8637087a18c45f181230a5e097c5e483a10dd21b9c287851118aa00dc02285750ae6031c00180268053102c5ee8637087a18f42d38633177e129c21080a704ce018c01480c5019a14bc4db8d2d1bcd007e0118bdd0c622f8c00f801905c600e201ecc5502d2011201cc79917921e9a011c2e3004500de1a38637087a18f42d3863117c6102c12f8063019e0112011c039006e20d4011801f068e18c45f1855d0ea2010c01e4045874214bc12f85110a1e046462a4043892e19a201ec3470c662efc2538049031220bc090803d0caa20b201cc037004605e400f84a7097a00e4024861710920d1c3198635177e2fc40c58121014a19541e588450686101c14e8c7e807b0a741704039803e129c0f78758806f008c019c65d00b900be09584a7028a2fc2011c019103a185c407401f8ff20064011801f05c635f41648032803f0b8c01180191afa0064011804d094e12bc01b80d91942007c2f88179061e15dc3358cdf005e2ffc1b383a907c2126c1ce849f074e181c0cf8537084e116c23184e10a0201740738649188500de00c8023094e00e400f85e3006e2092011c019012233a43c880c5007a14ec5ee86310c22010c16489d90a620fd40118b3907a2275c20d836313a9010e5ee863117c60f345e482c9137500f63c8853b19d203140268beb0f22006401e84a7103a1a84426853107ea11cc26086310c6618445d1893b07a2249c424836300ba0114422403d8a5e024418e800705da015c4004039901e205c01bc3f5049100ce5ee863117c600dc68f8032806f2f244d340338cca2702018c52f062a07fc5b8402f9026211441185e31059009e5bd8cd5004d00a61908cd500e5009e2008cd2804b026409e4023894a03da010c31d05fd007e650852f103e11cc18a8ca907ea0ffc2028831105e304c416401d874610345c9864f1881006e2898469094e263c675845306fe10cc33040098012161a00cc00905d6161a000c21b0001005e4218b808003084c000401397d20134038400f863a01dc17f400980120b34004801701e5002600c80170b0a006c02c80090fbe216c23d88bb001e0f4c29088b5003a22c2007c0090b0a005c3ef83570b0a002400b801b096e0bbc007847d17ee313449982a5002624941c7804e802709e4017400f8012161445d82e5114a15dc17780790eca157400b801b04ea003c00988b3017e013c05585270952104c64f88b480271614004801b0eca0b94177807904ce22ec45285770aba106400f80bb116a15ec3378c190b4a05f2007c27500f21d9400788b1125a020c45a80d51166264405585270551002625e800d0032005c2c2801b096e002401082e505de01e40118521004a004c214847d189a373c5d882a506b20e2408584d30065009629083d300f200940478027141a28245028257013d009e1e9853b02d604a4290822f1466289c1f885bf041a28bc20e8b66804b016c07040238b0a006448782e511fe0bbc0a540218b0a006c02c87ed07a61484420883b106e11dc00ec51307e2068a004c00905de161408e807880131614177807905ca00243e3822f0f61002600e82ef002604a42c28079002e002200ec0170b0a0b94177816100f1006600c82cd0032005400b83b10fcd006600b858500321f7c44e80b0803316140cd8585097a0034177807905ca05dc00b801b00b200740a48019004d00760bb8753108220ac05388bf0b6a028a00cc46f00ce04a402140178032006c00b801d002a04fc24284cb002a008416286af0ec21ab41f6885680430b1400a82cb10d202140db8890803b008400c8015002e16140cd801d05ce01ac05f812d0236181439b401d8b0a066c00e4021802e00642c28cf9002a12146dd831f0996008401b83e50eda008c3b4402184da005416288951132027c18f8890803f103c014401d8032005c1628015022e226200cc0170b0a12f400c800d02c622ea00cc0170b0a006c25e800d0eca0074459801905ce01e405f804f0156149c6c18acb1a1e15bc5634019917622942bb88b3111e1ad43598485099600646a288b108ee)) (q (ReplayFast.packedGroup 5 0xc42a82e310fa222c0098627094601742ae8d750b061f640648dbd0ebd000e00082ed05c60b44009800b000623944c38a89068e202c3188dbd01c610e43ca40038026000400584a705da0b8c16881d311ba330c54486311002369c6de87888003006c18e815f00060b8c17681a5018a003c008800110fa1f64084875e800314bc12b80170ec600041bb401784ae14bc1068bc9061e093a008c2ed000e02f2007c013180e003c0018011081610143b340118036005c02e84a300060b8c00882490d61004600b805d0f1618c45f1801b063a05640af8657002606d400182e301be006409081250021006e00182ed000e222a00bc15f0272007a009c01303ce0bb40038bc680270bb400c8013000e005a009c3310016120464185890262055c00c82e300a2004a00bc02b058e35ea009c157023e03aa008cbc91119002e02e800b00320b8c23484a7098618cc5d1863117c6038c002892700220ecc2d7401191d22f2447a400b85c6017400580110032005c32e89c08023002c02e8005094e24143b8801911d2156415d82c905c223dc3f58bd31201002e02e8019001600445c088670c6218cc31a802f0f4e038c5df8603061226cc5e989d5080a05e4186801b18f900460058005002223d43bb812b0576049447e840517a6244a008c00b0026001401080110edd008600282ed17a632ac622866b1746249c11788d8802700142538a8311da0046493861d1791002e0058b8110ce18cc06e8bbf18f9002e25381ef000a00bc47a40058ff2000e198800302a600140d280c50016094c0088059004a169431b83468023000c60181750025002e00181530cae056400587c5000a0064008812102da12046c7805d01be0bb4003812b0db900460018c0302ea0042009c00302a6129c0b8817308ce0484667400b80160ccc00c80050026000c5c28153094e008c02c8d0700420012011c17102e62e9c24085d30a3e08740e381d70816097c01180b715fd002e009800302a612ec601849d0032009c0058335000e0bb4015803513d5002e005851e804f0064001815302b205c40b98ba70902147c0a18cc5007e0cd40ec89eb05da00aa012c40b01e900860018b8502a602bc205825f0c7a21fc0628aff0476090c0508b068023129c5e080ae801718fc28181b0800b000c5c2801300320014176800700421e12002c003009a054c5f480190026002c3e2807f04e6315c1038005039a00fc07d84d105da070a002c00500220092005c2ed0006054c013800b01fe0ccc0d2400b804e0064009800302e61f5c014833302e6054c0b884810016051c28f804d180605640d2802d01a2127c66280d90206) (q (ReplayFast.packedGroup 3 0x5403c8001001611cc4ad863117c60efc4bf400b984a000e001800b10aa073c445400b91160c64001c0110026000443d88d10026000443d800f0fb2157c2398167001601fc0098c5704e6222c35586a900ee01b40978003094614bc65483e507ea044c0698884801f003c009c7f9002301ac444400b80d62224239875f0016220c2008cc10c622f8c0088079000221ec332888a8017002c008c06b0fa5002e0088881003a002a008c06b111201e4000887b0ebe0b0c3ec888b12e621545c2887d061602d2007c0010125002e44588850ebe0334299806b11120fdc4fa82088007017403c8015110d000600382ed0002) (ReplayFast.packedGroup 1 0x24176800700020064006800280030064001801500f20014000800b11b60aec46c400b8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19866 : (runProg 6 (evenMask 217) (s19866,get4 s19866 0) p19866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h64 h78 h80 h87 h94 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u125 := (R u128 (R u126 (R u94 Z3188 94) 126) 128)
  have u122 := (R u128 (R u126 (R u94 Z3197 94) 126) 128)
  have u118 := (R u128 (R u126 (R u94 Z3199 94) 126) 128)
  have u110 := (R u128 (R u126 (R u94 Z3200 94) 126) 128)
  have good : Claims4 f s19866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4955,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1034,(R Z5697 u127 127),Z1034,Z1034⟩,Z2064,Z3653⟩,⟨⟨Z185,(R Z5093 u78 78),Z185,Z185⟩,⟨Z1255,(R (R (R Z6777 u16 16) u80 80) u122 122),Z1255,Z1255⟩,(R u107 Z2272 107),Z4008⟩,⟨⟨Z386,Z5259,Z386,Z386⟩,⟨(R u23 Z1580 23),(R (R Z7315 u16 16) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2602 113),Z4516⟩,⟨⟨(R u109 Z660 109),Z5454,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1859,(R Z3236 u64 64),Z4793⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4992,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,Z5753,Z1099,Z1099⟩,(R Z2096 u120 120),Z3712⟩,⟨⟨(R u65 Z237 65),(R Z5132 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1338 94),(R (R Z6924 u16 16) u80 80),(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R (R (R u109 Z2328 109) u110 110) u125 125),(R Z4118 u127 127)⟩,⟨⟨Z459,(R Z5306 u127 127),Z459,Z459⟩,⟨(R Z1619 u87 87),(R (R (R Z7339 u16 16) u80 80) u118 118),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R (R Z2680 u120 120) u124 124),Z4572⟩,⟨⟨(R Z773 u80 80),Z5494,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1913,Z3392,Z4831⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5020 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1159 23),(R Z5801 u127 127),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R (R Z2204 u110 110) u122 122),Z3769⟩,⟨⟨(R Z298 u78 78),(R Z5159 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u60 (R u28 Z1422 28) 60),Z7016,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,(R Z2457 u16 16),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨(R Z508 u78 78),Z5352,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7390 u16 16) u80 80) u122 122),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u56 Z2841 56),Z4676⟩,⟨⟨Z932,(R Z5607 u127 127),Z932,Z932⟩,Z1982,Z3462,Z4860⟩⟩,⟨⟨⟨Z160,(R Z5066 u78 78),Z160,Z160⟩,⟨(R u56 Z1214 56),(R (R Z6244 u16 16) u80 80),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u107 Z2239 107),Z3863⟩,⟨⟨(R Z350 u87 87),Z5213,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 Z1546 94),(R (R Z7182 u16 16) u80 80),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u113 Z2514 113),Z4332⟩,⟨⟨Z565,(R Z5389 u127 127),Z565,Z565⟩,⟨Z1784,Z7570,Z1784,Z1784⟩,(R u43 Z3011 43),(R Z4755 u78 78)⟩,⟨⟨(R u28 Z1003 28),Z5653,(R u28 Z1003 28),(R u28 Z1003 28)⟩,Z2047,Z3589,(R Z4912 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4961,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u92 92),Z5710,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u56 Z2068 56),Z3672⟩,⟨⟨Z190,(R Z5097 u78 78),Z190,Z190⟩,⟨Z1293,Z6803,Z1293,Z1293⟩,(R u45 Z2299 45),Z4020⟩,⟨⟨Z395,Z5269,Z395,Z395⟩,⟨Z1584,(R (R Z7321 u16 16) u80 80),Z1584,Z1584⟩,(R u113 Z2613 113),Z4529⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5464,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1870,Z3317,Z4802⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5001 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1107,Z5761,Z1107,Z1107⟩,(R u109 (R u107 Z2129 107) 109),Z3724⟩,⟨⟨Z262,(R Z5140 u78 78),Z262,Z262⟩,⟨(R u28 Z1361 28),(R (R Z6929 u16 16) u80 80),(R u28 Z1361 28),(R u28 Z1361 28)⟩,(R u45 Z2334 45),(R Z4130 u78 78)⟩,⟨⟨Z472,Z5317,Z472,Z472⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z7370 u16 16) u80 80),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R Z2759 u62 62),Z4600⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5588,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z1931 109),Z3412,Z4839⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5035 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1163 23),Z5817,(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u43 Z2214 43),Z3823⟩,⟨⟨(R u23 Z308 23),(R Z5172 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z7031 u118 118),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,(R u128 Z2478 128),Z4212⟩,⟨⟨(R u43 Z519 43),(R Z5362 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1755,Z7406,Z1755,Z1755⟩,(R u56 Z2853 56),(R Z4708 u127 127)⟩,⟨⟨(R Z984 u87 87),Z5611,(R Z984 u87 87),(R Z984 u87 87)⟩,(R (R Z1994 u110 110) u118 118),Z3467,Z4870⟩⟩,⟨⟨⟨Z164,(R Z5075 u78 78),Z164,Z164⟩,⟨(R u56 Z1219 56),(R (R Z6281 u16 16) u80 80),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u43 Z2243 43),Z3881⟩,⟨⟨Z354,Z5236,Z354,Z354⟩,⟨(R u94 Z1556 94),(R (R (R Z7186 u16 16) u80 80) u122 122),(R u94 Z1556 94),(R u94 Z1556 94)⟩,(R u113 Z2518 113),Z4427⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5407 u127 127),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u107 Z1818 107),Z7624,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u107 Z3045 107),(R Z4761 u78 78)⟩,⟨⟨(R u28 Z1007 28),Z5663,(R u28 Z1007 28),(R u28 Z1007 28)⟩,Z2051,Z3614,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4981,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1057 23),(R Z5724 u127 127),(R u23 Z1057 23),(R u23 Z1057 23)⟩,Z2079,Z3680⟩,⟨⟨(R u1 Z195 1),(R Z5118 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z6875,Z1307,Z1307⟩,(R u45 Z2307 45),(R Z4052 u78 78)⟩,⟨⟨(R Z403 u80 80),Z5279,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1588,(R (R Z7327 u16 16) u80 80),Z1588,Z1588⟩,(R u60 (R u56 Z2639 56) 60),Z4536⟩,⟨⟨Z724,Z5468,Z724,Z724⟩,Z1884,Z3326,Z4807⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5005,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1119 u30 30),Z5768,(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z2155,Z3758⟩,⟨⟨Z277,(R Z5148 u78 78),Z277,Z277⟩,⟨(R Z1408 u92 92),Z6938,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 (R u43 Z2393 43) 45),(R Z4148 u78 78)⟩,⟨⟨Z489,Z5321,Z489,Z489⟩,⟨(R u128 (R u94 Z1655 94) 128),(R (R Z7378 u16 16) u80 80),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,(R u56 (R u23 Z2797 23) 56),Z4626⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5593,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1962,Z3433,Z4849⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5046 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1173 23),(R Z5842 u127 127),(R u23 Z1173 23),(R u23 Z1173 23)⟩,(R u43 Z2223 43),Z3830⟩,⟨⟨Z328,Z5193,Z328,Z328⟩,⟨(R u28 Z1434 28),(R (R Z7055 u16 16) u80 80),(R u28 Z1434 28),(R u28 Z1434 28)⟩,(R u113 Z2506 113),Z4253⟩,⟨⟨(R u107 Z542 107),(R Z5372 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1771,Z7429,Z1771,Z1771⟩,(R (R u56 Z2866 56) u64 64),Z4740⟩,⟨⟨(R u28 Z991 28),Z5618,(R u28 Z991 28),(R u28 Z991 28)⟩,Z2020,Z3498,Z4883⟩⟩,⟨⟨⟨Z172,(R Z5081 u78 78),Z172,Z172⟩,⟨Z1241,(R (R Z6732 u16 16) u80 80),Z1241,Z1241⟩,(R u43 Z2247 43),Z3885⟩,⟨⟨Z376,Z5240,Z376,Z376⟩,⟨(R u94 (R Z1566 u78 78) 94),(R (R Z7299 u16 16) u80 80),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,(R u49 Z2527 49),Z4449⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5442 u127 127),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1833,Z7709,Z1833,Z1833⟩,(R (R u60 Z3073 60) u64 64),Z4773⟩,⟨⟨Z1018,Z5667,Z1018,Z1018⟩,(R u56 Z2055 56),Z3618,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4985,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1094 u87 87),(R Z5737 u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2086,Z3688⟩,⟨⟨(R u65 Z227 65),(R (R Z5126 u78 78) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1321 28),(R (R Z6918 u16 16) u80 80),(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u45 Z2312 45),Z4084⟩,⟨⟨(R u1 Z414 1),Z5292,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u23 Z1592 23),(R (R Z7335 u16 16) u80 80),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u60 Z2648 60),Z4560⟩,⟨⟨(R Z749 u16 16),Z5476,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1888,Z3351,Z4827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5013,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1151 23),(R Z5782 u127 127),(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z2178,Z3762⟩,⟨⟨(R Z294 u78 78),(R Z5152 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u28 Z1416 28),Z6968,(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R u109 (R u107 Z2419 107) 109),(R Z4164 u78 78)⟩,⟨⟨Z501,Z5344,Z501,Z501⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7385 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2836 u87 87) u120 120),Z4652⟩,⟨⟨Z907,Z5600,Z907,Z907⟩,Z1967,Z3454,Z4853⟩⟩,⟨⟨⟨Z141,(R Z5062 u78 78),Z141,Z141⟩,⟨(R u56 (R u23 Z1208 23) 56),Z6089,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,(R u107 Z2229 107),Z3858⟩,⟨⟨Z335,Z5209,Z335,Z335⟩,⟨(R u94 Z1493 94),(R (R Z7173 u16 16) u80 80),(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u113 Z2510 113),Z4276⟩,⟨⟨(R u107 Z551 107),(R Z5381 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1779,Z7507,Z1779,Z1779⟩,(R u60 Z2962 60),(R Z4750 u127 127)⟩,⟨⟨(R u28 Z997 28),(R Z5637 u127 127),(R u28 Z997 28),(R u28 Z997 28)⟩,Z2032,Z3540,(R Z4906 u78 78)⟩⟩,⟨⟨⟨Z179,(R Z5089 u78 78),Z179,Z179⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z6767 u16 16) u80 80),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,(R u43 Z2251 43),(R Z3980 u78 78)⟩,⟨⟨Z380,Z5248,Z380,Z380⟩,⟨Z1575,(R (R (R Z7303 u16 16) u80 80) u118 118),Z1575,Z1575⟩,(R u113 Z2551 113),Z4474⟩,⟨⟨(R u45 Z628 45),Z5447,(R u45 Z628 45),(R u45 Z628 45)⟩,Z1850,(R u45 Z3125 45),Z4784⟩,⟨⟨Z1025,(R Z5679 u127 127),Z1025,Z1025⟩,(R u56 Z2059 56),Z3637,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4956,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1036 u92 92),(R Z5701 u127 127),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u56 Z2065 56),Z3654⟩,⟨⟨Z186,(R Z5094 u78 78),Z186,Z186⟩,⟨Z1267,Z6790,Z1267,Z1267⟩,(R u107 Z2273 107),Z4010⟩,⟨⟨Z389,Z5262,Z389,Z389⟩,⟨(R u23 Z1581 23),(R (R Z7317 u16 16) u80 80),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2603 113),Z4520⟩,⟨⟨(R Z665 u78 78),Z5455,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1861,Z3237,(R Z4798 u127 127)⟩⟩,⟨⟨⟨Z35,Z4993,Z35,Z35⟩,⟨Z1101,Z5754,Z1101,Z1101⟩,(R Z2098 u120 120),Z3715⟩,⟨⟨(R u65 Z239 65),(R (R Z5137 u78 78) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1339 94),(R (R Z6925 u16 16) u80 80),(R u94 Z1339 94),(R u94 Z1339 94)⟩,(R u45 Z2330 45),(R Z4120 u127 127)⟩,⟨⟨Z460,Z5314,Z460,Z460⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z7340 u16 16) u80 80),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2720 113),(R Z4586 u127 127)⟩,⟨⟨(R Z774 u80 80),(R Z5498 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u109 Z1918 109),Z3393,Z4832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5023,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1160 23),Z5802,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R (R Z2206 u110 110) u122 122),Z3774⟩,⟨⟨(R Z299 u78 78),(R (R Z5164 u78 78) u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u60 (R u28 Z1423 28) 60),(R Z7018 u118 118),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,(R (R Z2458 u16 16) u64 64),Z4192⟩,⟨⟨(R Z510 u78 78),Z5353,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1731,(R (R (R Z7392 u16 16) u80 80) u118 118),Z1731,Z1731⟩,(R u56 Z2844 56),(R Z4690 u127 127)⟩,⟨⟨Z934,Z5608,Z934,Z934⟩,(R (R Z1990 u110 110) u118 118),Z3463,Z4861⟩⟩,⟨⟨⟨Z161,(R Z5067 u78 78),Z161,Z161⟩,⟨Z1215,(R (R Z6271 u16 16) u80 80),Z1215,Z1215⟩,(R u107 Z2240 107),Z3866⟩,⟨⟨(R Z351 u87 87),Z5217,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u126 (R u94 Z1549 94) 126),(R (R Z7183 u16 16) u80 80),(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,(R u113 Z2515 113),Z4352⟩,⟨⟨(R u28 Z573 28),Z5391,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u43 Z1789 43),(R Z7574 u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u43 Z3016 43),(R Z4757 u78 78)⟩,⟨⟨(R u28 Z1004 28),Z5657,(R u28 Z1004 28),(R u28 Z1004 28)⟩,Z2048,Z3591,(R Z4913 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4965 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1041 u92 92),Z5711,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u56 Z2069 56),Z3675⟩,⟨⟨Z191,(R (R Z5101 u78 78) u127 127),Z191,Z191⟩,⟨Z1301,Z6823,Z1301,Z1301⟩,(R u45 Z2300 45),Z4024⟩,⟨⟨Z398,Z5270,Z398,Z398⟩,⟨Z1585,(R (R Z7324 u16 16) u80 80),Z1585,Z1585⟩,(R u113 Z2614 113),Z4530⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5465,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1873,Z3318,Z4803⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5002,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z5762,Z1108,Z1108⟩,(R u109 (R u107 Z2139 107) 109),Z3733⟩,⟨⟨Z263,(R Z5141 u78 78),Z263,Z263⟩,⟨(R u28 Z1362 28),(R (R (R Z6930 u16 16) u80 80) u122 122),(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R u45 Z2336 45),(R Z4132 u78 78)⟩,⟨⟨Z478,Z5318,Z478,Z478⟩,⟨Z1625,(R (R Z7372 u16 16) u80 80),Z1625,Z1625⟩,Z2787,Z4604⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5589,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1939,Z3417,Z4843⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5036,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z1164 23),Z5823,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u43 Z2216 43),Z3826⟩,⟨⟨Z309,(R (R Z5177 u78 78) u127 127),Z309,Z309⟩,⟨(R u60 (R u28 Z1431 28) 60),(R (R Z7032 u118 118) u122 122),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,(R (R Z2483 u80 80) u110 110),Z4216⟩,⟨⟨(R u43 Z522 43),Z5363,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1756,Z7408,Z1756,Z1756⟩,(R (R u56 Z2861 56) u64 64),(R Z4733 u78 78)⟩,⟨⟨(R Z985 u87 87),Z5612,(R Z985 u87 87),(R Z985 u87 87)⟩,(R (R Z1995 u110 110) u118 118),Z3488,(R Z4875 u127 127)⟩⟩,⟨⟨⟨Z165,(R Z5078 u78 78),Z165,Z165⟩,⟨(R u56 Z1220 56),(R (R Z6282 u16 16) u80 80),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u43 Z2244 43),Z3882⟩,⟨⟨Z356,Z5237,Z356,Z356⟩,⟨(R u126 (R u94 Z1558 94) 126),(R (R Z7293 u16 16) u80 80),(R u126 (R u94 Z1558 94) 126),(R u126 (R u94 Z1558 94) 126)⟩,(R u113 Z2521 113),Z4428⟩,⟨⟨(R Z613 u80 80),Z5431,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u107 Z1819 107),(R Z7625 u122 122),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z3047 u124 124) u127 127),(R Z4762 u78 78)⟩,⟨⟨Z1008,Z5664,Z1008,Z1008⟩,(R u56 Z2052 56),Z3615,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4982,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1089 u87 87),Z5726,(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2080,Z3683⟩,⟨⟨(R u65 Z221 65),(R Z5119 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1310 28),(R (R Z6885 u16 16) u80 80),(R u28 Z1310 28),(R u28 Z1310 28)⟩,(R u45 Z2309 45),Z4056⟩,⟨⟨(R Z404 u80 80),(R Z5284 u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u23 Z1589 23),(R (R (R Z7328 u16 16) u80 80) u118 118),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u60 (R u56 Z2645 56) 60),(R Z4552 u127 127)⟩,⟨⟨(R Z746 u16 16),(R Z5472 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1885,Z3327,Z4808⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5006,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1129 94),(R Z5773 u127 127),(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z2175,Z3759⟩,⟨⟨Z286,(R Z5149 u78 78),Z286,Z286⟩,⟨(R Z1409 u92 92),(R Z6942 u118 118),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 (R u43 Z2394 43) 45),(R Z4150 u78 78)⟩,⟨⟨Z495,Z5322,Z495,Z495⟩,⟨(R u128 Z1660 128),(R (R (R Z7379 u16 16) u80 80) u118 118),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u23 Z2807 23),Z4628⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5597 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1964,Z3436,Z4850⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5050 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,(R Z5856 u127 127),Z1201,Z1201⟩,(R u43 Z2224 43),Z3831⟩,⟨⟨Z330,Z5195,Z330,Z330⟩,⟨Z1466,(R (R Z7056 u16 16) u80 80),Z1466,Z1466⟩,(R u113 Z2507 113),Z4254⟩,⟨⟨(R u107 Z545 107),Z5373,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1772,(R Z7464 u118 118),Z1772,Z1772⟩,(R u49 Z2902 49),Z4741⟩,⟨⟨Z992,Z5620,Z992,Z992⟩,Z2021,Z3501,Z4889⟩⟩,⟨⟨⟨Z174,(R Z5082 u78 78),Z174,Z174⟩,⟨Z1244,(R (R Z6764 u16 16) u80 80),Z1244,Z1244⟩,(R u60 (R u43 Z2248 43) 60),Z3886⟩,⟨⟨(R Z377 u16 16),Z5241,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1572,(R (R Z7300 u16 16) u80 80),Z1572,Z1572⟩,(R u49 Z2528 49),Z4452⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5444,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1837,(R Z7823 u118 118),Z1837,Z1837⟩,(R u45 Z3117 45),Z4774⟩,⟨⟨Z1019,(R Z5671 u127 127),Z1019,Z1019⟩,Z2056,Z3619,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4986,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,Z5738,Z1095,Z1095⟩,Z2088,Z3707⟩,⟨⟨(R u65 Z231 65),(R Z5128 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u28 Z1322 28),(R (R Z6919 u16 16) u80 80),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u109 Z2322 109),Z4092⟩,⟨⟨(R u65 Z434 65),(R Z5297 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1601,(R (R Z7336 u16 16) u80 80),Z1601,Z1601⟩,(R (R Z2675 u120 120) u124 124),Z4562⟩,⟨⟨Z750,(R Z5480 u127 127),Z750,Z750⟩,Z1889,Z3357,Z4828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5014,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1154 23),Z5789,(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z2179,Z3763⟩,⟨⟨(R Z295 u78 78),(R (R Z5156 u78 78) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R Z6978 u118 118),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,(R u109 (R u107 Z2421 107) 109),(R Z4166 u78 78)⟩,⟨⟨Z505,Z5345,Z505,Z505⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z7386 u16 16) u80 80) u122 122),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R (R (R Z2837 u87 87) u120 120) u127 127),Z4656⟩,⟨⟨Z923,Z5601,Z923,Z923⟩,Z1969,Z3455,Z4854⟩⟩,⟨⟨⟨Z146,(R Z5063 u78 78),Z146,Z146⟩,⟨(R u23 Z1209 23),(R (R Z6234 u16 16) u80 80),(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R u107 Z2230 107),Z3859⟩,⟨⟨Z341,Z5210,Z341,Z341⟩,⟨(R u94 Z1494 94),(R (R Z7175 u16 16) u80 80),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u113 Z2511 113),Z4296⟩,⟨⟨(R u107 Z554 107),Z5382,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1780,Z7543,Z1780,Z1780⟩,(R Z2971 u62 62),(R Z4751 u78 78)⟩,⟨⟨(R u28 Z998 28),Z5638,(R u28 Z998 28),(R u28 Z998 28)⟩,Z2043,Z3553,(R Z4908 u78 78)⟩⟩,⟨⟨⟨Z181,(R Z5090 u78 78),Z181,Z181⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z6771 u16 16) u80 80),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,(R u60 (R u43 Z2252 43) 60),Z3984⟩,⟨⟨Z382,Z5252,Z382,Z382⟩,⟨Z1576,(R (R (R Z7305 u16 16) u80 80) u122 122),Z1576,Z1576⟩,(R u113 Z2552 113),Z4488⟩,⟨⟨(R u45 Z634 45),Z5448,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1853,(R Z3232 u64 64),Z4786⟩,⟨⟨Z1027,Z5681,Z1027,Z1027⟩,(R u56 Z2061 56),Z3639,(R Z4951 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4957,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u92 92),Z5708,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u56 Z2066 56),Z3656⟩,⟨⟨Z187,(R Z5095 u78 78),Z187,Z187⟩,⟨Z1278,Z6794,Z1278,Z1278⟩,(R u107 Z2275 107),Z4012⟩,⟨⟨Z391,(R Z5267 u127 127),Z391,Z391⟩,⟨Z1582,(R (R (R Z7318 u16 16) u80 80) u122 122),Z1582,Z1582⟩,(R u113 Z2604 113),Z4524⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5459,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1862,(R u128 (R u126 Z3306 126) 128),Z4800⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4995,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1102,Z5755,Z1102,Z1102⟩,(R Z2100 u120 120),Z3716⟩,⟨⟨Z247,(R Z5138 u78 78),Z247,Z247⟩,⟨(R u94 Z1350 94),(R (R Z6927 u16 16) u80 80),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u45 Z2331 45),(R Z4124 u78 78)⟩,⟨⟨Z466,Z5315,Z466,Z466⟩,⟨(R Z1621 u127 127),(R (R (R Z7341 u16 16) u80 80) u122 122),(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2726 113),(R Z4588 u127 127)⟩,⟨⟨(R Z775 u80 80),(R Z5502 u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u109 Z1925 109),Z3395,Z4833⟩⟩,⟨⟨⟨Z87,(R Z5028 u127 127),Z87,Z87⟩,⟨(R u23 Z1161 23),(R Z5806 u127 127),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u43 Z2212 43),Z3810⟩,⟨⟨Z300,(R Z5166 u78 78),Z300,Z300⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z7023 u118 118),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,(R (R Z2459 u16 16) u64 64),Z4206⟩,⟨⟨(R Z511 u78 78),Z5357,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1742,(R (R (R (R Z7393 u16 16) u80 80) u118 118) u122 122),Z1742,Z1742⟩,(R u56 Z2847 56),(R Z4692 u127 127)⟩,⟨⟨Z960,Z5609,Z960,Z960⟩,(R Z1991 u110 110),Z3464,Z4862⟩⟩,⟨⟨⟨Z162,(R (R Z5072 u78 78) u127 127),Z162,Z162⟩,⟨(R u56 Z1216 56),(R (R Z6273 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u107 Z2241 107),Z3875⟩,⟨⟨(R Z352 u87 87),(R Z5221 u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u126 (R u94 Z1552 94) 126),(R (R (R Z7184 u16 16) u80 80) u118 118),(R u126 (R u94 Z1552 94) 126),(R u126 (R u94 Z1552 94) 126)⟩,(R u113 Z2516 113),(R Z4368 u127 127)⟩,⟨⟨(R u28 Z579 28),(R Z5396 u127 127),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u43 Z1792 43),(R Z7608 u118 118),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u43 Z3018 43),(R Z4758 u78 78)⟩,⟨⟨Z1005,Z5658,Z1005,Z1005⟩,Z2049,Z3595,(R Z4915 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4979,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1044 23),(R Z5716 u127 127),(R u23 Z1044 23),(R u23 Z1044 23)⟩,Z2076,Z3677⟩,⟨⟨Z192,(R Z5116 u78 78),Z192,Z192⟩,⟨Z1304,Z6824,Z1304,Z1304⟩,(R u45 Z2301 45),Z4032⟩,⟨⟨(R Z400 u80 80),Z5271,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u23 Z1586 23),(R (R Z7325 u16 16) u80 80),(R u23 Z1586 23),(R u23 Z1586 23)⟩,Z2628,Z4531⟩,⟨⟨(R Z696 u30 30),Z5466,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1875,Z3322,Z4804⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5003,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,Z5763,Z1111,Z1111⟩,(R u109 (R u107 Z2140 107) 109),Z3735⟩,⟨⟨Z267,(R Z5142 u78 78),Z267,Z267⟩,⟨(R u28 Z1363 28),Z6933,(R u28 Z1363 28),(R u28 Z1363 28)⟩,(R u45 Z2338 45),(R Z4138 u78 78)⟩,⟨⟨Z483,Z5319,Z483,Z483⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7374 u16 16) u80 80),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u56 Z2795 56),(R Z4618 u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5590,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1943,Z3418,Z4844⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5041 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1167 23),(R Z5827 u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u43 Z2218 43),Z3827⟩,⟨⟨(R u23 Z310 23),(R Z5178 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u60 (R u28 Z1432 28) 60),(R (R Z7053 u16 16) u80 80),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,(R u49 Z2496 49),Z4228⟩,⟨⟨(R u43 Z530 43),Z5364,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1768,Z7411,Z1768,Z1768⟩,(R (R u56 Z2864 56) u64 64),Z4736⟩,⟨⟨(R Z988 u87 87),(R Z5616 u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2017,Z3493,Z4877⟩⟩,⟨⟨⟨Z166,(R Z5079 u78 78),Z166,Z166⟩,⟨(R u56 Z1221 56),Z6677,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u60 (R u43 Z2245 43) 60),Z3883⟩,⟨⟨Z359,Z5238,Z359,Z359⟩,⟨(R u126 (R u94 Z1560 94) 126),(R (R Z7294 u16 16) u80 80),(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,(R u49 Z2523 49),Z4430⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5433,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u107 Z1827 107),(R Z7678 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u60 (R u28 Z3056 28) 60),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R u28 Z1009 28),Z5665,(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z2053,Z3616,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4983,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1090 u87 87),(R Z5731 u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2082,Z3684⟩,⟨⟨(R u65 Z225 65),(R Z5120 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 Z1311 28),(R (R Z6901 u16 16) u80 80),(R u28 Z1311 28),(R u28 Z1311 28)⟩,(R u45 Z2310 45),Z4076⟩,⟨⟨(R Z405 u80 80),Z5286,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u23 Z1590 23),(R (R (R Z7330 u16 16) u80 80) u122 122),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u60 (R u56 Z2646 56) 60),Z4556⟩,⟨⟨(R Z747 u16 16),Z5473,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1886,Z3328,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5011 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1132 94),Z5774,(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z2176,Z3760⟩,⟨⟨Z289,(R Z5150 u78 78),Z289,Z289⟩,⟨(R Z1410 u92 92),Z6959,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 (R u43 Z2395 43) 45),(R Z4152 u78 78)⟩,⟨⟨Z499,(R Z5326 u127 127),Z499,Z499⟩,⟨(R u128 (R u94 Z1666 94) 128),(R (R (R Z7381 u16 16) u80 80) u122 122),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,(R (R Z2834 u120 120) u127 127),(R Z4646 u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5598,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1965,Z3451,Z4851⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5058 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1203 23),Z6054,(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u43 Z2225 43),Z3847⟩,⟨⟨Z331,Z5202,Z331,Z331⟩,⟨(R Z1489 u30 30),(R (R Z7065 u16 16) u80 80),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2508 113),Z4255⟩,⟨⟨(R u107 Z547 107),Z5374,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1774,Z7474,Z1774,Z1774⟩,(R (R Z2942 u122 122) u125 125),Z4743⟩,⟨⟨Z993,(R Z5624 u127 127),Z993,Z993⟩,Z2022,Z3527,(R Z4893 u127 127)⟩⟩,⟨⟨⟨Z175,(R Z5083 u78 78),Z175,Z175⟩,⟨(R Z1248 u87 87),(R (R Z6765 u16 16) u80 80),(R Z1248 u87 87),(R Z1248 u87 87)⟩,(R u43 Z2249 43),Z3922⟩,⟨⟨(R Z378 u16 16),(R Z5246 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1573,(R (R Z7301 u16 16) u80 80),Z1573,Z1573⟩,(R u49 Z2529 49),(R Z4466 u127 127)⟩,⟨⟨Z618,Z5445,Z618,Z618⟩,⟨Z1841,Z7834,Z1841,Z1841⟩,(R u45 Z3119 45),Z4778⟩,⟨⟨Z1021,Z5673,Z1021,Z1021⟩,(R u56 Z2057 56),Z3620,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4990 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1096,(R Z5742 u127 127),Z1096,Z1096⟩,Z2090,Z3708⟩,⟨⟨(R u65 Z232 65),(R Z5130 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1323 28),(R (R Z6920 u16 16) u80 80),(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u109 Z2324 109),Z4096⟩,⟨⟨(R u65 Z437 65),Z5298,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1604,(R (R Z7337 u16 16) u80 80),Z1604,Z1604⟩,(R (R Z2676 u120 120) u124 124),Z4564⟩,⟨⟨Z764,(R Z5487 u127 127),Z764,Z764⟩,Z1890,Z3359,Z4829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5015,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1155 23),Z5790,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R (R Z2202 u110 110) u122 122),Z3764⟩,⟨⟨Z296,(R Z5157 u78 78),Z296,Z296⟩,⟨(R u28 Z1419 28),Z6979,(R u28 Z1419 28),(R u28 Z1419 28)⟩,Z2435,(R Z4168 u78 78)⟩,⟨⟨(R Z506 u78 78),Z5347,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7388 u16 16) u80 80) u118 118),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z4672 u127 127)⟩,⟨⟨Z930,Z5602,Z930,Z930⟩,Z1970,Z3458,(R Z4858 u127 127)⟩⟩,⟨⟨⟨Z152,(R Z5064 u78 78),Z152,Z152⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z6236 u16 16) u80 80),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,(R u107 Z2232 107),Z3860⟩,⟨⟨Z344,Z5211,Z344,Z344⟩,⟨(R u94 Z1497 94),(R (R Z7176 u16 16) u80 80),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u113 Z2512 113),Z4320⟩,⟨⟨(R u107 Z556 107),Z5383,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1781,Z7552,Z1781,Z1781⟩,(R u60 (R u43 Z3005 43) 60),(R Z4752 u78 78)⟩,⟨⟨Z999,(R Z5642 u127 127),Z999,Z999⟩,Z2044,Z3570,(R Z4910 u78 78)⟩⟩,⟨⟨⟨Z182,(R Z5091 u78 78),Z182,Z182⟩,⟨(R Z1253 u120 120),(R (R Z6773 u16 16) u80 80),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u107 Z2269 107),Z3998⟩,⟨⟨Z383,(R Z5257 u127 127),Z383,Z383⟩,⟨(R u23 Z1577 23),(R (R Z7307 u16 16) u80 80),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2558 113),Z4496⟩,⟨⟨(R u109 Z657 109),Z5449,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1856,(R Z3234 u64 64),Z4788⟩,⟨⟨Z1028,Z5687,Z1028,Z1028⟩,Z2062,Z3641,Z4953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4959,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1039 u92 92),Z5709,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z2067,Z3665⟩,⟨⟨Z189,(R Z5096 u78 78),Z189,Z189⟩,⟨Z1279,Z6801,Z1279,Z1279⟩,(R u107 Z2277 107),Z4016⟩,⟨⟨Z392,Z5268,Z392,Z392⟩,⟨(R u23 Z1583 23),(R (R Z7320 u16 16) u80 80),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2605 113),Z4528⟩,⟨⟨(R Z693 u16 16),(R Z5463 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1863,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),Z4801⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4996,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5760 u127 127),Z1105,Z1105⟩,(R u45 (R u43 Z2103 43) 45),Z3719⟩,⟨⟨Z261,(R Z5139 u78 78),Z261,Z261⟩,⟨Z1360,(R (R (R Z6928 u16 16) u80 80) u118 118),Z1360,Z1360⟩,(R u45 Z2333 45),(R Z4128 u78 78)⟩,⟨⟨Z471,Z5316,Z471,Z471⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z7348 u16 16) u80 80),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u56 Z2750 56),Z4592⟩,⟨⟨Z776,Z5587,Z776,Z776⟩,(R u109 Z1930 109),Z3399,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5030,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1162 23),(R Z5810 u127 127),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u43 Z2213 43),Z3813⟩,⟨⟨(R u23 Z303 23),(R (R Z5171 u78 78) u127 127),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z7027 u118 118),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,(R (R Z2460 u16 16) u64 64),Z4208⟩,⟨⟨Z512,Z5358,Z512,Z512⟩,⟨Z1754,Z7399,Z1754,Z1754⟩,(R u56 Z2852 56),(R Z4706 u127 127)⟩,⟨⟨(R Z983 u87 87),Z5610,(R Z983 u87 87),(R Z983 u87 87)⟩,(R (R Z1993 u110 110) u118 118),Z3465,(R Z4867 u127 127)⟩⟩,⟨⟨⟨Z163,(R Z5073 u78 78),Z163,Z163⟩,⟨(R u56 Z1217 56),(R (R (R Z6278 u16 16) u80 80) u118 118),(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2242,Z3880⟩,⟨⟨Z353,Z5235,Z353,Z353⟩,⟨(R u126 (R u94 Z1554 94) 126),(R (R Z7185 u16 16) u80 80),(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,(R u113 Z2517 113),Z4425⟩,⟨⟨(R Z587 u16 16),Z5403,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u107 Z1815 107),Z7620,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u107 Z3041 107),(R Z4759 u78 78)⟩,⟨⟨(R u28 Z1006 28),(R Z5662 u127 127),(R u28 Z1006 28),(R u28 Z1006 28)⟩,Z2050,Z3613,(R (R Z4920 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4980,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1056 23),Z5719,(R u23 Z1056 23),(R u23 Z1056 23)⟩,Z2077,Z3679⟩,⟨⟨Z193,(R Z5117 u78 78),Z193,Z193⟩,⟨Z1305,Z6869,Z1305,Z1305⟩,(R u45 Z2306 45),(R Z4048 u127 127)⟩,⟨⟨(R Z401 u80 80),(R Z5276 u127 127),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u23 Z1587 23),(R (R Z7326 u16 16) u80 80),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u60 (R u56 Z2633 56) 60),Z4532⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5467,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1876,Z3324,Z4806⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5004,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5767 u127 127),Z1114,Z1114⟩,(R u109 (R u107 Z2141 107) 109),Z3756⟩,⟨⟨Z270,(R (R Z5147 u78 78) u127 127),Z270,Z270⟩,⟨(R Z1407 u92 92),Z6934,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 (R u43 Z2383 43) 45),(R Z4140 u78 78)⟩,⟨⟨Z488,Z5320,Z488,Z488⟩,⟨(R u94 Z1653 94),(R (R Z7377 u16 16) u80 80),(R u94 Z1653 94),(R u94 Z1653 94)⟩,(R u56 (R u23 Z2796 23) 56),(R Z4620 u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5591,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1955,Z3432,(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5042,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1172 23),(R Z5831 u127 127),(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R u43 Z2222 43),Z3829⟩,⟨⟨(R u23 Z320 23),(R (R Z5182 u78 78) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u60 (R u28 Z1433 28) 60),(R (R Z7054 u16 16) u80 80),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,(R u49 Z2505 49),(R Z4252 u127 127)⟩,⟨⟨(R u43 Z531 43),Z5368,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1770,Z7415,Z1770,Z1770⟩,(R (R u56 Z2865 56) u64 64),Z4738⟩,⟨⟨Z989,Z5617,Z989,Z989⟩,Z2018,Z3495,(R Z4882 u127 127)⟩⟩,⟨⟨⟨Z167,(R Z5080 u78 78),Z167,Z167⟩,⟨Z1239,(R (R Z6715 u16 16) u80 80),Z1239,Z1239⟩,(R u43 Z2246 43),Z3884⟩,⟨⟨Z360,Z5239,Z360,Z360⟩,⟨(R u126 (R u94 Z1563 94) 126),(R (R Z7295 u16 16) u80 80),(R u126 (R u94 Z1563 94) 126),(R u126 (R u94 Z1563 94) 126)⟩,(R u49 Z2525 49),Z4444⟩,⟨⟨(R Z615 u92 92),Z5438,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1828 107),Z7679,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u60 (R u28 Z3067 28) 60),Z4771⟩,⟨⟨Z1016,Z5666,Z1016,Z1016⟩,Z2054,Z3617,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4984,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,Z5732,Z1093,Z1093⟩,Z2084,Z3686⟩,⟨⟨(R u65 Z226 65),(R Z5121 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,(R (R Z6917 u16 16) u80 80),Z1316,Z1316⟩,(R u45 Z2311 45),Z4080⟩,⟨⟨Z406,(R Z5291 u127 127),Z406,Z406⟩,⟨Z1591,(R (R Z7332 u16 16) u80 80),Z1591,Z1591⟩,(R u56 Z2647 56),Z4558⟩,⟨⟨(R Z748 u16 16),Z5474,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1887,Z3337,Z4826⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5012,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1138 94),(R Z5778 u127 127),(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2177,Z3761⟩,⟨⟨Z292,(R Z5151 u78 78),Z292,Z292⟩,⟨(R Z1411 u92 92),Z6963,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 (R u107 Z2409 107) 109),(R Z4158 u78 78)⟩,⟨⟨Z500,Z5341,Z500,Z500⟩,⟨Z1678,(R (R Z7383 u16 16) u80 80),Z1678,Z1678⟩,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4648 u127 127)⟩,⟨⟨Z883,Z5599,Z883,Z883⟩,Z1966,Z3452,Z4852⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5060 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z6086 u118 118),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,(R u107 Z2228 107),Z3848⟩,⟨⟨Z333,(R Z5207 u127 127),Z333,Z333⟩,⟨(R Z1490 u30 30),Z7160,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2509 113),Z4256⟩,⟨⟨(R u107 Z548 107),Z5375,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1778,Z7480,Z1778,Z1778⟩,(R u60 Z2960 60),Z4745⟩,⟨⟨(R u28 Z994 28),(R Z5631 u127 127),(R u28 Z994 28),(R u28 Z994 28)⟩,Z2026,Z3533,(R Z4905 u78 78)⟩⟩,⟨⟨⟨Z178,(R (R Z5087 u78 78) u127 127),Z178,Z178⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z6766 u16 16) u80 80),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,(R u60 (R u43 Z2250 43) 60),Z3976⟩,⟨⟨(R Z379 u16 16),Z5247,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1574 23),(R (R Z7302 u16 16) u80 80),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u49 Z2530 49),(R Z4468 u127 127)⟩,⟨⟨(R u45 Z622 45),Z5446,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1849,(R u45 Z3121 45),(R Z4783 u127 127)⟩,⟨⟨Z1022,Z5675,Z1022,Z1022⟩,Z2058,Z3632,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4991,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,(R Z5746 u127 127),Z1098,Z1098⟩,Z2093,Z3710⟩,⟨⟨(R u65 Z233 65),(R Z5131 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1332 u30 30),(R (R Z6921 u16 16) u80 80),(R Z1332 u30 30),(R Z1332 u30 30)⟩,(R u109 Z2326 109),Z4104⟩,⟨⟨(R u65 Z440 65),(R Z5302 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1610,(R (R Z7338 u16 16) u80 80),Z1610,Z1610⟩,(R (R Z2679 u120 120) u124 124),Z4568⟩,⟨⟨(R Z772 u80 80),(R Z5493 u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u45 Z1892 45),Z3372,Z4830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5016,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1158 23),Z5796,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R Z2203 u110 110),Z3765⟩,⟨⟨(R Z297 u78 78),(R Z5158 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R Z7012 u118 118),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,(R Z2456 u64 64),(R Z4172 u78 78)⟩,⟨⟨(R Z507 u78 78),(R Z5351 u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7389 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2839 u87 87) u127 127),Z4674⟩,⟨⟨Z931,Z5603,Z931,Z931⟩,Z1976,Z3460,Z4859⟩⟩,⟨⟨⟨Z159,(R Z5065 u78 78),Z159,Z159⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z6242 u16 16) u80 80),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,(R u107 Z2234 107),Z3861⟩,⟨⟨(R Z349 u87 87),Z5212,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 Z1500 94),(R (R Z7180 u16 16) u80 80),(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u113 Z2513 113),Z4330⟩,⟨⟨(R u107 Z557 107),Z5384,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1782,Z7558,Z1782,Z1782⟩,(R u60 (R u43 Z3009 43) 60),(R Z4753 u78 78)⟩,⟨⟨(R u28 Z1000 28),(R Z5646 u127 127),(R u28 Z1000 28),(R u28 Z1000 28)⟩,Z2046,Z3585,(R Z4911 u78 78)⟩⟩,⟨⟨⟨Z184,(R Z5092 u78 78),Z184,Z184⟩,⟨Z1254,(R (R Z6774 u16 16) u80 80),Z1254,Z1254⟩,(R u107 Z2270 107),Z4000⟩,⟨⟨Z385,Z5258,Z385,Z385⟩,⟨Z1578,(R (R Z7308 u16 16) u80 80),Z1578,Z1578⟩,(R u49 Z2579 49),Z4514⟩,⟨⟨(R u109 Z659 109),(R Z5453 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1858,(R Z3235 u64 64),Z4789⟩,⟨⟨Z1031,Z5693,Z1031,Z1031⟩,(R u56 Z2063 56),Z3652,Z4954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19866 ok19866)
