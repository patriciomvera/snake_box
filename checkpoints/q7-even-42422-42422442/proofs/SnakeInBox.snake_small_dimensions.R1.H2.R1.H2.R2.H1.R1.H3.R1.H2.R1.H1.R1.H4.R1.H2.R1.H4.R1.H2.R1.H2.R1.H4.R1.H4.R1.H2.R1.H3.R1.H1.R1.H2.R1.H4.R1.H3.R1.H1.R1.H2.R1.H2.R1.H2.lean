import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s27671 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 4362477609) (lf 8265042167208377647162) (lf 4362477609) (lf 4362477609)) (node (lf 114912858300615) (lf 9002857859474782650376) (lf 114912858300615) (lf 114912858300615)) (lf 16040943823)) (node (node (lf 1006739467) (lf 900825483422752832) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 7822347340931912024140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 801734202898137130) (lf 6510288981) (lf 6510288981)) (lf 16712130743)) (node (node (lf 10330573028832359645192) (lf 1080963973643681832) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953575607) (lf 950356288330924052) (lf 12953575607) (lf 12953575607)) (node (lf 942147) (lf 936856486041649194) (lf 942147) (lf 942147)) (lf 3326211)) (node (node (lf 57727649128485) (lf 1117004869317623884) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 950367286131720252) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205353373736) (lf 1044949475510779966) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457353))) (node (node (node (lf 1089541) (lf 131954482479144) (lf 1089541) (lf 1089541)) (node (lf 11289920813158002606098) (lf 9298167921729048674362) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085556937) (lf 10738565132) (lf 123709085556937) (lf 123709085556937)) (lf 132507192074417)) (node (node (lf 13758472325) (lf 918844288233209928) (lf 13758472325) (lf 13758472325)) (node (lf 12953526455) (lf 9150593983432754987092) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454554312) (lf 114361961283646) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 136905775456441)) (node (node (lf 12819112087) (lf 1008911876090232872) (lf 12819112087) (lf 12819112087)) (node (lf 1441187618913452080) (lf 950367284521107492) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1597603) (lf 103365904662576) (lf 1597603) (lf 1597603)) (lf 3293461)) (node (node (lf 8633913990596238000266) (lf 7822257256844736544822) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 14161576004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255266859) (lf 129757942218856) (lf 8255266859) (lf 8255266859)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 837769597188259894) (lf 11074117765) (lf 11074117765)) (node (lf 16443220153) (lf 8265069192104676802624) (lf 16443220153) (lf 16443220153)) (node (lf 1744981) (lf 129751768203276) (lf 1744981) (lf 1744981)) (lf 16577880243)) (node (node (lf 149536802701320) (lf 954876383787122766) (lf 149536802701320) (lf 149536802701320)) (node (lf 105015911276715) (lf 950362884595482632) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 104464611000356) (lf 6241820749) (lf 6241820749)) (lf 2056435)) (node (node (lf 1368227) (lf 1117015860944044072) (lf 1368227) (lf 1368227)) (node (lf 46734143692805) (lf 1098994318696153126) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 103366038880306) (lf 16443613413) (lf 16443613413)) (lf 3244331)) (node (node (lf 6936768500368374268044) (lf 8265042165009354391606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 846764700003172360) (lf 59928551661581) (lf 59928551661581)) (lf 13429734148749317144652) (lf 3211625))) (node (node (node (lf 11208417415) (lf 1135014320695902262) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855654) (lf 9298077857433082495048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974919) (lf 104463134605326) (lf 974919) (lf 974919)) (lf 139104933028053)) (node (node (lf 1237015) (lf 1135043458626453624) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 1098994316951322636) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401457348696) (lf 6936804525309719674918) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9335178535360133824700)) (node (node (lf 126456052375714) (lf 1008908582655885370) (lf 126456052375714) (lf 126456052375714)) (node (lf 1630279) (lf 950367285460631602) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1044949475108126776) (lf 16577847527) (lf 16577847527)) (lf 3350935)) (node (node (lf 2886000655) (lf 9150593966940080570422) (lf 2886000655) (lf 2886000655)) (node (lf 121510062301325) (lf 7010528434717234380808) (lf 121510062301325) (lf 121510062301325)) (lf 9298240007368016167084) (lf 3309941)))) (node (node (node (node (lf 1204357) (lf 100066497314856) (lf 1204357) (lf 1204357)) (node (lf 132504104607917) (lf 7822338323837052616762) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405532717199) (lf 104462731952136) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946281)) (node (node (lf 11476770955) (lf 927847087293972544) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 9298113888429124780108) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 1098971778305130538) (lf 6510288969) (lf 6510288969)) (lf 2023607)) (node (node (lf 3959644171) (lf 900822184887795752) (lf 3959644171) (lf 3959644171)) (node (lf 1564859) (lf 1062965520469164052) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 127554758180906) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 31339370061833) (lf 1080980470345105492) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147913) (lf 1071972722408276028) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 13960249412) (lf 136905372803301) (lf 136905372803301)) (lf 3440975))) (node (node (node (lf 4630585349) (lf 138551552344104) (lf 4630585349) (lf 4630585349)) (node (lf 16308953267) (lf 7822320312737077985344) (lf 16308953267) (lf 16308953267)) (node (lf 1008921229322191048) (lf 936845488911941644) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507057660081)) (node (node (lf 122891) (lf 1008916278633300040) (lf 122891) (lf 122891)) (node (lf 136352328261814) (lf 9150666047623862812768) (lf 136352328261814) (lf 136352328261814)) (node (lf 1007691) (lf 1704096) (lf 1007691) (lf 1007691)) (lf 1121531563521933528)) (node (node (lf 12751995030) (lf 927851479636181032) (lf 12751995030) (lf 12751995030)) (node (lf 869299194305118368) (lf 1098994318561935396) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852597349) (lf 107763951239216) (lf 7852597349) (lf 7852597349)) (lf 3473689)) (node (node (lf 130304007577771) (lf 9297996782744185028662) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 1071984268823871592) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 134156257230956) (lf 15906726091) (lf 15906726091)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 864791188510081078) (lf 13221798021) (lf 13221798021)) (node (lf 12684927125) (lf 8265096213702441074752) (lf 12684927125) (lf 12684927125)) (node (lf 102762089264516544363790356) (lf 6494019603950962294798) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306159701)) (node (node (lf 10134659219) (lf 1008922877850550356) (lf 10134659219) (lf 10134659219)) (node (lf 1126004373065261234) (lf 1098994316682887176) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101305037) (lf 134151425392676) (lf 15101305037) (lf 15101305037)) (lf 16846250171)) (node (node (lf 1315073083908046852) (lf 1135043453861691432) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 97926681115943859833552900) (lf 950357389721616432) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 127555295051826) (lf 16443547813) (lf 16443547813)) (lf 3162419)) (node (node (lf 8707709974640019669132) (lf 7822338321638029361206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 6125057697579801018376) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104127639725) (lf 3195245))) (node (node (node (lf 73735) (lf 900822190994817082) (lf 73735) (lf 73735)) (node (lf 101717107957927) (lf 9150512912042392404040) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777875) (lf 127552879132686) (lf 1777875) (lf 1777875)) (lf 139104664461525)) (node (node (lf 3691175955) (lf 109962706092072) (lf 3691175955) (lf 3691175955)) (node (lf 16980123837) (lf 950356287928270862) (lf 16980123837) (lf 16980123837)) (node (lf 123709890896033) (lf 104464745218086) (lf 123709890896033) (lf 123709890896033)) (lf 16577847487)) (node (node (lf 26940786663461) (lf 927847087897952320) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 1071972721737187378) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 130854232637496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473729)) (node (node (lf 7449436175) (lf 9298276005921082507318) (lf 7449436175) (lf 7449436175)) (node (lf 130306960629901) (lf 6789194527430081380360) (lf 130306960629901) (lf 130306960629901)) (lf 1957999) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 105564055535656) (lf 1204359) (lf 1204359)) (node (lf 131954281685164) (lf 8855364999165921312826) (lf 131954281685164) (lf 131954281685164)) (node (lf 1071971074416623758) (lf 13959757832) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1657386792662171752)) (node (node (lf 13624500363) (lf 1008913531800387648) (lf 13624500363) (lf 13624500363)) (node (lf 3825655849) (lf 9150666036628746534988) (lf 3825655849) (lf 3825655849)) (node (lf 729161) (lf 846774597218435122) (lf 729161) (lf 729161)) (lf 66528306077753)) (node (node (lf 12684894349) (lf 1008908577555300392) (lf 12684894349) (lf 12684894349)) (node (lf 35738356260913) (lf 116010826072120) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990887) (lf 7010591507102250238000) (lf 1990887) (lf 1990887)) (lf 3326221)) (node (node (lf 1400875) (lf 1117015864433901664) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 12617244732) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621465828) (lf 134153572876356) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424597))) (node (node (node (lf 2483200005) (lf 105564660326464) (lf 2483200005) (lf 2483200005)) (node (lf 12685090995) (lf 9298059838636526469184) (lf 12685090995) (lf 12685090995)) (node (lf 1080987069898653896) (lf 97865930522636) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 8892402629997261095088)) (node (node (lf 113259295359110) (lf 1135017068199903304) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638710399003) (lf 950336496316022792) (lf 34638710399003) (lf 34638710399003)) (node (lf 2056413) (lf 91270471270436) (lf 2056413) (lf 2056413)) (lf 1121531562716496056)) (node (node (lf 1843361) (lf 1008918473160097832) (lf 1843361) (lf 1843361)) (node (lf 565315) (lf 950357389050527782) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 13960085552) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 130304812884139) (lf 7822284278442500816950) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893214411) (lf 1099008065611399276) (lf 13893214411) (lf 13893214411)) (lf 16040943787) (lf 3514795))) (node (node (node (lf 2617368583) (lf 918841538581725238) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675520901284) (lf 8855446067257749012544) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 9003002018649834406084) (lf 8707655914397899292686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13724936103172250681444)) (node (node (lf 5704425491) (lf 1080987066810892384) (lf 5704425491) (lf 5704425491)) (node (lf 1548349) (lf 950356287794053132) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 6936768496512700645414) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675216444)) (node (node (lf 11611185285) (lf 918834391085056054) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 116012436815920) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 936852088934596664) (lf 7986815079) (lf 7986815079)) (lf 3326259)) (node (node (lf 3288686607) (lf 9298077847537477845046) (lf 3288686607) (lf 3288686607)) (node (lf 114912724082829) (lf 6272640657369000624136) (lf 114912724082829) (lf 114912724082829)) (lf 132507057823917) (lf 3162479))) (node (node (node (lf 4899282953) (lf 954870335869190202) (lf 4899282953) (lf 4899282953)) (node (lf 101717107859607) (lf 9150539933640156676168) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 103364025614356) (lf 1728711) (lf 1728711)) (lf 9298276040563618513108)) (node (node (lf 1499287) (lf 136350985551912) (lf 1499287) (lf 1499287)) (node (lf 16980091053) (lf 950367283044712462) (lf 16980091053) (lf 16980091053)) (node (lf 123709823844512) (lf 96768432144426) (lf 123709823844512) (lf 123709823844512)) (lf 16510730430)) (node (node (lf 31339370061863) (lf 1116998272247857216) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 950367285863284792) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 107764756545596) (lf 66528037642313) (lf 66528037642313)) (lf 3178821)) (node (node (lf 11142328850567661961254) (lf 7822284280641524072506) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8707854109071898132620) (lf 936845488643506184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449960527) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 113262784528424) (lf 1335435) (lf 1335435)) (node (lf 32439284424723) (lf 9150539925943575281722) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178595533) (lf 134149546344456) (lf 132505178595533) (lf 132505178595533)) (lf 132507192107241)) (node (node (lf 11610988683) (lf 1080971125838446656) (lf 11610988683) (lf 11610988683)) (node (lf 66524816023593) (lf 9298113889528636407886) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 1098979474886524984) (lf 16711885013) (lf 16711885013)) (lf 113643491687329514818043960)) (node (node (lf 120958896832660) (lf 900825483422728232) (lf 120958896832660) (lf 120958896832660)) (node (lf 11806208975238779568176) (lf 1728672) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 7010609521500759752752) (lf 1925315) (lf 1925315)) (lf 3457297)) (node (node (lf 129204227498123) (lf 7084387493895012302902) (lf 129204227498123) (lf 129204227498123)) (node (lf 119311039013001) (lf 116012436979780) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117024664621449416) (lf 1071986467645800556) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 123158389948512) (lf 10000343173) (lf 10000343173)) (node (lf 12013838485) (lf 8855355995265201438784) (lf 12013838485) (lf 12013838485)) (node (lf 1745107) (lf 9002866868873060663308) (lf 1745107) (lf 1745107)) (lf 7852679219)) (node (node (lf 3288440841) (lf 1008918479804039244) (lf 3288440841) (lf 3288440841)) (node (lf 33539064422427) (lf 950350789967396872) (lf 33539064422427) (lf 33539064422427)) (node (lf 137453719142602) (lf 96768029491236) (lf 137453719142602) (lf 137453719142602)) (lf 2072827)) (node (node (lf 319523) (lf 1008919572671741992) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 116012436733990) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 134152230699056) (lf 6778560549) (lf 6778560549)) (lf 3326245)) (node (node (lf 130304007577741) (lf 9298023804341949300790) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 16376291444) (lf 13893197963) (lf 13893197963)) (lf 1941613) (lf 3228003))) (node (node (node (lf 13355786375) (lf 1008913531129298998) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 9298239982621621616704) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 6936804512115580141582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664576213)) (node (node (lf 14295408787) (lf 1135030262339436640) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 950367282910494732) (lf 12953559227) (lf 12953559227)) (node (lf 2072797) (lf 8560081975002093977638) (lf 2072797) (lf 2072797)) (lf 1139548161054703836)) (node (node (lf 6912663591) (lf 1116992774689718326) (lf 6912663591) (lf 6912663591)) (node (lf 7822338331541218279556) (lf 14161412144) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 7231979461982978293816) (lf 16040927463) (lf 16040927463)) (lf 3178809)) (node (node (lf 7449485351) (lf 8265096208204882935862) (lf 7449485351) (lf 7449485351)) (node (lf 121510062301381) (lf 8560036922513145774088) (lf 121510062301381) (lf 121510062301381)) (lf 139104127590573) (lf 3506545))) (node (node (node (lf 109960357789828) (lf 1116999922454822970) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015642742935) (lf 9298167929425630068808) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 792724804620124198) (lf 1630359) (lf 1630359)) (lf 7986798647)) (node (node (lf 3825377289) (lf 900819985864507432) (lf 3825377289) (lf 3825377289)) (node (lf 4362592311) (lf 1098994317085540366) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 8707691958588081111082) (lf 942181) (lf 942181)) (lf 3252619)) (node (node (lf 57728185999399) (lf 1080973873275338824) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532535098123534404) (lf 1071972722139840568) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 108807751488355205487820840) (lf 129754989428796) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162439)) (node (node (lf 7583703081) (lf 9298023806540972556346) (lf 7583703081) (lf 7583703081)) (node (lf 12322920488879339946054) (lf 8560117987306438590472) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 132507192090831) (lf 3441021))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107215269134371) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446953) (lf 8855337977568157040698) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405666967755) (lf 103363220307976) (lf 131405666967755) (lf 131405666967755)) (lf 16040911055)) (node (node (lf 2885787659) (lf 900827140743299136) (lf 2885787659) (lf 2885787659)) (node (lf 9076626847213796245654) (lf 8265096220299510841420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 846770199171924010) (lf 5973385289) (lf 5973385289)) (lf 2023667)) (node (node (lf 1261056277933637640) (lf 1116992771199516712) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1581247) (lf 950360686377500692) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 107763548586026) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 31338833158153) (lf 1135019267827138636) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 116012436914236) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 13960200254) (lf 136905372803303) (lf 136905372803303)) (lf 3391821))) (node (node (node (lf 872488965) (lf 136350381572136) (lf 872488965) (lf 872488965)) (node (lf 11289920815357025861650) (lf 9298276008120105762874) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132505178579145) (lf 90169349013516) (lf 132505178579145) (lf 132505178579145)) (lf 132507191877809)) (node (node (lf 13758734477) (lf 927851485340483656) (lf 13758734477) (lf 13758734477)) (node (lf 16711622839) (lf 9298167936022699835476) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 1098982773421408318) (lf 761931) (lf 761931)) (lf 136905641238713)) (node (node (lf 12819112079) (lf 1080969471201902632) (lf 12819112079) (lf 12819112079)) (node (lf 106115691421857) (lf 1044951123033391140) (lf 106115691421857) (lf 106115691421857)) (node (lf 8929278100447367282850) (lf 936853187909369904) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375385)) (node (node (lf 1053944578863022218) (lf 8264979114614571089974) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560226109437932765320) (lf 129756533751916) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7181262891) (lf 130857453863016) (lf 7181262891) (lf 7181262891)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 878304194132918326) (lf 13221601413) (lf 13221601413)) (node (lf 12416491669) (lf 8855365002464456196160) (lf 12416491669) (lf 12416491669)) (node (lf 64327672045637) (lf 130851279847436) (lf 64327672045637) (lf 64327672045637)) (lf 16846315699)) (node (node (lf 3422724115) (lf 1008919579315667022) (lf 3422724115) (lf 3422724115)) (node (lf 138001528610987) (lf 950367282642059272) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369941) (lf 127554355527716) (lf 8389369941) (lf 8389369941)) (lf 2056427)) (node (node (lf 1400995) (lf 1135030259721961512) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 14161330214) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 104465550524466) (lf 15906676933) (lf 15906676933)) (lf 3260715)) (node (node (lf 8707709976289488486564) (lf 8855337975369133785142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601153092) (lf 855771899257929736) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 13429788191944845590604) (lf 3228009))) (node (node (node (lf 13356032135) (lf 864793387331960867) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 7822347338732888768584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 107761669537806) (lf 581655) (lf 581655)) (lf 16980582645)) (node (node (lf 188435) (lf 100067101294632) (lf 188435) (lf 188435)) (node (lf 12953559213) (lf 14161117196) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 8560118003799113007142) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139544861982818492)) (node (node (lf 126455045701766) (lf 1135009372222488634) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302198343) (lf 116012436832306) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 13960151096) (lf 16040911015) (lf 16040911015)) (lf 3375425)) (node (node (lf 7449436199) (lf 9298167919530025418806) (lf 7449436199) (lf 7449436199)) (node (lf 130306155323533) (lf 936842190108573704) (lf 130306155323533) (lf 130306155323533)) (lf 8855504637150434525356) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 107214597963816) (lf 1335429) (lf 1335429)) (node (lf 12886352044) (lf 8855355991966666555450) (lf 12886352044) (lf 12886352044)) (node (lf 1071971074416656582) (lf 936856483759947784) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 62129856946225)) (node (node (lf 13624254603) (lf 927848738507571264) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558569) (lf 8855446073854818779212) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967257) (lf 855780696961564720) (lf 8120967257) (lf 8120967257)) (lf 16577781943)) (node (node (lf 10805747853) (lf 918836583665713192) (lf 10805747853) (lf 10805747853)) (node (lf 1564855) (lf 1071972719723921428) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 936846590839504944) (lf 1876163) (lf 1876163)) (lf 3178765)) (node (node (lf 57728186064937) (lf 1117009267364134996) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311039013061) (lf 1098994320172548156) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388489) (lf 127556503011396) (lf 132506789388489) (lf 132506789388489)) (lf 3490127))) (node (node (node (lf 1409392645) (lf 100067102187574) (lf 1409392645) (lf 1409392645)) (node (lf 12550824083) (lf 8265042170506912530496) (lf 12550824083) (lf 12550824083)) (node (lf 1080978823360118984) (lf 96766418878476) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132506789224625)) (node (node (lf 647183) (lf 1008916280780783688) (lf 647183) (lf 647183)) (node (lf 1531963) (lf 9298240000213807661152) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 15839002732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121531563521933496)) (node (node (lf 12751995022) (lf 954873077803057192) (lf 12751995022) (lf 12751995022)) (node (lf 869299194305052832) (lf 14161313828) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258181) (lf 1044949474571255856) (lf 7047258181) (lf 7047258181)) (lf 3490073)) (node (node (lf 103915460059301) (lf 7379562420672666271798) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 1099005866588143720) (lf 1663051) (lf 1663051)) (lf 15906726059) (lf 3440993))) (node (node (node (lf 1105927) (lf 900819991971561526) (lf 1105927) (lf 1105927)) (node (lf 16443220133) (lf 8855392024062220468288) (lf 16443220133) (lf 16443220133)) (node (lf 102762974726248130400632852) (lf 936842190511226894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329415253)) (node (node (lf 12013707411) (lf 1080980471888609364) (lf 12013707411) (lf 12013707411)) (node (lf 1126004373065261226) (lf 14161084424) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16980386013) (lf 6494019617145101828134) (lf 16980386013) (lf 16980386013)) (lf 2072701)) (node (node (lf 1315106069458231330) (lf 837769597792239670) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 117111747322053) (lf 950360688256548912) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 130853829984306) (lf 15369543845) (lf 15369543845)) (lf 3227955)) (node (node (lf 8707709976289488437388) (lf 8265060179407863906358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601103884) (lf 6493992579054663139336) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 130307900154029) (lf 3244397))) (node (node (node (lf 73733) (lf 900827140340645946) (lf 73733) (lf 73733)) (node (lf 105015777091751) (lf 9298086864632337252424) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 129751902421006) (lf 1777863) (lf 1777863)) (lf 16980549861)) (node (node (lf 1237139) (lf 116559775957032) (lf 1237139) (lf 1237139)) (node (lf 1548461) (lf 950357387439915022) (lf 1548461) (lf 1548461)) (node (lf 123709622460577) (lf 127554489745446) (lf 123709622460577) (lf 123709622460577)) (lf 16779231470)) (node (node (lf 31338833174565) (lf 954868685662224448) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 1098994319501459506) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 134152767569976) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 4228177935) (lf 7379562422871689527354) (lf 4228177935) (lf 4228177935)) (node (lf 8707854109071898132676) (lf 6936768480020026228744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211051) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 107215269134376) (lf 1335431) (lf 1335431)) (node (lf 16107700401) (lf 9150512904345811009594) (lf 16107700401) (lf 16107700401)) (node (lf 1071970524325265550) (lf 127552476479496) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1657386792662171696)) (node (node (lf 909820592747806859) (lf 1080969471201902627) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 66524279136297) (lf 9298239989218691383372) (lf 66524279136297) (lf 66524279136297)) (node (lf 991321) (lf 855781796473192498) (lf 991321) (lf 991321)) (lf 13872496543863466164312)) (node (node (lf 14832377997) (lf 1080966172666970152) (lf 14832377997) (lf 14832377997)) (node (lf 35738356228145) (lf 116011094507580) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 936849889374437424) (lf 1892547) (lf 1892547)) (lf 3375377)) (node (node (lf 10994736881380117200906) (lf 1135030262943416416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119310502109321) (lf 116012436930622) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 1062977069367787624) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473749))) (node (node (node (lf 4630683653) (lf 107215270019136) (lf 4630683653) (lf 4630683653)) (node (lf 12416606373) (lf 7600977398250670227520) (lf 12416606373) (lf 12416606373)) (node (lf 1728595) (lf 6936804511016068513804) (lf 1728595) (lf 1728595)) (lf 1085498367919390896)) (node (node (lf 1006739465) (lf 1135017070347386952) (lf 1006739465) (lf 1006739465)) (node (lf 33539064487979) (lf 950337595827666952) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 93469494558756) (lf 1728715) (lf 1728715)) (lf 1121530463204868280)) (node (node (lf 15101075617) (lf 1080976068271767592) (lf 15101075617) (lf 15101075617)) (node (lf 581699) (lf 950360687585460262) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 127555160834096) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 130303739125901) (lf 8265006136212335362102) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 15839420524) (lf 15772262603) (lf 15772262603)) (lf 16846250155) (lf 3539297))) (node (node (node (lf 9597689991) (lf 927848737836482614) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675520901268) (lf 9150593972437638709312) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8117540287063797563540) (lf 96766553096206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13724936101522781798484)) (node (node (lf 5704425477) (lf 1080987068958376032) (lf 5704425477) (lf 5704425477)) (node (lf 68723839311931) (lf 950357387305697292) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810645) (lf 7010555472807673069606) (lf 1810645) (lf 1810645)) (lf 14020088513050138345532)) (node (node (lf 15369347237) (lf 954863188104085558) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 1062965522348212272) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 8707709980683172020280) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 7449485355) (lf 8265069186607118663734) (lf 7449485355) (lf 7449485355)) (node (lf 130305886871749) (lf 6494001586253917896712) (lf 130305886871749) (lf 130305886871749)) (lf 139104396091597) (lf 3285391))) (node (node (node (lf 4899282953) (lf 1008908582051905594) (lf 4899282953) (lf 4899282953)) (node (lf 135802102669479) (lf 9298113886230101524552) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023635) (lf 127553281785876) (lf 2023635) (lf 2023635)) (lf 2023543)) (node (node (lf 12282159239) (lf 138550008840232) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 1044951121556996110) (lf 1564735) (lf 1564735)) (node (lf 123709823778976) (lf 8560090984400371990570) (lf 123709823778976) (lf 123709823778976)) (lf 137455464202430)) (node (node (lf 26940786663433) (lf 1135012670757371968) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 116012436881464) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 1044949475376562236) (lf 66528037642281) (lf 66528037642281)) (lf 3227973)) (node (node (lf 1450033) (lf 8265006138411358617658) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 8560081958509419560968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449927759) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 116561319460904) (lf 1597579) (lf 1597579)) (node (lf 63225878470707) (lf 9298113878533520130106) (lf 63225878470707) (lf 63225878470707)) (node (lf 123709085573321) (lf 936826797213990924) (lf 123709085573321) (lf 123709085573321)) (lf 132507192107217)) (node (node (lf 13758472331) (lf 1116998271643877440) (lf 13758472331) (lf 13758472331)) (node (lf 8120705081) (lf 8855446074954330406990) (lf 8120705081) (lf 8120705081)) (node (lf 15101272265) (lf 12349341752) (lf 15101272265) (lf 15101272265)) (lf 13872496543862660726840)) (node (node (lf 120958896832652) (lf 918839882200645672) (lf 120958896832652) (lf 120958896832652)) (node (lf 1441187619047702584) (lf 1310815) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 7231970450385677025328) (lf 1925283) (lf 1925283)) (lf 3490065)) (node (node (lf 837764100167843978) (lf 7379535399074901999670) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035209) (lf 1044951125180874820) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 15839395948) (lf 1925227) (lf 1925227)) (lf 3473751))) (node (node (node (lf 11074084997) (lf 131954482970736) (lf 11074084997) (lf 11074084997)) (node (lf 16443138213) (lf 9150503900445091135552) (lf 16443138213) (lf 16443138213)) (node (lf 1728707) (lf 104463000387596) (lf 1728707) (lf 1728707)) (lf 111830139851395719213236274)) (node (node (lf 149534520999944) (lf 1080976073842098252) (lf 149534520999944) (lf 149534520999944)) (node (lf 67624059232299) (lf 950356287525617672) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321749) (lf 97867541135396) (lf 6510321749) (lf 6510321749)) (lf 16980599027)) (node (node (lf 352291) (lf 1008922871206674472) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1044951123167608870) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 6936804531906789441586) (lf 15906709733) (lf 15906709733)) (lf 3162407)) (node (node (lf 103915460010125) (lf 7527172402059630149686) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634004080183119200394) (lf 76974940848136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68726792478797) (lf 3309923))) (node (node (node (lf 10134610055) (lf 1080963977066709046) (lf 10134610055) (lf 10134610055)) (node (lf 31339772796967) (lf 9298276011418640646208) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 7231952417295469838350) (lf 729159) (lf 729159)) (lf 16980549875)) (node (node (lf 1220741) (lf 1135030264486920288) (lf 1220741) (lf 1220741)) (node (lf 1548475) (lf 116012436520972) (lf 1548475) (lf 1548475)) (node (lf 794719) (lf 8707655927592038826022) (lf 794719) (lf 794719)) (lf 1139548161054703804)) (node (node (lf 88859811120682653817520134) (lf 1135007173199233078) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 11811938352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 9002866893062316474424) (lf 16577798375) (lf 16577798375)) (lf 3178813)) (node (node (lf 7449600049) (lf 8855392018564662329398) (lf 7449600049) (lf 7449600049)) (node (lf 130306155323589) (lf 9002758780282980319240) (lf 130306155323589) (lf 130306155323589)) (lf 130307497500845) (lf 3539313))) (node (node (node (lf 13422895238) (lf 1135014320964337722) (lf 13422895238) (lf 13422895238)) (node (lf 135802505322663) (lf 9150666034429723279432) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 1071947981517602854) (lf 2023575) (lf 2023575)) (lf 16712130803)) (node (node (lf 1261038683465875464) (lf 918834384642424872) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4228341815) (lf 14161133582) (lf 4228341815) (lf 4228341815)) (node (lf 876647) (lf 101166478721066) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 57727112241161) (lf 1117002670294368328) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101460469257547055112) (lf 1098994319904112696) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 108807456308923179341512744) (lf 130854501072956) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293511)) (node (node (lf 532529) (lf 7527172404258653405242) (lf 532529) (lf 532529)) (node (lf 12322848423038629232654) (lf 101164197019656) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16175194343) (lf 3473789))))) (node (node (node (node (node (lf 1106053) (lf 11544059944) (lf 1106053) (lf 1106053)) (node (lf 7583703081) (lf 9150485882748046737466) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 936853185225015304) (lf 114912858300559) (lf 114912858300559)) (lf 1080995317913796814)) (node (node (lf 2885804043) (lf 918839888039215168) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651826838) (lf 8855392030659290234956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 855777398426681386) (lf 8120901717) (lf 8120901717)) (lf 16577880247)) (node (node (lf 1261056277933621256) (lf 1135007169977434152) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12819325111) (lf 950362885400789012) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 1044949474168602666) (lf 1892581) (lf 1892581)) (lf 3482023)) (node (node (lf 57728185999397) (lf 1135020367338766414) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 1044951124644003900) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 127556100358206) (lf 132506789404873) (lf 132506789404873)) (lf 3457357))) (node (node (node (lf 1409359877) (lf 136352529055784) (lf 1409359877) (lf 1409359877)) (node (lf 12550856883) (lf 7527172407557188288576) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353741) (lf 91268860657676) (lf 132506252353741) (lf 132506252353741)) (lf 132507057856721)) (node (node (lf 918828891447050372) (lf 954873083104755784) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136902151184567) (lf 9150666041026793046100) (lf 136902151184567) (lf 136902151184567)) (node (lf 778315) (lf 12751994942) (lf 778315) (lf 778315)) (lf 136905641107641)) (node (node (lf 12819030159) (lf 1116998268757737512) (lf 12819030159) (lf 12819030159)) (node (lf 106115691389105) (lf 1062965521542905892) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 104465416306736) (lf 1876069) (lf 1876069)) (lf 3408153)) (node (node (lf 97318390292645) (lf 8855274924974350483510) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 1728720) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 134155988795496) (lf 16040960235) (lf 16040960235)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 864791188308672547) (lf 11074183301) (lf 11074183301)) (node (lf 16443187365) (lf 9150512907644345892928) (lf 16443187365) (lf 16443187365)) (node (lf 64327135043605) (lf 10738581518) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 3422740499) (lf 1117005970372755534) (lf 3422740499) (lf 3422740499)) (node (lf 138001260109995) (lf 1044951121154342920) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369933) (lf 129753378816036) (lf 8389369933) (lf 8389369933)) (lf 2056379)) (node (node (lf 1466531) (lf 1117024657037197352) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 116012436766762) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 107764085456946) (lf 15906676901) (lf 15906676901)) (lf 3309867)) (node (node (lf 8707655931444491223180) (lf 9150485880549023481910) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249052438445024641036) (lf 114359947821064) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 139104396091627) (lf 3309929))) (node (node (node (lf 7305658333200028598407) (lf 864793393975787578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407757334) (lf 8265069196502723313736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974871) (lf 1071971070053826574) (lf 974871) (lf 974871)) (lf 16712114405)) (node (node (lf 188423) (lf 102266124582952) (lf 188423) (lf 188423)) (node (lf 1581245) (lf 950340894765252622) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348696) (lf 101166210285606) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16846348479)) (node (node (lf 1035927981061849222) (lf 900825490133680192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302181895) (lf 1044951123972915250) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 127555697705016) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 4228210703) (lf 9150666024534118629430) (lf 4228210703) (lf 4228210703)) (node (lf 130306960629957) (lf 9002776794681489833992) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007368015970476) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 107214866432040) (lf 1597573) (lf 1597573)) (node (lf 131954281685164) (lf 9298077849736501100602) (lf 131954281685164) (lf 131954281685164)) (node (lf 936862535504150670) (lf 107761266884616) (lf 936862535504150670) (lf 936862535504150670)) (lf 62129856913457)) (node (node (lf 11476787339) (lf 954870336271843392) (lf 11476787339) (lf 11476787339)) (node (lf 4362543159) (lf 9150593979034708475980) (lf 4362543159) (lf 4362543159)) (node (lf 794713) (lf 11812470832) (lf 794713) (lf 794713)) (lf 2039929)) (node (node (lf 12684894357) (lf 927843783054671912) (lf 12684894357) (lf 12684894357)) (node (lf 1581121) (lf 1098994317488193556) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 97868346441776) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 57727649128457) (lf 1135023665873649748) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 12617146428) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 129755526299716) (lf 136905372803273) (lf 136905372803273)) (lf 3375445))) (node (node (node (lf 2483134469) (lf 107214598930486) (lf 2483134469) (lf 2483134469)) (node (lf 102816619585683) (lf 8855337980866691924032) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069898670284) (lf 6789203536828359393292) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1085498367919587536)) (node (node (lf 13892706443) (lf 1080973874818842696) (lf 13892706443) (lf 13892706443)) (node (lf 34638710399027) (lf 9298276029010826690656) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810643) (lf 6494001601647080685604) (lf 1810643) (lf 1810643)) (lf 1121531563521802424)) (node (node (lf 12751913102) (lf 1008916274136809512) (lf 12751913102) (lf 12751913102)) (node (lf 869298094524989600) (lf 950356289538883622) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7047258149) (lf 1062963873080770608) (lf 7047258149) (lf 7047258149)) (lf 3522841)) (node (node (lf 95119232770189) (lf 7527136373262611120182) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 15570985064) (lf 5302231115) (lf 5302231115)) (lf 16846282987) (lf 3473761))) (node (node (node (lf 1006706695) (lf 900827140072210486) (lf 1006706695) (lf 1006706695)) (node (lf 16443023509) (lf 9150539929242110165056) (lf 16443023509) (lf 16443023509)) (node (lf 134704738771141) (lf 7231916388498450808846) (lf 134704738771141) (lf 134704738771141)) (lf 68727597867093)) (node (node (lf 945853788350218387) (lf 1117009268907638868) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1126003273486450858) (lf 950340894631034892) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1843421) (lf 93469628776486) (lf 1843421) (lf 1843421)) (lf 68727329366077)) (node (node (lf 10773348921001831055364) (lf 864791195556511798) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377215173) (lf 950362887279837232) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 7010609525898806263864) (lf 1892455) (lf 1892455)) (lf 3277107)) (node (node (lf 3288686631) (lf 8855355989767643299894) (lf 3288686631) (lf 3288686631)) (node (lf 114912724082885) (lf 8560027915313891016712) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091621) (lf 3309933))) (node (node (node (lf 335881) (lf 918841538850160698) (lf 335881) (lf 335881)) (node (lf 105015777091735) (lf 8265096218100487585864) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023641) (lf 6936768486617095995412) (lf 2023641) (lf 2023641)) (lf 16980549845)) (node (node (lf 12282159251) (lf 123156845821992) (lf 12282159251) (lf 12282159251)) (node (lf 16980091053) (lf 950360685974847502) (lf 16980091053) (lf 16980091053)) (node (lf 123709823844560) (lf 130853024677926) (lf 123709823844560) (lf 123709823844560)) (lf 16779231422)) (node (node (lf 22542605918217) (lf 1008911881190768704) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 14161428530) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642343) (lf 104466221613116) (lf 66528037642343) (lf 66528037642343)) (lf 3522881)) (node (node (lf 7449600039) (lf 7527136375461634375738) (lf 7449600039) (lf 7449600039)) (node (lf 8117504253868195217548) (lf 7010555456314998652936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211047) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 109964249595944) (lf 1597575) (lf 1597575)) (node (lf 131954281685164) (lf 9298086856935755857978) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912858317001) (lf 129751499767816) (lf 114912858317001) (lf 114912858317001)) (lf 1657386792662138928)) (node (node (lf 1155085) (lf 1080969474624847936) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 9298276018015710412876) (lf 8120639543) (lf 8120639543)) (node (lf 15101272277) (lf 846777895753318456) (lf 15101272277) (lf 15101272277)) (lf 13872496543863466164280)) (node (node (lf 103364831641740) (lf 1116994970222805032) (lf 103364831641740) (lf 103364831641740)) (node (lf 35738222010417) (lf 130856044986478) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892515) (lf 8560118009296671146032) (lf 1892515) (lf 1892515)) (lf 3408145)) (node (node (lf 102815948431499) (lf 1135039059036438640) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 1071972722542493758) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 1071984268622545000) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490133))) (node (node (node (lf 4630814725) (lf 112163273670732) (lf 4630814725) (lf 4630814725)) (node (lf 12416606357) (lf 7822338327135587500096) (lf 12416606357) (lf 12416606357)) (node (lf 696403) (lf 101164465455116) (lf 696403) (lf 696403)) (lf 1085498367650955440)) (node (node (lf 3288457229) (lf 954875282128011340) (lf 3288457229) (lf 3288457229)) (node (lf 33539064487963) (lf 950340894362599432) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056403) (lf 7010555471708161441828) (lf 2056403) (lf 2056403)) (lf 2056315)) (node (node (lf 15101075617) (lf 1117004865827602472) (lf 15101075617) (lf 15101075617)) (node (lf 614467) (lf 950362886608748582) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 129754184122416) (lf 7852564549) (lf 7852564549)) (lf 3260709)) (node (node (lf 97318390243469) (lf 8855301946572114755638) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 1099009165123027054) (lf 13758980235) (lf 13758980235)) (lf 15772246187) (lf 3162467))) (node (node (node (lf 10134560903) (lf 954870335600754742) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675118133396) (lf 9298167925027583557696) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9003002018649834406036) (lf 6789203537927871021070) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104933028083)) (node (node (lf 1243039678052057092) (lf 1117015863829921888) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 173727132655674) (lf 950360685840629772) (lf 173727132655674) (lf 173727132655674)) (node (lf 16980353229) (lf 7231916401692590342182) (lf 16980353229) (lf 16980353229)) (lf 14020088509751603462204)) (node (node (lf 1026915284114751620) (lf 1008906383632629814) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 1098994319367241776) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 9002857885863061717048) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 4228259879) (lf 8855364996966898057270) (lf 4228259879) (lf 4228259879)) (node (lf 112713566560397) (lf 6789149491433807593480) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091565) (lf 3457393))) (node (node (node (lf 9195012228) (lf 1008913531397734458) (lf 9195012228) (lf 9195012228)) (node (lf 105015642841255) (lf 8855446071655795523656) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 11007164452) (lf 1728663) (lf 1728663)) (lf 8121147495)) (node (node (lf 3825393685) (lf 837769590141796392) (lf 3825393685) (lf 3825393685)) (node (lf 35738356244535) (lf 1062965520066510862) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 97867943788586) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 57727649128487) (lf 954873083708735560) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259987013) (lf 1044951124375568440) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 13960183868) (lf 62129453998121) (lf 62129453998121)) (lf 3293509)) (node (node (lf 4362477609) (lf 8855301948771138011194) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898083468) (lf 96766150443016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503521126143666995278) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 123156241842216) (lf 1597587) (lf 1597587)) (node (lf 11289668611578869858322) (lf 8855446063959214129210) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178595529) (lf 78074720927756) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107185)) (node (node (lf 112711552835723) (lf 1116999922857476160) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639529) (lf 9298167932724164952142) (lf 8120639529) (lf 8120639529)) (node (lf 16711950553) (lf 855787294031331388) (lf 16711950553) (lf 16711950553)) (lf 13872496542763149099064)) (node (node (lf 120958896734348) (lf 927847081589604392) (lf 120958896734348) (lf 120958896734348)) (node (lf 1441187619047702576) (lf 950350791846445092) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 936852088397725744) (lf 1990851) (lf 1990851)) (lf 3522833)) (node (node (lf 1053944578930204834) (lf 7527109351664846848054) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107668906121) (lf 1062965523690389572) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 15973613678) (lf 7449976939) (lf 7449976939)) (lf 3539287))) (node (node (node (lf 13221568645) (lf 136350985904248) (lf 13221568645) (lf 13221568645)) (node (lf 16443138197) (lf 9298077853035035983936) (lf 16443138197) (lf 16443138197)) (node (lf 1990867) (lf 13959790604) (lf 1990867) (lf 1990867)) (lf 16443662515)) (node (node (lf 149536802717708) (lf 1117004870861127756) (lf 149536802717708) (lf 149536802717708)) (node (lf 34638576115755) (lf 950357387037261832) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 101166076067876) (lf 6510321741) (lf 6510321741)) (lf 16980599019)) (node (node (lf 417827) (lf 1080980466318344232) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1062965521677123622) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 7010591508201761865778) (lf 15638241477) (lf 15638241477)) (lf 3326247)) (node (node (lf 130304812884133) (lf 7600959378354602573878) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 78074452492296) (lf 1679437) (lf 1679437)) (lf 68727060930637) (lf 3342691))) (node (node (node (lf 11208351879) (lf 1080971125167358006) (lf 11208351879) (lf 11208351879)) (node (lf 34638307680295) (lf 7822338331533634011208) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 9002839848374808018958) (lf 974937) (lf 974937)) (lf 16443662549)) (node (node (lf 14295408773) (lf 1117024662070427760) (lf 14295408773) (lf 14295408773)) (node (lf 16980091067) (lf 1044951121422778380) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 96768163708966) (lf 778319) (lf 778319)) (lf 1139548161054572732)) (node (node (lf 127005875298439) (lf 900822191598796858) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 950360688390766642) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 104465953177656) (lf 15638257863) (lf 15638257863)) (lf 3244349)) (node (node (lf 7449485327) (lf 9298113876334496874550) (lf 7449485327) (lf 7449485327)) (node (lf 114912724033677) (lf 91268592222216) (lf 114912724033677) (lf 114912724033677)) (lf 139104127393965) (lf 3359091))) (node (node (node (lf 13422895236) (lf 900825483422728227) (lf 13422895236) (lf 13422895236)) (node (lf 7010591510958326464662) (lf 9298239987019668127816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004269683425430) (lf 11141382182) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2040055)) (node (node (lf 1261056275651919880) (lf 954863182198259752) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953575611) (lf 950349691261059092) (lf 12953575611) (lf 12953575611)) (node (lf 942187) (lf 103365502009386) (lf 942187) (lf 942187)) (lf 3293443)) (node (node (lf 31339370061861) (lf 1135017068803883080) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101532535098123534344) (lf 14161477688) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807751456828358694338600) (lf 134153036005436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408201)) (node (node (lf 7583834161) (lf 7600959380553625829434) (lf 7583834161) (lf 7583834161)) (node (lf 12322920488879339945998) (lf 7010609499510527197192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 132507192058063) (lf 3506557))))) (node (node (node (node (node (lf 1138821) (lf 13087637544) (lf 1138821) (lf 1138821)) (node (lf 7583834161) (lf 9298059835337991585850) (lf 7583834161) (lf 7583834161)) (node (lf 131405666967695) (lf 9002866866674037407752) (lf 131405666967695) (lf 131405666967695)) (lf 1974385)) (node (node (lf 9597722763) (lf 918841539252813888) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 9150539935839179931724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729173) (lf 1071950180540858410) (lf 729173) (lf 729173)) (lf 2023655)) (node (node (lf 3959644179) (lf 864793387331960872) (lf 3959644179) (lf 3959644179)) (node (lf 12819325111) (lf 1044951121959649300) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 13960036394) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 57727112224777) (lf 1008922876307046484) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 1062965523153518652) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 130854635290686) (lf 136904835915977) (lf 136904835915977)) (lf 3359055))) (node (node (node (lf 2483101701) (lf 138549404860456) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 7600959383852160712768) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 936842190377009164) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856689)) (node (node (lf 1171471) (lf 954873085252239432) (lf 1171471) (lf 1171471)) (node (lf 16711688377) (lf 9298276022413756923988) (lf 16711688377) (lf 16711688377)) (node (lf 680011) (lf 114362363936836) (lf 680011) (lf 680011)) (lf 136904835801273)) (node (node (lf 10738647182) (lf 1135012667535654952) (lf 10738647182) (lf 10738647182)) (node (lf 106115288670369) (lf 1071972720797663268) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315726437) (lf 936856486444302384) (lf 7315726437) (lf 7315726437)) (lf 3424537)) (node (node (lf 97318390292621) (lf 9150422830154240180278) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769480) (lf 1062977069569114216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 130857722298476) (lf 16846266603) (lf 16846266603)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 864791194952532022) (lf 13221666949) (lf 13221666949)) (node (lf 16443187349) (lf 9298086860234290741312) (lf 16443187349) (lf 16443187349)) (node (lf 102762974726248130400632900) (lf 90169483231246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007157)) (node (node (lf 3422773267) (lf 1135020368882270286) (lf 3422773267) (lf 3422773267)) (node (lf 855787295844221098) (lf 1062965519663857672) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305045) (lf 130852890460196) (lf 15101305045) (lf 15101305045)) (lf 16846315707)) (node (node (lf 1351717) (lf 1135039055815114792) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 14161362986) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 13960101938) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 8707709976289488486540) (lf 9298059833138968330294) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 10738532360) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132507057873069) (lf 3342697))) (node (node (node (lf 1122313) (lf 878307492936286266) (lf 1122313) (lf 1122313)) (node (lf 105015777091763) (lf 8855365006862502707272) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038938879508502) (lf 13959806990) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712114389)) (node (node (lf 450583) (lf 105564659515432) (lf 450583) (lf 450583)) (node (lf 12953559213) (lf 950349690858405902) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818520) (lf 103365233573926) (lf 193520556818520) (lf 193520556818520)) (lf 16846282943)) (node (node (lf 1035927981061849222) (lf 918839888643194944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 1062965522482430002) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 129754720993336) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 7449600043) (lf 9298239977124063477814) (lf 7449600043) (lf 7449600043)) (node (lf 130305886822541) (lf 93467615510536) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007367613317292) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 105557411561507) (lf 1138823) (lf 1138823)) (node (lf 16107577516) (lf 8265069188806141919290) (lf 16107577516) (lf 16107577516)) (node (lf 1071971074416656526) (lf 1044949471886901256) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 62129722695729)) (node (node (lf 13624270987) (lf 1008911880586788928) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023607) (lf 9298167931624653324364) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 828760198708920370) (lf 8120901705) (lf 8120901705)) (lf 66528440393833)) (node (node (lf 14832378005) (lf 954865381221548072) (lf 14832378005) (lf 14832378005)) (node (lf 35738356260921) (lf 14161182740) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925351) (lf 6936804530807277813808) (lf 1925351) (lf 1925351)) (lf 3293453)) (node (node (lf 57728185999369) (lf 1080987067414872160) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 14161510460) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 130855037943876) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391829))) (node (node (node (lf 4630618117) (lf 107214867365946) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273685835922) (lf 9150485886046581620800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898670280) (lf 7010564465713276665868) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085498367919587504)) (node (node (lf 13892706439) (lf 1117002671837872200) (lf 13892706439) (lf 13892706439)) (node (lf 34638710399019) (lf 116010825539640) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810635) (lf 8560036937906308562980) (lf 1810635) (lf 1810635)) (lf 9187586568371679461560)) (node (node (lf 1581217) (lf 1135017065582231592) (lf 1581217) (lf 1581217)) (node (lf 1597507) (lf 792724800258048038) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 1071971072335527984) (lf 7852630117) (lf 7852630117)) (lf 3178789)) (node (node (lf 130303739125925) (lf 7600923349557583544374) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181279307) (lf 1071986467847127148) (lf 7181279307) (lf 7181279307)) (lf 16040943819) (lf 3490145))) (node (node (node (lf 4764803079) (lf 918834390481076278) (lf 4764803079) (lf 4764803079)) (node (lf 846777896962130068) (lf 9298113881832055013440) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 134704470204565) (lf 936845489046159374) (lf 134704470204565) (lf 134704470204565)) (lf 66528306045013)) (node (node (lf 1220629) (lf 1135023667417153620) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078634) (lf 950350790235832332) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832804045) (lf 6789194543922755797030) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675347548)) (node (node (lf 1315106069256880132) (lf 900819992575541302) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 117111478853765) (lf 950367285326413872) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 7231970454783723536440) (lf 7449944167) (lf 7449944167)) (lf 3309875)) (node (node (lf 4228259883) (lf 9150503894947532996662) (lf 4228259883) (lf 4228259883)) (node (lf 130306155323595) (lf 90169080578056) (lf 130306155323595) (lf 130306155323595)) (lf 132507057823949) (lf 3342701))) (node (node (node (lf 598025) (lf 927848738104918074) (lf 598025) (lf 598025)) (node (lf 135802505339063) (lf 8855392028460266979400) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777815) (lf 96766955749396) (lf 1777815) (lf 1777815)) (lf 16443547861)) (node (node (lf 1237127) (lf 131952938975272) (lf 1237127) (lf 1237127)) (node (lf 2072765) (lf 950362884998135822) (lf 2072765) (lf 2072765)) (node (lf 1013430876934635680) (lf 8707655929791062081578) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 16779165886)) (node (node (lf 57727112241189) (lf 1080969475228827712) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 950362887816708152) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642341) (lf 936856487249608764) (lf 66528037642341) (lf 66528037642341)) (lf 3547567)) (node (node (lf 7449403407) (lf 7600923351756606799930) (lf 7449403407) (lf 7449403407)) (node (lf 8707800064226900869260) (lf 7231916385199915925512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211023) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 112163272884264) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 8265096210403906191418) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 130851011411976) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792527921200)) (node (node (lf 1207006482449645572) (lf 1080969471201927232) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4362543145) (lf 9150539936938691559502) (lf 4362543145) (lf 4362543145)) (node (lf 14564368585) (lf 882806692772347960) (lf 14564368585) (lf 14564368585)) (lf 13872496543863466033208)) (node (node (lf 120957017686156) (lf 1135009369000722472) (lf 120957017686156) (lf 120957017686156)) (node (lf 11806208975238779568176) (lf 1310803) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 101166881374256) (lf 1990891) (lf 1990891)) (lf 3440913)) (node (node (lf 129205167038635) (lf 1135043457082949752) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668971721) (lf 14161526846) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117024664621465800) (lf 15570960488) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3539285))) (node (node (node (lf 9463472261) (lf 123156846370912) (lf 9463472261) (lf 9463472261)) (node (lf 16443187379) (lf 8265060184905422045248) (lf 16443187379) (lf 16443187379)) (node (lf 942163) (lf 103363488743436) (lf 942163) (lf 942163)) (lf 1085497268139327664)) (node (node (lf 3288457225) (lf 954875284275494988) (lf 3288457225) (lf 3288457225)) (node (lf 67624059232307) (lf 950349690455752712) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056395) (lf 8560081973902582349860) (lf 2056395) (lf 2056395)) (lf 8389615675)) (node (node (lf 303139) (lf 1135019264605519912) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 950367284655325222) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 130853695766576) (lf 7852564517) (lf 7852564517)) (lf 3309861)) (node (node (lf 130304007577765) (lf 9150449851752004452406) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772278987) (lf 15973638254) (lf 15772278987) (lf 15772278987)) (lf 9224444023324234301610) (lf 3195235))) (node (node (node (lf 11208302727) (lf 1008906383028650038) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675520786580) (lf 9150666030031676768320) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9002984002601856041108) (lf 97866064740366) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16712114419)) (node (node (lf 1220755) (lf 1117015865977405536) (lf 1220755) (lf 1220755)) (node (lf 173731159187514) (lf 950362884863918092) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810637) (lf 936845490656772134) (lf 1810637) (lf 1810637)) (lf 139105067245805)) (node (node (lf 3691323431) (lf 1080963977670688822) (lf 3691323431) (lf 3691323431)) (node (lf 8412670172896167502018) (lf 11811840048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 103366441533496) (lf 7449927719) (lf 7449927719)) (lf 3473719)) (node (node (lf 3288653839) (lf 9298086854736732602422) (lf 3288653839) (lf 3288653839)) (node (lf 130305886871693) (lf 7010510420318724866056) (lf 130305886871693) (lf 130305886871693)) (lf 132507057627309) (lf 3482023))) (node (node (node (lf 109960357789828) (lf 1080971125435793466) (lf 109960357789828) (lf 109960357789828)) (node (lf 135801968418983) (lf 9150593976835685220424) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023623) (lf 765703206855852070) (lf 2023623) (lf 2023623)) (lf 8121147447)) (node (node (lf 3825393673) (lf 864791188308672552) (lf 3825393673) (lf 3825393673)) (node (lf 4362592315) (lf 1071972719321268238) (lf 4362592315) (lf 4362592315)) (node (lf 876645) (lf 7010591503803715354666) (lf 876645) (lf 876645)) (lf 3227907)) (node (node (lf 31338833174537) (lf 1008916279237279816) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 1062965522885083192) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 127555966140476) (lf 66527500509225) (lf 66527500509225)) (lf 3342661)) (node (node (lf 401449) (lf 9150449853951027707962) (lf 401449) (lf 401449)) (node (lf 1695823) (lf 97865662087176) (lf 1695823) (lf 1695823)) (lf 16175194347) (lf 3416479)))) (node (node (node (node (lf 7158066364012550996100) (lf 123158389325864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920815357227327522) (lf 9150593969139103825978) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353743) (lf 855771899526365196) (lf 132506252353743) (lf 132506252353743)) (lf 132507192074449)) (node (node (lf 11610988677) (lf 1135014321366990912) (lf 11610988677) (lf 11610988677)) (node (lf 11511308769138242404392) (lf 8855446078252865290324) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711885001) (lf 12617777212) (lf 16711885001) (lf 16711885001)) (lf 136905775554745)) (node (node (lf 10805764239) (lf 954868679756480552) (lf 10805764239) (lf 10805764239)) (node (lf 1441187619047669808) (lf 950360687451242532) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 9002857881465015205936) (lf 1990819) (lf 1990819)) (lf 3277077)) (node (node (lf 1053936882281627786) (lf 7600896327959819272246) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769540) (lf 1098994320709419076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 16376266868) (lf 7315742763) (lf 7315742763)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 136352529481848) (lf 10000375941) (lf 10000375941)) (node (lf 12685090981) (lf 7822347334334842257472) (lf 12685090981) (lf 12685090981)) (node (lf 1728659) (lf 127552744914956) (lf 1728659) (lf 1728659)) (lf 16846348531)) (node (node (lf 149536802717704) (lf 1135019269370642508) (lf 149536802717704) (lf 149536802717704)) (node (lf 105016045559987) (lf 950360685572194312) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389402717) (lf 103365099356196) (lf 8389402717) (lf 8389402717)) (lf 16980598971)) (node (node (lf 1351843) (lf 1080987063388209192) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 1071972720931880998) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 8707691962986127622194) (lf 15638241445) (lf 15638241445)) (lf 3162411)) (node (node (lf 130303739076749) (lf 7822320307239519846454) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 81372987424776) (lf 59928551710789) (lf 59928551710789)) (lf 13429788193594314408036) (lf 3178857))) (node (node (node (lf 13355835527) (lf 1116999922186387510) (lf 13355835527) (lf 13355835527)) (node (lf 93694038668630720082395158) (lf 9150503904843137646664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729111) (lf 103363622961166) (lf 729111) (lf 729111)) (lf 139104933028069)) (node (node (lf 1745045) (lf 1135039060579942512) (lf 1745045) (lf 1745045)) (node (lf 12685107373) (lf 1062965519932293132) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 97867675353126) (lf 1843297) (lf 1843297)) (lf 1139548160517701820)) (node (node (lf 100066766635142) (lf 954865387127341114) (lf 100066766635142) (lf 100066766635142)) (node (lf 8412670172895966150788) (lf 950362887414054962) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 107764488110136) (lf 15638257831) (lf 15638257831)) (lf 3277117)) (node (node (lf 4228210727) (lf 8855446061760190873654) (lf 4228210727) (lf 4228210727)) (node (lf 130306960662733) (lf 6494019600652427411464) (lf 130306960662733) (lf 130306960662733)) (lf 9298240007368016167116) (lf 3228021))) (node (node (node (lf 1138699) (lf 900825489529700416) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 9298276015816687157320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 792727003643379754) (lf 1777753) (lf 1777753)) (lf 16712130791)) (node (node (lf 1261056277933637652) (lf 1008906378532012072) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953575611) (lf 950350790772703252) (lf 12953575611) (lf 12953575611)) (node (lf 876611) (lf 104465013653546) (lf 876611) (lf 876611)) (lf 3318163)) (node (node (lf 26940786647049) (lf 954875282731991116) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532535098123517960) (lf 950363987596787772) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807751488355205487591464) (lf 936856487383826494) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424585)) (node (node (lf 925745) (lf 7822320309438543102010) (lf 925745) (lf 925745)) (node (lf 12322920488879339913230) (lf 936852085713371144) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16175194319) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p27671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a2753c4d108a93a9610581fb1a2d1d563f487549d4703fc750c7ab1d331fa4393467f8b7a36a233dc67f0cf6148a73dc4cd1d1d1f7e73d831a854b1f8c3ef407d854a19f403e88e71d321ab42378e9a9d3f0ec474ec5ff08153a6e0978e969d3301f415388e69d2f0c0c0944e958d861b042914e938d8a0c243794e9185b60472747c43908a93a2e1a584509d1310e42284e8389b2384a739c7b10f5d399626c86d89cc713542d286191c71396e35c8e1385de1b721c2c0a7025901f6186820b070a19f40fd82a51c261aa42c6807c870b19f40fd830d054a08546468b591c261aa472d847d070a01f272dc12101e21bb469288e30d8a0bd44724385870a34c272bc0ef06da11f2709c49f00fb23a40378bf500f701ec002807c97c307ec18e48ef8b12395a403c28d063d197e2ac853b1c25195605380be854b195447681310549195632a84bb097e3a0a32ac48d09b613943d487af0fee1ec43fa876b0caa398c3238be111ce197c4778e8d11ca201c7328e731cb60b2411282f911c53a1632b86650a4539ce1468e8711c5396e4778be1100a239a403c2f3060e238c146880583fa0c7a32acbe111ce19f43238805100e1954479865f1d1e1bb232fc6b50d8a1b4416988e48cab19f432a865f0d723a125f0c12f054b39cc74482f31cca2f844738e5b0652239415282fb11c52f865f08e65193d2f8674482f30cfa3994402866317c223ca744ce8911ce191c331866711e623ac25f8db70f521fdc3fa8e8b1d1f0c244728e8d8d6e0b4c3684e8b9d12239c33e8e65100a32745f0c2d311ca1b1416586f317c204aa744ce6506060a9c1944e87844a0b22742c6eb1cdf17dc2fd852286030c047374e8391d619844794725890e10d43924e819b6e39fe18d8e7d8f5e39ee3d8876a9cf3127c2c686b08ba713542e986de9cef1a04078822505460a0273ac3051cdf03c40944e659cca199c4754e659cde191c7328e7391da39c62668de09cdf191c0988e6511d939b61b483a69ccb12ec16882ef05b63992735c7f70fe939a63d48db69ccf1334278478f86fe1e3c3bec7f70ef9399647988e50d6e1b446e98db69cc7198c4794e618fd21e4272fc4350902112c72ecdd51b6d1c9622580ff0f1e1fdc3924e5b8d8a19f417f86ec9cb31b442728dd39ba61fd272bc67d0b06148c36185f70dd5395632a865f0a45394e26584f09ca3019c05f4e4f8f5e1ec43f6414d806a0532726c49709a6114a725c4cf0696114a724c29b0926040a723c08917bd39162b3856508f9390e3628e418d121bb20b2c1410ace059271fc51b0a1e015c0b14e3d8fda1cae3d8872a9c771d243974e398a76178a3f0c00501491cce3f087329c6f127c23e4e358b560672719c55f1bd538c602e814504ea057a717c05b08f91c1e235846d0e0d1d7e3e9875e9c5b1ae436e4e2b811a067a1a4c33107820d223bac7a50ee938a639d872e829f04dc0a743e987ae0fa425c43d587aa12e2713c5550af938962cf85c29c470c941094e198c123862710c36d003d387e1988445068d38760a2850f0a2e059c008822e9c370514007801702ce14441174e198b3a16fa70bc6070bbd385624b847c9c2718642c94e11805a383e09b852d029d059603181649bb3011c6ec46ab8d5611b435947c38fc61f0a37ac6f50005383609c825b043d1f863f1875c8b6716cc25c435f866e0f9c1af43e5866214d4222834887a70f941e984b88e931fc43a4472d82061c26384872c8dff12dc1f846538ca6035437f87e08db71b6c25886e29c170cdc1af47cf82be0584007850f03451c0e38187ce8e771fc439d47bd8a061c0c3de4e098bbe381e2d385a909710fd6291801f02ba148c00f868b01e60a120aac13f1c0e0554282850707e9381e002800702c6143c0cf42d58eb60b52702c5ab033d1d36061821c8df71bec3a64e038e7e1d6a700c13f02a937fe19b80490a960d6a390c3370092152c1ae46ff8dfe1c8239fc7f10e7d0fd60b1800f033d0fbe1fa84af07dd37f62e18dfb812e1f34387c7a50e1d37e624b8df789a611526fac70d0ee71f8c3b94df38106025a6f8c13f0092152c0aa4def8f9637b63f187329bd701740b147b98a6600c40a746f98df21ee42814be1811a2f7e2d8819e8bcf131c24a84ee8bcb179428385e697af0cfc605430f9aea0c3c6c14945928e2514326893c97a32f5c5e88bdf03aa2f825ebcdeb17ae073c5e94deb83be07345f64de985d6054406d82569bcf024425c4de5811e12e26f1c08d0b56068a3f5c31f0f031f9c3f487668e0f13ac37584b708151c163f587ed0e0a1c1c3c0872b06fa118c08045998fae1e022cbc5990a0a165a5e6c17502d22f326f0c49d09e1377e20b83b108190e461c8838308f937762d886049bb716cc0cf43a98d921b1c29143a3875211ac1d14dd9866e113c2a3835e8b5b16bc2d684b89baf0edc25c85ad082537563d485818fee1e3a2bfc58109ea15fa6e9c7f70f5137461d683c49b9f0ee42094dcd88fa1b9425c478b8e0e1e2a6e5c369076210542064dc986d210426e3c6c50ddd37165e98be902f22fca6e1c5b1034537060cf85b30b6a12e26dfc59f0b7d36f6075812c9b7717242ec85229b73124c14a86969b6f136c24084bb09c936d625e83c49b67136c24684e69b6312f46d7c4db09c312342704dad811612e26d5c1370299) (q (ReplayFast.packedGroup 6 0x25ac25d8db70f561fa43bf876f12ca01ec3c88c11067e259c20c896906c60df40c5820b1df11dbe148894d0d0239e238ec07d09ca0a444a6806d12da25bc6d982050f661dbc38e8973817e1c9e05386b386162392272c07d00da25b424684db1c0a2fec03d849f0b1a1ac43598681129a039c6b0810312d61c9c33087e912e61eac25f84e49c0b01f4036848d12de08546d982050f5638146898be916961fa424f83870e4e040c07080e708fa1a044a644558932134c21c80df08a93cb64b686190cd23cb2798c5bd1b353cb626d848d12e612fc27282a3129a039c14487ab0fd21c9c0818f2380da01f222ac66708a9396e07384e1891a136c27081029ac312343968db690670ec41f8483189b603ec270c7270fd21eac270472d8e5a1eca3d7c58d0d5119a626c86631cb518664b6807d12e218643348973097e3c8c79984971e6e25aa334c97112da01f426c82ef0cd2259479084bb097a25ac4b3843901be19b422c86b907a61b82334c8311dda25ac4b682ef09b20aa403e8971053a12346db87af0f621fb433486891e6120c64b6897100fa11b424b896b05de136414e848d1b6e1ebc3d887ed1e6219a64b785730d3a191c7164659806e01d230cc07d12e225b4334846d1e722594250861912e612fc790461989a601f44b289710aee0a74796883110661ae437586590db2186430d8d609e7301f44b8896d092e25ac79c846d00fa0a74798896f041a07e468b4f399e6e25ca799c4bf1e6e25ac21c8f3900fa0a7424684db09ca1ebc3d587b10fd21fb43938f329e6f12346db87af0f561ec43f487ed0e4e3cda334c96d12e219a44b9807d053a2df425f848d09b613943d787ab0f621fa43f687271e6e25ac2698f390d2e1a7423280ff0206033c0c384531be232f279cc4d30c8e037c22a4f37853a1934799c69708ca3c02334c9711e663bb44b546598cd219647374f339e6601f279ac6b91c813cce26c829d091a3ccc4b785731b6e1ebc3d887ed0d3a191c72d4f339e6220c441986b909b20bbc371c6e30b8a1b7a798c83110663cbe35c86eb0d72136417786e30dba196c7374eed89a610e406f8eec8b8b171476b46e38b9a19ac3714f2d92e201f44b285770b2e3592795c36908f90e261c4847c9e530eac04a83f08843132421084ee8f2b1e543fe4791890610d43bf879106fe111c2b586470d551df61b18dd106f61df43c14f278a7e164a792c15719cd3c8e4b28f2189b613843d787ab0f621fa43f687271e1b124c14e80730aee3c3278fc4db09c93c76264841707d53c6e0678e8e8d771af435d85229e331fa43bf4f179d4203ea78ac7270fd21d9c18d4f0d9e1a040a3a5c7e30e953c4e727869a9e2310fc23e4ea580e23a92149c2931e1f19dc34d4e4186163902224c435089111462288e8b069a178a786c4650d353a9675280bf0efe1fa438b4f0b8f0e1c4a5f6c49917d9398e73186da9e130a2c101831e9e0f19f43564f058eaa099237ec0030f4a1bf25efc14317bd3c0e29d85229e0301b40814eff831e2f3a77ec3691d391e563d887949df71dbc38e4ef980fa01ec0368bf49deb03ec779ce990e2d1e1e40087869de3198c36e4e87807201d216ec6bf05ba3a1a702c07d00f601b45f441058286381207dc10508be03ea773c2651dbf1d4c3b14ec39d321d9a5f6c43917d93a9e22f845d04c93a2e21c8e8a9c9710e47254ea58aee123c038836306f937263d9876d06411f563eb87d49b8b11bc23d86ac996b19f43764bed8cc23a9a479cbed19a605b465a48f199b2063c6e247f5883a37223a3c7d70e8d09fe13f87f480fb01f40988ee691db39ac3b248eb89263bc2473cea50d2d01f603e812f1dcd2396078812c91c711e423b828080fb01f447888ed0916136c47388e305a20bbc47984bf09ca1ebc3d8876b11d63bd447248eb85b6238a474c3b10971238e03e88f111da239c24584db1dbe3bcc47288e311e612fc16986b709ca39643d986470c9a1dbc475871d0872134c06f845508de125c474812d023a01bc05380950175238e76188e29def1dac3d887af1b653bd614d8ee49de7238c76f86c51d0d3bc607f8e3d0d2d09fe3fb87e484fb09f423d827e9d871a247614eef886a19342254eed8cda1152775c2d30635390e1838e429dd303c418581289dcf238c0788edf02513b9617b831a9dbf0c2c4714ea58b021f92471cea505ca238a72cc4db091612fc72c4df9887237e2471cea5025e238c4768edb899a3a5c23784f091c73a940978edb11e601f447888e30cee136c24584bf09ca1ebc3d887ed1dca046476f8db89dcb01f4478848b09b63b6c47984bf09ca1ebc3d887ed11c619dc26988eb0c9a36e2771c435067e111a3a9c8010ea53b863f286969dbf3b6c479807d11e2193406f88ea9dbb136c3f387e90f56139a76dcea51db31ae476a479990021e642334ed78d061a1c2914ed5825e3b4e74b83031da311ec3764ecf842e098a766cdb31d9739f418f4ea591c601f415488f11d4a239a6fbc4391bed3b262138ec7893613b23b6c76f0ed91f7e3d782d30fbd3b160fd831e9d871ae43764ec180de040a75fc06f17f53a961478ea511cd3af61d8840a9d770c240944eb9891e3ade2b8869a9d6b025405e4eb3887a12e2758c55f0b253abe264842509d93ab623180fc9d5701bc07e44e38912138a754c47b05fa) (ReplayFast.packedGroup 6 0x11c705500f80de13822aec4c10895156e2ae855b08f92a862468aa0a01b13041e48ef90895402e20a83eca0133a8c6d8500781ce03fa802c33f0891400e24987a31d321a6c23280fe92cf0b244b382c6a003001c0cf4fff867e3e9a7fec41f09e53fee0d981049ff3065c2914ff7890a3fd632684c31efd23ae07388ea9fe710942794ff1893613c27f7ce6b0da20b4408c40dd869e03744b84fed9fb20e7a7f5c29d00da03ea7f4c64d0d2d1c7633e86ed0e3a1bc27f3c00700ed3f962f486ee80071ddc0014fe380da02fa7f0c08d003d3f7e0ff80be8f7b1ef403480028f3b1e742be45038a061dc2780c29d1e013f76044819e9fb7015c32c4fd9807a382a7ebc33b09713f563fb8e4f1b6d3f4e03880be9fa31ecc77d80be9f9f198c7e04fcd8c9a3d4a7e5c47b02593f2603785711c793f1e25c82cb1f8b16d4048819e9f87191c7e0c6b909b20ba436e4fbf8a823ef62d285229f771b141644fb98e56040a7dbc29100f93ed67918d609f6701b43e94fb1829e3ebe3bb873898df34a42228c6e9f5b180c30085229f57150c1ad4fa9815a049a7d3c4c11ba23be42234fa580a602c27d1c33d07e53e861da83f29f3f39cc78f4f9d8d8a1bca7cdcf7902393a7e20c8e9e9f330da420545cd8ffa39cc6d745c58b9a17127cbc3ad0f353e5625d8481067e3a2a7c9c35d0a860fc27c8c05d02cd3e3e35c86d89f1b3dbc3704f2d8d7e3cb27c5c6b91f1319f43754f878762104a7c2c54b1c153e0e1b4842c9f030cfc3be43c5867a0f123c7c33f09821e3c2244f7f91ce112a7becea31e3d3dee1f4811a9ef3010c1ad47958f2a1b3a7bbc08701493d26266811a9d5b10747a4437f86fe0df42228eac89530f2425486ce9eeb091c12081189e6f136406f8f369ee703c4344830b05013d46248864708b20cf41bf8f5106f53dc623181029edf12dc1f94f6d807a01da7b5c68906161bca2d4c2e10d7e16a27b4c05300ed3d9e1848f658d8a1bb22d4c6df0dba12e42a085a90bc51a16232869684531a1411486449ec736b40524f61876e17e42054f5f85920b1c364896e9ebb1674293857b0b821e963d287c09eb70b1425c4e3d9e7a38f47874f59807201da7abc6c5097114462888670844f03b41134f3f81363cfa7aac08d17bd3d4e79e8e3d1b713d46231869102053d3e231837a9e37191c78d4f4d8b5a10241dd4f0f852a3c3a7a5c0f106161a241424f4986d210327a3c4971dd93d162f486f298cb17bc0558c649e870bbc3704f418cfa1ac279fc3b507d93cf6073829502053cee185812c9e730d8c1fd479d8f3a1f023e8c03d06b103ce07987d09e6f0bbc08e4f339c16150c2a386e09e5b0b843704efd897619346eacdb71baa111a77cc7850f253b8605383fc9d1711242c087a91e3d1e2e3c587d89cbf037c3384e479c8e1bca72dc0eb003d39362de86129c8f17a41ff4227844e033271ac54706b538ce053836307fd1c96243864d0986112c392858108ca3b82715c3ad07f538662968daa9c0b12ec3268deb9e3e37542254de381d603326edc56302cd37062d68604979b11646ff8256856f0adc3cd48018dfa1e7a3f8ce3b04411a4e29e835a86f30de434947e78f461f9c3f8833d0c8e11623fbc64d1b711fce0818e990fd10de623083788fe315c434e47e98f56139a3f3cf190f4615c41bc84610d351f8e35c86ea87f30eb41fc47dd808e0d6a3ebc369073d1f4e1488e5a80b3016423e47d181da007a228c43908a11c1624887048f9f050c6e047c98976397a3e3c41d1df9053629c814c8f77050c3e747b98a4e38623dbc1431c690d2629883488f6b05cc5e6474d827a1d323d8c1370f71139e26d84e6844304f4110421f827a087a111c13d0445087609e821c832704ec0c9434586620d121a3c331068d052e09b814a87f713741fd444b886a112a223c435088d0ffe26e83fe87f313741fc43fd89ba0ff20a4c13702911c6e3d8871a8def1f8c37b479d8fe61e72398c7f30e611e963f987c88f0b1f5c3c247198fae1c623d1c7e90fcd1dee3fb877a8f071fdc3c1463b900218ea3cdc8010f351d863b087c68eef1d843bb47018f4a1c0238fc7d30e3d140e3f8850286cf1fc41b346f58fe21bd23d0c7f10fa118ee3ee863a8a071ed4281479f8f76140a3cec7b70a0512ae3d184aa8f371e7c255477b8f4212aa233c79b08cd1de63ce846686cf1de41b347018ef60d9a001c70100051bde37b800282b7155409c815a89c7136c2714dc3892e133c7454db98cee36e24b8c4391c990f9601983e492df050c715496d828237aa4b5c1431c8d25a60a18de292cf050c6ed49658286370a1abc33706ad0d7619b835c8c8b10f432240cd887e03320b3c14102cd066e0a1819a82c705040b14161828205820afc14102bd116621c845888a710e422944578872115a1ddc33b07750d6619b835886b70cdc1ad41a38286068a0cec143033906860a181a0833f050c0cf422f828a08ba210c49b0841239618288e4860304bc180494d8d7232d2272c1411c6505560d28154842b139403e821500da1e4403d8131178d1e462668ec8842b1dfc4b884cd00fa25bc2b9821500da081477c8bf51a66126c1cd84ec8eff12743b7c4cd026213c230cc49f0b1a1aba272cf2d09ca186238ec6c30d8217ec4778e850d55139603e806d12da1234272871d08aa))) (q (q (ReplayFast.packedGroup 6 0xa54475513189a644bc4ed50bb891612f485d9029019e112c2c087a920a942ee18090bb13ce44be6dc87ed1ce636c2896c037074144ae42d885d003d42ee24584bd060204bc78f87a90b023bbc0678e9b01de03ac25e848b1e3e1eac3d182e5022a36e442d885d12ae441485d4f83874a3e0c1d151298a864042893c9db1baa270a892c05700f1375619f8dd4a247103c2098369086144862a0907fa0fe405c2ef511f819e037c7fb8a9ea23b1b146f382caa23701bc7a85119867a11625e6ce8f092e2f3288bcdff08b1445609f824e88a3125c22851138b72191c37051118faa1da23c5c5ef221a1e2c309510f8bde44343c58e4ca21b17bc80f48ed91da0c72736c49b083639b2885c20100f94426101807ca20f0c7c76f82629ea70b4c7a988ed0641114e266849508a5354e249829b0d3534fe1e08d2699f3354c67c82b31a7d441604f82eb01b60452881c0990235440619c843b08f9347e6af8d67078230d268dc14502820a0a636cd1b1a3e111463650ff80a643f601b807895db341c6a382b31ae91a76576847c8d2b10d4260877a88bb1a5422e869ca1f715c43c74795890a1e5287cc257049e18f411750f781be046287ac49b083613ba852c4c5067e239a83dc4cd092a037c747500589824012838c0ef0192007a80dc14121493d4e262901a9e03124c7804f3d89263d4a71ec4931c79023e257808e8f1f120c3c7469989261a62787c52d20e13aa61848ea89543124c5504efd89023bf231dc4931e1d10de2498f3c86cf10dc31d433386660d9a380c3330e01113e2a3844e87730ee483d50d5811a066a79fc4d71e7d0b7618282dc829b04dc0a64349805e0d22745c48109763a2a76dc49521a904ce0998edaa1e7138c3d687d50c2d43c634386831d2a39bc3774e1588723852877c43909a63d3625c808f811e3d32876c257049e18f433846998cee0a5434c4fdf80de3f7a875c33721d3134c229c0df08a5439e1d68f38a0df19f423e4f1d85a6406a619cd5318660f046a746db8cc61b6a744c48d090e232241dc4991db920d641a85bd1075365619b833b1e39364e24a84c71d1132de3268da48f2b19343ca4caf9b2634ac3058d94979341bc46947b5979232dc3da8caf02fe2f62872c06d09c1438e26c833b0876438635f84b8a1bf1ae419d843b19b3136425c4cb797922fcc65b816d19b143762698452a1b7126422950d9910e0cfc44650d78536410a3cac4c30f2a112a3ebc41d0fad43562638452889f113c1ae4e05891638121afc0430a860d7a869c925123e193449350d184720b22867c14502860b327fdc0891ff516de2db8522804b030c01286538c72194a71dce3b044541ae020906aa19b141c70050cb8a7e43260208e00a12308fc84850c78abe0582862c6390445430e2af826b02c1430629f90bf8076380285ec39b00f142ee04c801ea173157c02b81668fe318e406187f1029d42de02b8074a16b0acc0c98e0305ad42ce2b18160a16301740af50af8b3a1702852c55f214942b602b8162a157015c0af50a980ae429e2af8162856f0ad415b50a582c6005429150a382ba0a0a850c5070345427e02b909d8ac6058a84dc60d2133153c2bd509780ae007a84ac5cb0a45424e0468964a123090c08e508f9b5e139c251845b07f51cf63b0873c84c3158c4b6425f84c2119412f508d804e36aa845c5ab035225ba844c533210a421e6f785c0a05f153c296902f210b00b46d55083871e37fa27ac4f509f61702840c5ef07f941fe2d285dea0fb126426886611d1117f62fe836f081541ee0568092a0f30e5429e803d06b941de244871ea0eb1224273507389ae028c08e419d833a068c04481ca9c1b18e47065045807a14f41ca835a97a7122c5e984e6995b1f543d64bd3a08a1eb25e5c5430a8e1b6a5e4cbcb030205d40c68bc897972f2c0c3816f17a52f2e6568bcaa0e305bc0a5506f91ae15c4455506d807641ae2a28e00a0d337b40a75067856633fa832cefb0f65418e09f81431965418612e8ce4995b05ec6564f13891615cc7898f1e9f23158c7c8505f898e1254278505d825e046a82dc48b1e3d41661fe84a31e3d415e37786f10d0e3a5282ac4bd1e3d414e05780ad003d414605b8c44a09f029c0708126a09b123403784e71d423cf2825c3330aa61c04824c7c50af5411e31b84070c5d3c6e28985190c093b762698e889d6f1e8c74c8f1a9c97122c76e8eb69b87125c6e18e4b0c8e033c47550458faa184a38fc4bf1e3d035638f80d4a087124c07f4fc989263f2278dc4931b723c6c07f48eb8cee23aa7afcf5f0255410625882caa07f39140b3503d9b7a04b423c80ef081a0ee400f432b86060caa81dc03f0086114a81cced70de140de2698129204a11bc077812b022e114c0438043003d40d635b86d0894f021c05843af894e0eb41d787990f3e013c38050339a6202e461e503185b20caa817c57b205b1d8439c502b89ae04626f5c4bb1bd540a609782e89efb12ec2408f7ca04f3ebc1a246d58d2e09fc36a42e989b20ba2812c0eb02510ba61748118a04713542ee86de9d531b1475486eca043101c216501f875a0ff280ec5d50dbd396e0778e5a9d2f11bc74b4ed389623b4a473c64d11cd3fce2648ff2a03716f435b86d291cf239c22350198cee3fda80bc6c30de540566f6870ca02707044b481caa023) (ReplayFast.packedGroup 6 0x46f6038837ca3770ec420a8f98a35f01bc05f43a98bfa0ea2759c4b707e2108c25b91af02390ea629183a91d6543963c387a71b5d286e50d84bb21ca245a116c0df1d21033611680cca37315c487951b78ab61642149c5730525174e35c85d2a1e343c437651b58a86382a8d9c027236314cc6d551af87e6113e023844e9f3f3e7c3b551ad856e098a8d5ccad0c293d162b982030c290fe67a283f8a35305140a182c6a34f390c4e451a589621bb28d1c36306f50f161d683c49c5f017c71751a18cba08a28b2c3ab07e14336029801e9fd312147f443798c9a0de27c9ca0722ca2832787cf9307d938a67878e2902b5067e0208089035a43340cf519f898646763268e8ca33707ec05f43538cde0d4c22c5199819e400a27cc22309f2053a8cbc2d10229465629c814ea32713348c8c2db0231463e6d683baa31b122c38f4eef89863bba8c5c2010641462623884b8a30f130c74648ed85a61adc47686d0a30b39f438f51838ed639cc83a518189ae028c08d517f8bae028c1f8468588be1a128bec5ff22e10de6260833f0ae20de28bdc20122c545e624284c1088d171635c85c4a23b447425c517798562fd40598c52a2eb06b46da517385d608528b8c689060e3e728aec4d922b90de62478378a2df25ac165516d85e240728aec2e1023919ae2628e8c8cb719ac32d85228b33126c8ae4379888e1e4c2c085990fca0de23f5c7eb0d2d4476362911d059645ae2da83baa2d307ec05e4707899a1c1a728c0a71ca1459e23986ea9c430ce47104fed9d320bcc8b044a98f0639ac254478b83fe1e2a3bec06f0efa291a71ac495207638d2736c41b06d2126c7f68e6ca2cb0cfc50d5163840e251a8b0c767063d457e04c80f28e0f17fc20f8ffd0e0e13b28aec41b09d91f3e6f387ce9e5f19dc14786968b8b0bbc26c86df0b8a3cba8adc1f503fa24fa8aac0df22a94566258811ca1db095c2a090eca2af193436851558cde37da80ec6b92039454e25184b8a2a3059c1b785630825453e28585130b2144de2829136a29b142c289858e8a2b143428a8590a29706d48655149835217927c2c0491f09451e0378bc69f370e6c2cb4edb89a611646fc8f7f1f3539ee0af816100c2391271ac4951cf638d476d514581be0452251c09103450f2e09f814303810f1e1e384a30795450e2b88d96a28301b42b98e3c8d270e343494eef890a3bba89fc6c5059544f601a8539068e1dd439b8daaa27716ac2ef51398a76163c89bc50f0bbd44d62d581a2a0a32f1c8288c8c92572f1c037806d125544ce3668da09f0301bc7c0428188da11bc140512d80a601d2893c13f04a943262a481b52191447e13a822ea22f06dc2f250bb834e36d2852c5470086382a537c51714dd4126269824514e93f0e34486f09f83345c6b4860d1ac93e560dc85e49eff15042a184588a2f142428b85de8e030a543804f3b890a123c5364e578156407a6dac08901492d1674c8100953f134c53acdf9222d29be2a086708eab0a5433b87a30eaa36e41318647042e094a4a2c6b90dbd23ae26984b88e030a7447f404f8aa6013c380904891cf134c22c48978156319a449c5c70a451b8e2ff86b90dc61baa174c2e914a2224c5168897209a26d244bca2d00de225c52580df097a28b403788971496134c10a80f109163c7c3d98efb05d6047404a80bb014e3cea44bc48b097a3c7c3d58e991e32375419f837f06f61a4423184e091270ba4528848b11ce26d414a8893019e42ea449c0e7052a19dc1b9848b097a136c44988971e3e1e9c3d487ab21761e0c3d184e10c7636e429486471bf2292c21a8fd50c9211143cc8a590aa6136417783af023a02546da48e785d2294425e848b1e3e1ea42c088e7019e037c5258eef0aba296432384d905de0b744fa80f1077a0c2c09686890d721bcc37090211e9a25a45a28b93055e2e0a473c2e911ce292c21c84d301ba125c1138899112a0854175811d0132007c3448e5691cf03c41748a51091612f44738a5909b20bbc08e80951e3e1ecc77d830b025a029c05d806d1245239e174864d01e2294424584bd077a3c7c77e87ab067a1e8c473869708ba19cc232856b09c2019c18586f10746408409648e7853a248a174c30111ce23ac4ef8a7509260a5417480cf0602277c33b80df223e2a7c55584c11f863dfa174c30113be19dc09782e9155642947ca8a9e91d725147e088eb01be29ba4a2cfc111d625127e0c2e511d63f04097811909a629be8268a6e9f8304bc18089db1f2b134c7bec2e5023123ae18088eb019e3e547be89c291d70c0409782e911d64134180812f05d223ac7ea8a7c91d7110424584bd224e19344f348e791d6239c54f80df11a2234c0978303206d239e18089df0cee0a5424984c111ce033c88f8f7f1f862aaa473c30113be19dc14a82e50982124c46888d3025e0ef41748119022a2aac25888e7067a04bc1818e9b204a04ac237847908f603bc04386f3003e408489648eb9f8223ac4a280cf09160a5485dc0e72011251618080df13b523ae7e088eb0c8e0c046fc89db0c8e37e409782e9097a1a347d989449f8323ac32686472176033c7e08f7d852a039c7be4fc186023f044f35131a26604a285dc8eb0c9a0c0409782e913ce12f47d9894691d70c0485d913111d544ce095808720e123ae180812f05ca046406780df13b6)) (q (ReplayFast.packedGroup 6 0x277c26c812d1b7a11bc070847508f203bc8218d61019e019c08e8f331b5a02848954f338d721bcc25c8dad1e66496c1d04f758fe646bc1c2c0e107093cde58887b31df619544f38f371e8e02544e18e7f80de0302588c6df13be19544f38db720ea276c7a389c2934b195433489e68dbf19544f389a50cc6279417784d9139a26d414d81311eea2c4426c86b90dd63dec36f49a58caa481c4f3490181be37da32ac655120116be2d783ba8cab27344da918b12ae0b441008e7f134a0a5c036865513b6134c22a80df045a279415482df012a2f343239131138625c45fd838f1ac5195673f89a5139a26d442d885d1fda277c8c48d610f6603843b68efb063e0bcc32a812c9fdb13340989191019e41c47f680faa2c33a648b0518b939a26d41008e7f134a462c4ef829700da0c843b38e9901f6033c0989192a31727344da820123121ecc3b6905d852e0c8273fc9cd136a0bdc73f5037852e462a73fce7f139a26d4169813113be12fc2468f1f0f661db418d8297120139fe73f89e5206e39c44ef50379cfe279422a89db098627344da82d309023c7c3d9876d05ee27345f089b49cff27344da829b1cfe276c32691870ffe1db44e68249136939fe4e689b505360b4c42d885d01be40dc179905f13be39fc8c649cd90ba216c181812f0252273472d910512ad273618182e5025e04a4070812b0266021c82e811509ae2732926d24d206d49b624f8f2a939b277c4e68db10f563a6424680cf01fa01b4480522989ae48a27c6c4d50bba3e32935c4d7023546de29f91b6a4d305140a0827ca3f714ac8fd4d8f8d8a0c241654d01982e368c1bb8d8e97c734041bb8be2a4cf0c244a652658a76177a931cd7b19fa475e0f18ce6a32f135c8eb4f1785a6490a759c0a31d651b5678b8f1e8033006405844a98daa025426085bd1fd2193425487e48dab130424285bd0c9a3fdc36a80cf232d49861028a38a4bf442c10a4df59bea025a92ed18f0971496e2d684030775481e1779206a4b312448034e77860a39da71bc5930b221a0471b416b9aae32fc0b58ce6a4af18849225255819e40a2899d1331b4944c6249806f01821c5c3d18e990d0a040a729c53321091bae35c84d90262394c234846d08de1bac7a68126a0e304a409580db226241c408d808d2081494e17e812f065147b68f687fca4a30c0c172812f249f3b4c08c924da0ba1b6e06d91308bab175436d4f9f9f3e0c72925c28f05f20c6a124c2d31dc907160e38249038949260318162a4830c2c92052478262394a922c8ef0d823e22915c4bf091a3e7c915524383fa0bdc18e524181e247fa91fc0e7052a03fa91ecfcb0de5481682a92050f4d3dfe33e86f09c7713dc27e8e3b029d3a3e7bf84591d1e0f9c24b8f788b6f10ec21e84b3096a16da91dc53d06b948e6237827102c9320e6428c9d055a0af464144f98e8237b43a584f8990b0ab41598c84a46f020c1cec59f03250e261ce838882cb05940b3806108f93f9e0078fe6a46b323462280b5184148ce007800700e948c630590aea45f09cc85c40d581aa1cd2353c6a7072e165a110c639044148b629b80311b5548ae1468eeaa00f0a348034ec189223b02914c2e701464172913c0db013e0472912d2211f0610c2911cc0306ee35c2910c49f093a10c21dbc3b70825004600880170161487e306860f1b4d48766d89065a0ca02f27cec6c511d20ec423983f1080e3e7290dcd310c1a365a8bfc4d7076210648bf5131821644c290cc08d0345485e00380b0a42b0c2488ec6c52239117e7a68fca86fb117c231837ca4271b147498f550595434612490d0a42304bc7be40f78922118c07b837c9efb134c06f8f7ca41f122c273520d89260a6c34b520b8bfe3e2a276c49d099a13b2904c1812109481e35c84cb0db91b6e17686daa40b137425e8f969f1f13447c7520385f22012900c6890de547fe0988128a3fb008c29383c123f70ddc1a251f985822592775c2f51dd547de1038dc91b5d3f1e1708fc6a00b16ac4b74fc78d7e3f1a4b3c09b0146259a7e9c4d70bba0bc43704f3b84023f4a223c481088d38762458f3a9c37120c80244a38b6a128a252c2750582386c70e81a2875f12941d74eb7852a3ada1bfc49106fd16a626c85a89b870a546e14fcd890a3f3278ec4c51e3947d66db8a72a3e7175c1f951f18bae108c1f842df85be41ca8f7c57521e53a8e7518db2989f0cec19b83f29837306c05c8c4ea3db39cc38f4ebd897e12ec55346c980da1b223e9c0730fa51b2614881028bf31b242fc8ebca313123438f4ebd876210648c48ebca3d739f4273517981b60472889d17922260f0a799c0431e6547a60209174a3cf02cc60451e58d8a0b2c3e7896b08e63e728f1c1f7017d47861da8092a3bf17740e44fd788763f5a8eec5d707e118462b88610a2df0fcc1f783b1085d044608880a322dd44560a29114a24f051489351db8bba1b82012cdb70049374e25f871f1ba61b4a223c4bb088d476621f843d045d475e1d891890825475622289dca3a7081c4ab51d185de174a8e7d10b063d4736168811ca397108c31851c98bd20d847c347f380de1fca3f3c48b0ae2139c3d591990fcd471e6ba86cd1b3547162f48612a387033c745422d89a608b2789c29d1e25089e06b8226a383135c05185db0396152c1f9511b81be446a8dfc0df08b1) (ReplayFast.packedGroup 6 0x276e2ca91871186007441f82f703f6276c71948e78c8e0cdc45e864d116e207e06f88e68b2b165445c88c31071165600e83bd0852235c00685130a1600542ca881f00f215dc0388c0ea3f743ac46451a380ea0e828c3c01d113a0dd4448848b1032204c8d18f1f0f663bec8c351f3892e43aa8f1c64d1119468e25f90df113d375624a90ea9187135c19b833b014647ca1bac01b002a1dbc098846f118500761ba8dd5003a230444f84bf103236bc3d98efb1026461e03691118156478a7e7c06f00da2052460c303002a006c7e1401d8efe0dd4155800d0a3a007400a889106062304117807510b2144c00a881f02ce01b45ee8c0904ba2fda6eac77f06ea37547e788909bab0dd440c8dd51f1617a46d887a70f0e395a6eac6b91f9e221c26a8fd6939b0c044e64c9d89023752649c06f1165321664e8c851925418e22a88c89f8704bc058812a84070a2c10183189dcb11544654e89893a3aba740c48d118f1c7c3d9876d10df0bdc1698be086eb0dd443790df118a2182445c30b129921be1ba877f1116231c4374e33918a20b2437c2d3103221bc6db87b30eda3b92463c2971016231618588c18036005407891609117006c00a91a310b10dd640c886f051a1dfc1ba922b05a6121c77587650ece39ac74c9187200e111441c833705d635c21bac2f5051a039c3bf881910de121c21a84dd21be236c6b084bb1b6e3a043d387ab0f660b443a98e990eda0dd4803831f019e41cc45f83ad056e097c0b9882890df1dfc437888b21be233a445c8c91d1219f4915871f10aa1e9c078906306161e1c24f8fc3114e04b42f48e3290df12648754819918220643bf88c490a7191c8c34819918220644458337053647ec43790df0262231c77488530cee114c88851fb9182473e36284cd1fad230e05881269183437c40c888b239e231414d88c3091a231c38f87b30eda2304124886e91831b147eb84d311823f547218852a39f230c8e7885b10dd473e40c888b0036005486f88c72456214c8d1c0f106164586058812ca22323047becfe90c9a1f945edce6b230d20660978f7d1db2231c88888c51182193428e850b0ce20c04429800d0a26005440c816700ea01b40ab8bdaa2230b941539101825e0ca61818328a11b1a04831c0f122013f2625a847c9bdf167429985bf1bde42327dad0651e3d224e2e888929c3f14a41bb8e1e9e67069485f4eb7816a317a738c2450d5138f626684f29bbf001490b47e1810e1f842534dc381ce0a548218ea120b5329e09f8145197604fc65f82b320c52f1626a88e896370a3490142118ef2084458bc1330429084609882111fe61baa4c2c0e7130908460fd830d0421265e8888612932b198436e4993863e26367618ec0930b01bc248828d12f745840814963867e34a24adc29d17f51de63bc899306ea49044ad477992c61de44bd821492c70dd44ad8985059e258a4c2c9970ef208544c1c2f7053625f624681fb23d60c7a3bcc3750602256a1bac37513261de44cb8455131a36dc3d58e99226201f23e8c0671f051de61ba899301ce41344be8779131a370c24b89831b621eac2698eb68ef30dd44c9829501ce3ed21bac1310efe265c14a84930cee039c4a78ec11f9201bc38489951c7a2c6c58b877906c6261420f85e706e60d841ba8bc5194e1f4401e8f691bbd25ee3bf89930cfa39c44bd8db708aa2632738c2f31eca0bdc4b1497b8f661db48e78979852e01f24bac4991bed0b3e8b883070d8a23947aa8225059d253e7f8894f1ce225ea4a7cff10266085414d91a312f2417c4ba84871fe61334278846f0dd63ba4094897d129e0bcc3268f32a34704cc10a82070c0e08461088c8ca327029c179812a9fe313347f84eab89223aaa8c5c30b1f8546162a38fd8a3070e6c218516d805247ea898c48d0d93039c3645031825e40c27ccc41d1f314166246806d03ee02ac05f87130e321e1c3d69058a257033c8034f638b4a18742f1469387ba1a4a1eac04307aa3d8a862c13b010a013437a4fff855608ba7f6c7a10be93eae3b0857a9c3f00cc70f4f7b80aa01d27bac0c3218938e6021835b1bf2382a6d6c6271c711af61b980768bcb17942f184d90d7a36b27a8c4450066194e061865286fb01bc14d8571063e1d9c78c8e9906fa3b0279bc3771c913cce33b81fb0fd53c1e0738eb69b7b017405847bd80d61ef25f6cf5900ee00dc08b4b1180de02ea4f3ce5b08f9279626c916c93bf19f492286a893b70a3c8c1831e93ab0b4c8c2831c93870a3c77549b596962d2412d8b2c8db32d343668b5489a3134421c8bed0cc241f436c804707a63eaa4d2c4990cce0a9c783495785361a1486b485d9d8603ea42dc67d1ecd1b7e10080be81ef3d4406780fb01fa1a4407b4697891e19347ff431783ea0c5a32ad0651b5d112619f91a287ff0ffc236865513ce491c1ff867d13ca27344da89df0536124c34186870caa279c35c867308da136442d885d05de3bb44ed8db70f561e8c34b86470dc236ec4ab43ff939a26d40fd89cd136a26944f2829b0dbe277c245865513ce13641778b110f4e1ea43d587b30f0e160474c876d1df60c7c1798f3713b612ec7ba89c30d721bcc2f48dbd014e02f405f809500ce047406790d720061124231856b067a0ffc1d1840713a936f632a89e70d72276c17789cd136a26944f2829b0dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x3ef62ac8fbc9fdf11141e0897e9f8712b408e4fbd887a10ec29d8fbc9ea700dc02b90bc9ea316943024f478c0e084a78dc62104253b8e01b843b087e021c8664e49960a03e45604abb960203e455d4e3588d212e26f5c3c1173136f60a981c891d710e4475448389063b8a6cac4d71e1d34563d18e991e19338e26b83f0999f021c08e4cb78dce12e2161c2c3097113b600d841f09d932760fd81ff11311ee604384071b791e96293854f0f721e942bd4c878c46408263dc47b247131de18492128fe712443f948c583fe2312433c03510cd31be249923e98cb14d47a84bf9897a3eca5f9c2fd20612fa616c925297b312f464e44cb89963ff2047c4b3011d06fe0df906a97ab02448b5496f9b2a006a287c96d0a1e25ba1d7c4c122250cd619a83ae8eab039c3aa43f5a4d20fd24b8c5b122a523c62469008918b02ac887478b81561e2a263c4c71c69230606f904890f7135c2698e0a90cf14e4813814c908731bc69c48199032210c478818b03122f62421c81917aa333c0c68ce290332064421817302ea2fe2421c81917d205ec68a481982e205e40bb8bf2902b12e423a81288fcf11d425c445788ae31ec0e98c7688af07640e68c8688933aec23d8e92803b1f9c46d401b8892007440a8493003621d426681311fae1ad4460886705361ae4774887b1baa210c43886771fea130c3268fe9019e3fbc3f240f785f2098a00dc0f70892007422b801b10d60c0482688428dab19dc073879888af006c224801d08ae1b5443d91f310e20c047ea88428dab1b547a388708dab122c92a8dea88af0074224845710e2193443d9255003a21c46db87ab1d321124245923f0602210a22bc647066e32da07bc4490916007440c833706722054433829b01ee1b5403389711e3e1eac462864718ca21c424b83a508ae15ac8cc4c65902a00744338449118a193463248c58892122c00e89711e3e1eac3d18f2f118a210a36ac6d512e312fc63246d58536122c19b8f1f0daa1eac06787a31d3225c4724887108ca3fa463240f790ce0a6c43590750f563a6478c87a306c6122c03787f306f603ec342844510e2134c07b40d581aa229a40ac8151c3b11ec7b343ed87da028c2f044498892387400e8f1b10e938763bf8e1c9e37216c70e4e338cfa3a4a406c7b31df602ea224ce1d101a1122632d0df10f511264608819003a216c224482f893e0e92224c86d10ce38cc3d587b31e323a643b6882f10e212044618843211a127c435806f0891230e0fd880785f2201a417c3370932134c84690db10861234895401b8036005417e8fc2901b38746a4801d105e230c4358e330f563a6424f908d108644c440648c389be0dcc217801d10ee206400d801501623c6c632482f803a230c4174e33866e46246db887b20fa21c270ece1d003a473c43c4e1d903202ac00d80150162387236fc06d0dbd387646b8819003a21e487188e1097e36bc3d3878717b617a480f88bd1a93135c3628fd697b71b14184923c902b006c00a830922c11f9e32688c88da3191c19b864d237e23221bac6d10ae20dd2368c8ad0ae6205213fc8cb0c9a237a06ac64d1165007646088c51a921b4400e80d5230e09fc1ff885902621084103885105363d4c70e427f9a921b4400e80d5230e0cdc33b828f0fce234c0988421117638cc22984c504fe232a3f3d18701aa00746a482f5051e19dc40287670f461f9c86f88db17b63fa423f91faa0ef081c72fc28f063d387686f88609a9300748c3829b1a921b4470e8e33a1be237a70ec01d0916461c6c5c4e70f661db417b88049a9300748c386d101aa12fc16986b7066e3964323864d196e232c14d91f68da32314368485f85ee3b12368c01d01aa461c368885f10b20a6c6a4427f84fe46726a4c49317b6437c46d4bdb8cee0cdc4e187670f463cbc7f48647196e2322368c01d230e122c5ed84e70f5239ac86f88610d6e0b4c25f919d0da2191c6074cb7892e3b725edcbdb18e71dac739920e97b70a3c17a831f1386080488589e51051217e19b800d0672005424d8427234509fe13f8fe8803b00748c38bdb11ae437c470922b118a217a5edc0d50fcf126c3b744898cda11621bac5771041035686f8375003a12248a6918701aa1f9c5ed88af11c220fc6398575104931ce16982eb1aed2f6e28e850b06ea00748c3848901aa19c48a68bdb1792236c65b88c897b714742858375003a461c24480d50fce19c48a6833717b622cc46785711b6e362c6d287ab088a0a6c8014bdb803a461c244837501aa1f9c70e82d3097e3c7c3d9876d24851f9e46e88d311be232c6db864d17b61ea206ac01d01aa22b446e88d311be41dc369c7b30eda0a6c12440d5803a0cdc19d80d511ae22bc47090770d6e0b4c25f87a91cd63c7436988bd0b72133c21783ea81ab110400e914d066e0a6c26987e70d6e0b4c06f84590c8e31cc06a8d6498e739645e447e78536236c3f388b281ab38cc19b8d8b0a3a142c72f8237048a31cc6a48cc30066030c06a814e9c670cdc6c585350a7236941228cc291cf0a3476045958c9a3062244c375230e1224455801d115e437c45982d30d6e0cdc72c86470c9a207c45344898b2a239c2448818981f0cdc40f88548913122482a87a70f0e276e05590e691cf16548c3801d13b641d43d48e6b11ce437c45f48e78d6e0b4c25f88e70da1) (ReplayFast.packedGroup 6 0x48cc058493385d224ca57bc0ad1b9d135626a91da847f3214641823f055e3202150c325194a3b6415082a715ee202c404925095ef0bec0998ea91da63a5c4888915122e36cc7ea87ab1e0e243a573c6771aa52b1625b86e708252ade2ee84d522dd173625f85cd1e3920364068db6956707ec17c91068eab3a643aa80cf18dd2a8614b853692ff0a6c146895888bf11cc22f49699e9a04b23f8c67308c2391a3d7c49f0cfa1eba35dc4d91e59196e32d86bb1d051ec62488f191d323dc41bd479f86123eea3a6c053080e15e237dc609215d166e298802f068916463048f5c8af3023405845378a6e23dc14a89248a6f0a3414d8902848339e424f82410d51143e29681871b5513fe3868ded1c1d13de24c835c8693133c4744323893211f2136c26d08f90afe29f85908497121c550423f990632420decd6d037a3502110c6c10d8639bc81c41bd857a33f20d8c96d050d05967228164835737ac5d141a1855625a20afc4b522cd00ae015906b05d601f20a3c147174d05265848bb1088a2e720a3cbb10d222dda015c149168e0254256802b02e205cc0af81a1035e47340a341a1805605a4595415f805605cc0b48171057e025421c84ad03422bf40af8b1f164e2adc5929079164214c41e0824b0f961dcc1f283231651068604a84ad239a00ac0ba817302e204e415f8149168e02540de81a1160a2dbc5c38b89170a08cc122859d0aae1d3c5af8b8b170218e4297844506621e7c3ba8348834306ac11f90c116e9051e83681bc805700ac1108095096610e425681a1028e3e14390874f07e22cec1c7818d1571051e11081a1167a00ac0a38aff057e2cfc04a84ad166e14c41e0824b0f961dcc1f291cd21b506860158149168e025425685ab035e151470080071d220682015c22115fe00ac15f8b3f02922d1c25a8439095a2c740be818102fe2ccc59d8ab920f22cdc29c814f0e721c0c1258b3d0b5614ec27b83bd167218947cd92650bc61a8c0d886dc89ef2c7457f802b0a72053c39b8775012a12b41f28b410647090408e424b8c1616741e085c084430afc0a48b47087213dc015824b20d60884272855f0a1e0c8c0be817f0a6e42e483c82590b3615e427f459b96ee2e7411882410a722d9c3f88bb08af310e483c85330f62182c2ce87390e0617041e09027173114de05a8ab286471394191450f828610f421d859a8443092c83584f702922d1c17582210a1e0c8a110c02b02fa06045ba823104822d9429b8bab01861cbc3a48221016a09648588af284971bec856857902922d1c37d874d049625fc5608ac9035637c47f78ac292ff15e41258149168e1bec3a684f70312063456281ab047e37c45bd897f16e12b160158095170e2e2c5b78b85046613943a78b5f15de2e0409e80c30102013419884450dea1dc41a4424b84960914560818916dd2afe3668baa8e9f12cc21c84ad1f0a1c841c683f08e9b050c21e843b0b56151429146fb812a12b42af86fb031206348248b748df7157c04a84ad0df62b140c591cd03791bee2828149168e0254256803b1c0206ac08e44f7857e05245a38143087610fc58584f70e9a157c583818d156a00ec02b801f011a1bea3a6c2bf161642b455a818d160e139437dc1dd15c913de57e8181160e139427b459b8b563c0a15fc149168e025425682bf1d22424a0afc16902bd0afe05a8afa8293052483581cd039e2e5c15f8b428a6f383c0a78537175505260a48b6c857f10f421f82bf223d15e604a84ad2399140629b814e8293025425691cd02920af405a8b971632048c57d44ff816a2bda27cc43d08763efa191c0b515cd057e0ba8b22829305240af832309f213fc0e68b3289ff08fc0e68b3489f3073458e43238292020c0a3802d09f2030c1918b0282bf0524041815f09fe2c0c58f802b018613e227fc15f01060c8c01580c309f20744573826103a62c9a27cce3b09f2064a191c083160a2bf4120802d161a14dc0a7872f0646074c585415f8292057c581823f1609057e0a48083027600ac06185010e9e1bec3a1819309fe073c37e804b02be15e411f826b16fd15e60e9859b16f11406061802b010604ec111874d0a0213f40c987410dee0964025815e837b2afc11f8ac08293020c09d81bd06461cbc0a485790056030c2cd8f7504461d3428084fd04b2096c0c987410dee012c6ed90da8b3704ec3a786fb0e86064c27f81cd0dfa012c84e8b428af3020c0de83230e5e052421e843b160a2bf409f824b0af21bec3a1839d03262c242cd81cd0a8a2bfc2b185228af32c3431c8e0d043e2bfc12c8f9109ef02d457243238e7e1d240c981d109fa073410f822304b2030c5728f9115fd06f60e9808316162e2406181bd164e0524397873f0e92064c27e8222837b020c21e843b027e092c5da8f750ea21bec3b08743073a064c58a8baf0b3613dc27d81cd039e15140de8523167e2e542af8323175208540c5869103fa15e20a4c02d02fa052286dcb351682092c58e4abb95762d2a4bfc095095a0cf425983f3087211144bf80f907822dda7f7c095095a0cf425983f308722b1c7f78ab4a19b1b3456050bd83a62de25b4c1d316d11f1614b89ac89eb1dd43e687c509ea15ea83ec17104b623da734c6951cd141ae04a8fc2a09308fc08e50318a5a05bc2aa857aa04f0e6c03d500986e601ea7fac61f2041)) (q (ReplayFast.packedGroup 6 0x18ac3118d7b0ee20fdc21447718b3a35dc2a78c030ee235c46ff8cbf164246cc7f6872e8ee316742a791fd1fda1dc27a7c16509be3d3a7bcc5431ef13e5e1e08d751ebf0e3c6b84eb1980632fc590816d0a763ac46734f2d82de35da377cd7b0e9a317a0b2c6ef02c9329605b8c5e97e731c40858c9e97d302e461b4aa39af218a46ba47e19366055c490416582ca390c3f047f586e610a23f0cf2d02ca1fd417e812f17d22fcc0958209194a3d7c11a9191022a12bc82087e1010e2f7c7cc47f59e5a3e5c4d98aa31242317c0ab80ab194a339c52090b30fe93e5e0b2885b1f513cb60b28d75175240842c14f2b806e0472792c4071bb93bde0918c9e9deb456c0ff8a5082cb1bbc0b24ca580f6300c2c4c06d1f2d0dc601b912c82cb16240b2830b0d66462c6b6909319fa073c7278d2082cb162464f812f1dea05940918ef71ad905960978ef502ca07ec69041659dea07cc0b28c5f1dee02ac1b889d3130a29921b8cc5f0bfe35ec0f481ef19fa339c251841306e245420b2cc5f1dea329477b80ab1ada04844e98b8f1f5224e433e849f02ae05946734ef593e626cc17d8d6d0246317c0558a41194a3eaa551c9b321623c9449045898b121bbe0988c9e8b133efc7dd858914a2456c79645899aea1bbc33e8b8f0862488479580f1193e048408f85888ddf35d47dd8a350dde28dc5468ef5139528d6078918b061628d2377cc9f08623eec5518589015e408437886ef0d0e1b0c0b3921924c516266b6812d0b12317c077860302ce07ac6734aa386d2048c0908c5f158a3f2c8ad8aa31af62bdc1db81e9034633f2551c2f3063a1da43ea8369171e17a437484030c263cac70a84b90b7a11fc1c584d9155a278c5518b29062e11146b84fcb9366294c8a089209f7f10b46ba4fbb825e327a4c6c0e7051a263418d4fab80f63c2c6014fa995423e8e1548d569f2f01bc4964f9198be3dd60f08ce69ee3427c6734f5d894612e24cbc5e9132d3d3e2188d749e5b084c6904f298172300a78ad261123516ce25185b282d7355c65f816b0306427c6014f0380de124478c8e991e053c4e4f889f70c9a27e21d5c3ab1f453c2e037806d12313c0e7a78eaa9def0be417b89a281ef19dc07380f6846303c4185868904613bd6186924b05f21d9c15487548fd719dc147869a8eaf175c8e547478e8e1d5a18bc677051e1faa14cc299062d08c61188f4a9de314e46d5478186361e0490647a58c121e92754c5d71d513b7e87185c49d6b0bac91346fb8a4e1bea550c30d154131ee23a8c7a8a1f009c287459b8782166a349c52d241117ee02186928bef17ec2fb85ff0036148a72acf8b0bee17ec905801b1ca9179604c85e49d6746a48384ea989623aca36ac4930da90df6103837c8b23153c2c84e97816a2ef2741c6c511ca3d348b84e798456378a737cd25016a3182588d0e71e162c4245bc339067622da6e0c8e91b81040e0368297020523b617b88ec9c9f188c6ba4e478bfe3e2271dd0e5203d387634082a30d5d383e76f8ea69c1b0ffc0ab893e9bd7103400d4b2785ea2ca2264c4c9164d372626e8f969b17065c0ca8523003e1a2c8514d5388de11ec35447d78b1a127c3eb4ce98506338623e8e452491080e17a8202994b17fc3fa42ed85da408a648c5db21293216078830b0d123d2c11a828699073d9c5d486871bb908c6118828699031bbc5dac6c324312eae3f185c91dad2ea61848dc68b133f2c37845839ece0c247e5422985461aac2c1858911de3a541144ba39d2a3e225cacd3b19c209746a64b3f8156420259dd0071d86480a594c28d1e2a401a3a8cfa9015e007a0acc1fb09260a6c17c80e70cee261418f8ab30fd61d8c3b387530f463a641328d53200e1b240ac85290ea23dd2593c42523b91d467d58750964b3bd405d45ef851e480a1fec5ef0156184c1fe80bd0b723ca2544c5731e0211946a94a879d321b22542c4b70591088611090f09507122c5944a5d85ee2f8251ac407025928267278f2e916f104c00d48b59e02119478942d987ba072a08bcb27146a0b6450488b7116a2974542811705a617145444a5d85b228245928a87164e28d414d8a5d1506122c6c54b2989ce39f44024b25964a28d4593c8b7116a4942592c2d91412045c16882d315121ae426c8ef085b30c2445b88b5164a3a6c09782d908f604ac6c78c77011a441472d4b25a34e28d442d8a87053619dc0738309022e0b447dd8a81842e2aca52ec131026628d43758a891392282416981169393387475d445f8d8a117a279c4cd026213ca22fc3091ece117c6e34993840e372208bc1fb164a282417b8b271506133409886eb1dd2378454489c9150e0a3407389c313261d9c3b48a5d1d321c6487a8c6f1502033c0558eb5022d2c9e5928a0905ee07ec77b831c964b2c9c5928a82964f0c2436284cd026247fc224812b08ea3d32592c1fb164a2a24246871f0f661db45f082f9234d2c9693386eb150e2a0c14d8ef706412c8e05583fa826b04d47f94b21980632fc0c38d768ad311ac236856883ab075467481cf199907560e681d519fd2c7e19c833b0816006a58ed0011c01120e2608482963318cc2ac8636962b09ec13a864520350f1e19f83c696171a041424511a0663042194c1f3016e306a171c5050a210a8617182a106512c1e7e88db2960741946d94afd80a6) (ReplayFast.packedGroup 6 0xef401b83dd1ae200d407a8d770c1e06048d888670e720dcc38186fb0b8235ec2cf8cfd0e9a317c0eb802881eb32fc01a8d791a4214cc7a98ce702d246c439c8703246235ec07a81c300f903d63a681d718bd009e0138c031a4203d46ba41659b96181207ac00307c62fa2013cc031a42009c5f440a585864352013cd751af2009c6018d2100060ef41ee8d710a6202946bb860f031a488c27a916c814b34846bc80a51af604fc29f855907a20f845c780b718be101c00d8e95097102961ee8d710a620ef491887cb0ee607648b68ce71aee157c86581ad19fa07447a7402798063484001802717d2022e1f18d74804f300c6908be91aea000c1de8d211af232fc2998c03004e05fc8d887390e0648c46bd808b014a317c0e8896b19f902966908f550f7233f40e68ce68117028c001404d8c3e37d2001c1650b52000c6ba80f50372013401b80a5010e317c04590bb19fa137c314842d2246427c7ba40f5809a35d4690803702fa36d40528cfd010e03d20bec4df036633f40e98d7b0c36408407a404d971e01340be80410a8a35d40dc86290bca02920becd75197e01340dc84df0c521a9c2168f9509b205f47b185411c590796656905482fb300c7ca84d902fa35dc0dc81e50a822f2c6be86dd1ae212dc8918087014a00fc638922d1f5e387a0f2cf9509b206e45c78e070bc505f60dc8b8f1c0e36b2026c04d1ae901e61358d6c809b300c69084df016e317c7228d7b03a63fec67e40038b5205940018037009a01e40da9233014901e665f807909be32fc6ba817d1aee05bc7ed8ce6831f09cc23e40799af2137c6ba8037217633f4299817d1aee01e41b9838f1ae23e440a68d7b0e721d845f94079806e42ec67e90ff00f2317c02b8f7482fb18ac8c1404d8b52000c0268d751a4200dc8ba8cfd07ee03d60e88c5e809b348400185a9171e32fc026817d030205a46ab8d7719ce015c85c922f04e20e2487e404d9af2348465f800302ca01ec6ba83730a662e345c8838f073635c46bb814d227a183c39c84811b6e1c0c3b087a70f5615ec2bf87a309f615442a985bf0f32381407a8fe88053449467340038b52300c0f28041085206d48a58d770bea05ec0c790c91be238046738d571afa35c428281550466090c198802912da33f46a08c7118be04ec04280c31c3e013400145f5836a01f2214c5a903ca35d46908c03194a0fde6908041010e02940d68cfd039a339c3dc8fd083cb300c6bc85a902ca32fc29981e51a4205fc8d987390ec210a41b980b718be0fdc6bb860f213640c46bd8ce70f7235d21fbcd75016e317c26f8ff507ed10a660181650b52079426f8d750bea34842188429208e32922fac1651a4235d426f84310c3e0fde6bd81d919ce02dc55141e59af232fc2998c0309be2e3c6ba86a723661ddc39787390bf6010c3d087611aee42ec67e83f706e60e045f98d7b0c46321c2168c5f080607946b68c9f02262b1425c43f78b3e35d426f84310852181c31183f71af6153c2fa46a7997e300c5c78b2102da060c3158ce71aae10b4218855f0d4e31ec1b4877108f91dde3bb809f00f92fce30490988eef35c46ba84df180614cc0a687390ec21ddc2188373227a1cbc1988027217633f46db87b31df607cc04a80bd218a03445f947778c0e18ac3118d771af60ddc84c477184e639ea2d4c7710b5235c47e58c3718061ddc7d58c371f52300a7f6c0b318bd1dde2d48d710ee21ddc7e5c38f1ae93eee0b79031205a394a3bbcd790b5235c461b87710eee152c024887b1f0a037c08e477798063eac65f8c0306e6059426f8d75071a35dc59080b318be321c6bd8609205d16a63b887770b523f2c61b8d211f2e35e46ba816509be3eec67e80b518be39147e8c1d31af53eee2a2803b035e38027cbc3731f2e14c42cd8775068a02d43e68d750106317c7dd8cfc9f9716a43bb8fcb1af215140db90be9f971ddc3b88373186e3e5c6ba839b1aee166c3ba87cd0a62059426f83450df602046bd8c8718bd3ec60d28f548b531ddc61b877106e6059426f8cbf0a723ec46bc85a91a4235d41cd8d770d26060439c8761016a426c62f8d7b1c8b186c81045a9986e1dc43bb8fb11af2059426f8b8f1aea18a41cc85a919fa3e446bd8fcb171e078c67381e712da42c46b682791c893f2e6bd8fbf83d2317a7c8cc87213e3e422d4c1a90b5245221a2c02f06893ec665f8539005e0dcc7d8859a9f770e6c3a68d770df635ea3bbcc3718061ddc7d5c0b91a413d3e4b68c5e8eef2e3c7a78777036e15146ba8629222e178c26c8e068eef3d3c6018c37005e1dc41b98d790782166c3bb871102ca137c059809718be020c6ba8c9f19fa321c09181551af635b40f68ce69e9f300c61b877106e63d3c6bc8fa99f5235d22d4c5a90f6d3ea60b284df0166317c643908b193e35ec67e812303ce35b27a7ccbf18060f044338b2102da37fe67380b31547139462f4771986e1dc46908aa31bfe35c401e80b51e533da462f4dff9e9e37fc61b87711a4235d430d8d7b03b702d462f8c9f0246076c6b6414f997e14e4017814e9bff30dc55187711bfe348475b803b1ed137fe7a78c370ee2059465f8d79078234843038d7509be10a405a8c5f080e35ec2ce81f7211137d62ac8f2695471dc46908f29186d0d166fa83448ee301ec61b8f4f1546181c0b284df1aea))) (q (q (ReplayFast.packedGroup 6 0x36520c7c271031d05fe373817e885335cc5ff83771add0fde19c833b1bd50f962028bd487c3136487043df89b204721e8c12f02290e462ec8baa84e714fc863855f214e018c139438980de2f021adc73d02b50c9e35c902280b30dcc218405580aa0162191c4b10dfd0b162588f6e84e7018471b42698ac642cc0b1800f1c862592107cb3516de096c5af41e19c922dba0efcdfb0df5076e15186aa83b3371c64041b39c662ed47c441a788720c8a0cdc3c1068906360fb81fb124505362a5814c82ff0b0c4b8417d88aa3e120b5ce5b024d05a672d812c804f044c8c7802682cb0b14321822e829f03cc141414d809211541ae412588e6009a082c40505864862052c48709823e0203ccb8b17021114582404d86e610aa01ac533210e46ca014c37306b5009e08984b88007009c0148035000606dc03c40038052009c01a8003197e01340528c03213e339c0b78d770cbe0e6c6ba40a5997e169430e806702da2c847588ce70ab213940b2404d997e35d401a802700060ef45c783db07c60f7c6b88c37009a33f40c09015029901360d487b70d8a1f3a01acd750052009c01a8c03213e339c0528623009a041462f81e119f904160d2820e809b101c57e40359aea00d46bb810519ce000c0138029009a30dc7f680270052000c01a8d77009a30dc01180a5077a2e3c7d88cfd1be61c343b9916d03be35c46b683cd07b232da082c003004e00a401a8d77009a30dc1308fec814b00d46bb8029197e0294590816f1ee102960018027005235e401a8d77009a30dc01683bd1ca61cdc3878181012e33f403f808112ca317c6ba86231e4a15847b3404d809a32fc0da80799c9e083a026c04d1806427c673808b19fa078462f8053020a129a026c3bd0a1e1cdc3ba916d1ae20f746ba40359af200a401380030c42156403c8ce7014a30dc0a780351e4e013401380290a7e05f467e85590c423c9c1b982bf00060ef45c7802302ee37cc6ab870d0d421dcc2cd81e11ae2317c0ef8391024a35b201ac027005201e467380a50c4200d40e4820e806b01e4673814f197e000c0138029014a30dc016816b0ab218841de8ddd02d2317c6e580810b26025c29e870d006a35c20b4cddd07623c9410983f1064e3b4a0a7c003004e00a403c8ce7014a30dc2ac86211af2053c65f853f1e4e05f467e8169009b300c026839507dd05a600183bd004605a43868df282fb06942d88b1c82d30dcc3b9859b1ae20e346ba414f8006009c014807919ce029461b85590c4235e41de802d1ca61cdc3878181012e33f40408ddd18be04162038d74806b00d40be40a5811633f405281e118bd02960458cfd193e048c0ef8d6c811716c40b4407980521564013862100062e3c8598163001e018c0308e370a7e390c4b2820f01460722014c027014a00a40db8d750c52083a014ccbf014a000c1de80291aee14b40828cfd00f2339c0b7808b186e060480a908480f335ec0a7807d030a355c0f48c5f03ce01e48584105997e00a40a780a5197e35dc00183bd1ff6041461b807f005a13fc04b417d9bda46520a7c0a51af6009c00183bd037206a42eb8c3719fa06043868ded03d2498c0f38c5f1ada13946bb852d210a06147118d56814b35ec6bc802700060ef40a78d770df61f2c3b9817d014a300c0bf8ce724c63ccc0d285490a9601f46be8d7102f20f946ab824318e105fe01d815519fa07a48968c5e814b05f46bd8003077a1bec3e6870f0f961dcc0138b8f22da35c40bf8ce703de35d493181ed18be0f341ec81a5014a35b20bfc02700060ef40aa8df119fa06d461b80830046025a0becd7b00060ef437d87cd0e1e1f2c6f68cbf0a1e300c0be8cfd03d2317c0c0817f186d06060168df282ff014c25391bb21fd05f600183bd0df61f2c6f68cbf0a1e300c3e1860902fa339c0b7903103de05341b98c5f1ae2014c7b6417d997e143c60180271c7e05a47088c3682d3069c7ee414f9af235ec01380290a7e053c6018f3319fa42a48eb414f804e35ec00183bd029e14fc2ce8155034a339c700807d1be204e42ab804502ee35c46388d57066214c412282331afa35041f286390a0500a60148c03204e35d2014ccbf1af600a461b8dff03de07b462f8ef71ad900a66bd8029029f33f493184e51f7d00a601381a70052339c0b6807c8053022401381a7000601f40cd90c70306355c135826912cd009e6ba8029029e009c01d800307c630dc1ed8d711a420ef40b48d7b009a35dc295817d19fa020c1a28373213e339c0eb8f2882fb009c0b48d7b0052000c1f18c3702fe34820a7c02900060f8c61b83db1ae205f43868ded029d05f60b48d7b0052000c1f18c3707b635c401780271a420ef405a809718be020c3a68cfc82d300a400183e3186e076c69040299aea3484014802702fa30dc0b48d7b213e339c0e68cfd02ff1d3475b41699af2009c014817d186e05fc6908169007644920bfc0271a423e5c7af417d82fa348484f8ce7039a33f40d6896a82fb34846bd80f502d3076467340f5807642da026c39b009900a66ba8d791a4232fc00183bd005230dc0e5802d01ea339c0be8d770c1e060434990890e6e16742cf870f1af633f404b807f17bd03d60168d210a66009c00183bd02d246c439c8703039a03d20bed0a9004d03d605a92310dde33f2014cd791a4232fc29980270006) (ReplayFast.packedGroup 6 0x82e10186630f9d0376078821509a610e410180df044e047406e8647103e37e46fb9127066e0cf41ea804308da0b3c3f4830b0d8604b46678f691eee007c1a9805d07ea0a1c119807d0416080447982f70bce258206ec0df042a037440f8df9098d179e4ae829b046301bc1189074898f037c2698203023a010c167843907aa03c435c830b0ef204b42638f691eee25dc4b083dd00de0bdc60240dd81be134c101822701e208543368779059e131c4b0883705361a24185812d199e03744bb85e70fde253e3b682488bcf0a6c3428ec11d321d9c12440dd81ba388470a44c7a31a1eac3d18e990923145403e44538bce1d4406f8453022a0f7426342119312261c58b8989130e08443a884cd1316257c1698131129e04647748491019e2c9c4a9498b9312261c3a881310612154a4c4c9cd13120b3c4a949899526085414680e7139a26243bc82e124ce1e7c4c582170cee2aca4c4c9cd1526085415589890c0e216c0ac898a9313123438f87b30eda2a4c10a8b1b131127364af89cd042a2a4e1808953091a3b643bc871f0f563a64364807c939b0bdc4e64a0f80fa442c7f149cd891a47ac5f082d30ef20c3492f831f053619a44c549678ec61dac3c38e73211d18360f9860d195d256e05191de9267050c7fc4827982605b46754823a4363672405cd2b12ce34b2306c60d1b311fa636091a0833714c40cd427584ea0942382c06d12b50fae19b801b080e0faa2d9c09f22bd164e9108c108a2b0a743428f0085cf21d44399053141d04ce1738133220112a68bb8705016e02e460e43d19e0e1fa2195c5b303450c96192847902590c966e7816885433d2c8b8826111c9060e6618d650306304a125cd0d056633c2099ced90265082625e84bb022d04ce1738133041204bc1954133854e04cc1259229025e0c04562910505422454411882512060bec1818ca1204a2c8409542a1849648a415089cd15522fe454842a184960c0c914812f05ce2b1409580a7054204bc094847b025640941808ed50de21b045da9021045e2bb2150c801143d092e099824b025e0c045628325054244144828917104e20a417d83031d363dec72d80990b250c961259229061a0c94549424b826604bc8829211245214541808289061a24cc1e8830304950f4647f8931127619dc254424b825e04a407780e1204a2b141808b8d04960b9c14484e710161eac74c9043019e0f4404c801f028a050c11f4b8d91ea24447ea890e8a2b04cc9149211061a0c944e682e9022e01b47e64325a45204bc882857300da08140978b8d064a04ac094912d08de11d423c847b1822304c216914f0a2a02b44f34b8d9a6234cc7cd8bf49643414c2164a9385d22a4a58ed0671a8522d66d98ea111692c566928c09017230ea582cc19181a11145df42d987b60b6257eced71ec9112e243844a903701b405d480b9016206c7ea8824958b04bc4e44aa3a3563c7a543c3430c9e111a4b8c071222125ae6c182af1a0d259e3048d2e902b2f1c64680b9184120060368205160d1f4e0338b06869310e41a442538552094a3e7c6b91f161b7473186aa8f97033c88c45538892154c6c747c3840643e23dbc20317991e861fb903c8b7f0a5c2df4799887e33623bdc52717e51d561018dbc84ab080c12a42538406094a12bc20304ad09461018250849f080c12743e787ce3de237dc20322291a9e0a18d8a87fb07fc1fe45e3962a431a2d4c2030ea90b6e16d8eb2878713647e342ef840643b2175c4bd1c750b460ff86168533125c783420385de080a120c15f097108c63d887aa841b0cd41e14025a086009421b42038df6080c3a8877a84070a6410186fb0b5208c433e824105ee1d44175910b12aa26144bb420385d61bec3a8898f05d616a4884829908aa1bec186820d04060c2c151807d05ee178a101c75105a225544c3807d0d4e080a14cc6fb05321d4417589908df70bac2d4877905d60b44246871f0f661db437d456782863f8409642e5897e0b92114c2a30d1208a46e28d1a846308c42b3918a80e701cc2ba837e8acf098435942418b1a090218cc4d71b810b968f69034853316a4172875105a20c6434482eb0ef201f416d896105ee0a643b28767061603c41188e6b0f463a64096919f12da3c344c385671c2a25da18cc75105a20a6c1758955221601f407382f90cee0c640ab8ee685cb0b941758779231a1ecc3b682eb05a2085414d925f06411dee17582db12c11dde17a828f06351dc621a84c30ef50d4e26783528ddf30ac3778d348e9b1334098874c8ea304c417584cd0e9b3fc44a7861d228d1cf65d08bb307822b8a382ce9717751bfe6068bbb0782305237dd10b20ba01f2377c3c11a511a9e3b38487150d1a4e0b78bdc89bb137434946a19e061c5c73f469386c61b52295c4c30a55197e68d9097029d187630e801517d918765f68fe7000a004c029816a8beb124c14d919f1efa1ff42328fb88bcb034c4004291935a0a4448d45e3852e34422dfc29d052226da2d4c2e522e5164e6458c1f01722f0a2abc57100de1c1475c45539eaa04aa2a8d17111ca17a4770426f81e2346c3a8812684db09bc136453389823742047c6c50612112440a808f025502761da809d099114ae26281168a1f130c8ab4503888a28a227fcc270166312a27dc1af1be113d625e87d2885706bc8024271a2f2)) (q (ReplayFast.packedGroup 6 0x1ce0d9820b0602224403980e31156003400a807700361474290850b05fe391c2fb86c5116e3dfc43a812305a6080c1c443038baa01f2180c4ed00e506ce17f84bf001a005403980e300ee082c00d851d0a42144c2858e470bee1b1445b8f7f014e06cc0918daf0f663bec18088831dd246bc0b384568603451c4358ee92456213217fc0730036482c006801500e6038c03b851d0a42142c45985f7228e22dc0918f7e8423006c19c8e9e81c7006c19b87d680e71dfc1058c9d01c63b9407188d31b6e1ecc3b680e3041622640398807211a0ffa071c07d01c6121c17f84e70f5a1f5418185b904220c0430980a90bd222dc0538fcf160d0c0e03e820b01ca3274180c2ff01c6121c27387b31df612ec19b800d002a0c0c2f48aa30ad60c0405f80a707ee01d4912430185fe038c24384bb060617a4551856b0602139c3d98efb00e601f419b806700de3e0c91288a107ee16f405388b3017a136417880950782470c08e430386020bfc071848709ce1ecc77d807d116e029c40080bd012a205c2de83c110523a2c17880cf07bd0c0617f80e3090e139c3d687d5066e185c309856b0bd22c7c45b9225014e1f4a17fc07d04160cdc448820705fe0c0c07283010ffa1fec38d87d50c2e184c2b585e9163e22dc72892248607082c44882070a16146403e833b08760c0c42c832d10ea0f846a485de865b146428582f5130a22ac05490df0bbd0c0e039908c86030bfc1058891040e01f407288b9053e236c78e88751c86216433e8e93132e201a14fc29f00f90bfe03e85b901ca22e42de88db053f1364178894481cb028c17f40e3a0c601f410580e30152115444682070601038e86f80e308aa045a071c0e308aa233a071c48d09ce1eb43ea87b31df601cc10583370b7a115444682070c2e184c2b585e9116e029c05f87d1060102a600d83370676135c051900a80e7127c24c847f00fa082c346832f0606200c44c8891111a220c25d84e300de1eac3d98f191d323bec19684d70146080c08e80cf0f923c0c41880fd00e60d0407180e701ca0a7c3ac86f501523f7a196c49f0416220c006801500ee126419b922121b2302a181c00d002a127c03b8499066e0c0c46588ad00de0cb49108bd711750cb624f8303115a126446588d3097601bc03e84d70146080c08e80cf10620a5c4104303893e126423f807d066e081c1808303115636dc3d687d5065a135c05182ff156e3f5c2dc88b30d6a374c1698d4910d50cb624f922111422c7c2f48e4d21be22ca181c499093e081c180800d002a01dc237807d00de164c0378207066e135c05182ff156e3f5c2dc830311b6080c08e80cf065a029c05f87170e323a643b492591e2e21647218874865b006c18ec33b0672104c373812c860701bc103801b06760ce46db8b070f5a029c3ea91c508250c0600d833b0672229c464806f1b662c1c3d987ad014e3bec3ea841307ee39fc2f48431012a184c2dc82ff89ae313a0e3c203038d0a9e3a88f48842b0bc403e41c7838e01f20ddc2091b5d06b60d681bb058d084664e820b826601f20e4c1c900fb080c03e413d891628248c640dd85ea41da03ec07d01ba0c0410a412f8d72265208ac7df0e3d037603e830b00fa03743d98efb01e204b40538a0e81bb36cc06e407d80fa045409e8779025e1ae426c807d042a045406e848d0ece1dac74c8e73200e36dc067821107be10e41ea8488827b085406e848d0e3e1ecc92f81398eda201a097c21524be201a08ac115129604bc3bc8309078611d42398c77025904be08a894b10b604544a58d8f01ba2564246871f0f563a643d186c51f8a23ac108864d0921045603e821501ba123408a88c70ef1045603e821501ba04bc4a88db10f661db492f8114825f01f410a80dd0ba6474c6d987b30eda045617b831f0512082c4bf40ff827204f412f407d80fa037424682ff025e03fc06e848d1d363b6423787790e3e3f543d5821109a63c1a07fc0dd12963a6c1818ed901d604ac3bc90d50e3e1adc11f87a9045e4844735863d042219342878c89055e328a03ec12f00fa20b44158303249d01f6097807d134a134c41e883f0606493203ec0dd042236dc3d98efb025e03fc0678115012a01f41538c9b065a03e40f980c080fb0374815898117f201f207fc0dd1b6e1eac74c80e7091a3edc07f431b89a6080c87b42fd8406451216dc203193d0b3e3fc919e81bb1d3406e42998406045206ec29905fa085416d896105ea03744aa429985b6258417e8215106e20e416785c50ef20b4c06e8955051a039c18d87650ece39ac74c8ec112ee0a644c884550f5e214c1084299a33e0844269829881bb0bf410a82db01ba2582167c2fd042a0b6c4b0898f059e255406ec0dd05360fd2167c2fd042a081c1a9831d0ece3a6403e86c92282121c167435385fa085416d896105a61de433489911e6a0d4c4aa42ff85fe04bc2a942fd906e20e492842db85b6216c4c842db9c86255416d8779098e08442698203045a0c248f242db861220e416d82150d7e0b8472189550cee0a540738a8105910b6e17e812f05b640a2263cf231f990fd64c88301042a39dc4b0897907e9037679a83f50ef2264435b82d301ba0844287830d929e1ffa06ec3f513220c3406e43f59e6a1de416982030546355a1a9c30d00fa0aa478485a90ecd0b3e10884551321) (ReplayFast.packedGroup 6 0x3600685b28a2700344994325801a0c92285c00d20a513be0068afc8453003411444ed801a159a271c00d0cbd09be006826e89a3003482b414f801a053a267c00d13cd05ae006816a82d300340b444c7801a2e8a24cc00d0d4d12460068c90872300341c84489801a196a22bc00d0cf50886006822088a30034449443b801a396a1fbc00d13bd0fd60069256875300341d443ed801a17121f5c00d0dc50f7e00686da81e7003407943d5801a1c721e5c00d1f590f0e0068e84871300344774379801a3b5a1bac00d1d290d4e0068dba86770034291401f801a007a0c1c183067606140c38bfa86773bfc65e433987fe26e42de89ac866f003423a805b1bca007a197c00d08fa279c08f80928143026c050832d801a396c094431d836a37c217fc9e500f90bf64c984e6854f09fc420412f85c204ba13fc6890282051418580f1050d084636290ce827318a40e4410d821a042c09c41c39c6a13ba09cc3cb00f904ce0e1807c825f1afc8674105801a059c007805d02d50396881807c815313343a88131023101ce09c87b2804b201c1ff401d8d72136421c812f0cc23e3c2688e0705e2114200dc00d02863f8200ac0e7052a0092006d0df0152007410580e5001a22fc44f90eb09a6375424b88db053636c445987f30f5611943d18f191d32446c906400d801a02a400e851d0a42142c87584d31baa125c00a86d1115601bc79e88590bee462a00ac0150152003400e918d0f663bec3b690eb092e11bc14d824901520a6c303801b02b207ec18f82f3025a029c8d7886b22fa213200ac4bf003a43ac24b820b0152220c7908812801b00746ea850b01ca02a400e80730a2604148758497001a163c21888b32286237a006c01d00e60cdc00685130a16005423f849700ee163c2188d971b12304458f8bc906ee17a445088ad040e0792082c20b0a16039428c85df003a227c44388991e6247cc21840e5803a43ac23680e5020a048c378810504220074267801b066e0cec28c850b080e0fb41f54105803a133c00d8fd721d611bc18e40e581aa0bf400e40d5814601f2054c07321be238400e8337067643ac6ea847f11ae12fc40f86470416227438f87a91cd63a3443c86c511d5007600d801d001a0054266859900ee142c28980a900e6163c86f80e504fe0354037810518260a9c47040d580360074266859921be01cc06a88ae820b01bc072801b003a003400a84cd0b3201dc054875121be14642858c111806105c36685df1829039600d801d001a0054266859900ee142c28980a900e6163c07287510a3a437c33883371b4a30646c88d7d06ee22cc16991cf10d5039686f80e50416227a072c20b01ca01cc8f1889c81cb00740728105026625bc0e9c5d700f904ce1058886820b0414072851d00e6142c86f86710a32221c2ef8133106a36a2082c01d0036105c27940e58a160ef4054801d00e6006c10580e5229e39b2072c073113a22344418379113102a600e87070035007686f807300360cec105801d0152039444f889d111a221c3268bd911061f1c86f820b01ca227c039889d111a193405488870a3a142c33885190bbe19fc44c40e58152437c00d833706760ce40e980e5119e22fc0fd810508260fdc756862312c622ca082d0df003a039446781d31b6e1ecc77d81fb00360cec05380bf0f8e324a072c1d3020a02a400e80e5022e1934245801b0e3e04f43d488511cd6467c8be886c81cb074c00e810509160cb486f801b0676039445b8f99014e3c7c3d98efb05fe0354188c1fb235d0bfe00e832d09163c7c3d587a30f5239ac3358f2f05fe2f64438917110a90bfe43591711099039607281d385fe074c2f4807321be142c054801d020a122c196851d0ce2006c18888cb04fe3c7c6cf87a9080e39ac2c1919f10ed07960f28e4c862307f4245871f0f661eb43b687d51e2e17bc726886d1c86214217fc1d30bd20074082848b0152437c46f88bf20aa1eb43ea8f451051074e00e810509160cb486f8f1f0f661db40e988df231617bc43041d380e6437c105801d065a04142458f1f0f661db43d48e6b0a1602a428c85df0a3a19c464e81d31196045c78e85ef10e2390c60741d389163c7c3d48e6b066e19348cf8d911b52074c5d4886c83a722dc05383c10ca90416054801d00e6437c46688e1117a120408288dd20aa07f43d487ad1cd61f5478e8e4d10f217a45d44105803a01cc466848121be238400d833b0e3e1ecc77d80e5116e3e6405388af1e762092072c5ff003502a600d83391d3e146428590df01ca17842dc8073001a0cec26b80a301523c3c08281d305fe23720e9c51d00e6142c86f86710a26163c1ba8da4820b142c28980730b1e082c86f801d065a006c28c843b04fe080c17f848b054e03546bb8f1f21e61eb43ea86110bd2074c45b8d09020a361418891e3113d0cb686f84bb097e233a17fc01d00e6437c105889d1d7a22bc10391ef1049007617f801d01cb039403e401d80e6437c19688d7003a1474285867105fe14642f080a90b2e2f246d2432d84220bfa180d17f00f90bfe03990df1192235c00e851d0a1619c445c82ff00360cdc6c8833f1b3e107445542ff917201cc46b90df003a236c28e850b0ce2146446985df0cfd0a9e86f857101a909fe86f807304fe23720f3ccf11a6e079c69241b384060f7a071c131054d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a36ecb4703a22bea36dc20b087211c423483a50742187c368c6d10402081452546d1923e081c49e46bf84063f0a35ac69b07821a9e5cf86cd17011a6e56b86cd15c1187e30f85850b6d066e041819a8d33080c08e469783a22be233fc13f096610f4238847308ea12b4234820b01aa0fcc10184910b2e090c12682390d2e0e9435780f50cfd1a5e23984750abe161c33fc28309922df232fccbd19921a44661463d887a17da2fcc2031b1d16fe8cb91228b77015403a455d96ee05e459e452387be02a209cc139038113c63158625039513760798f11003d132e0c38b2a802b039c18f83170ec61d9c3b587530f463a6473982630d361c7c2948014843b20cc2fc821c89870bd44c6407780a601da06cc0d90a1513061468eca891f1ae426c8e550db90f1e70d8ef9078d11fe8c68e7d0a41107e42e831e879328046fc8a16833b06740994215842a148a138c1410cbd04be0978ede84cb051431e833a8437080c138421985361e02080cbd51eb50296037829b1649023e098905f011e13343c8861d1255023e052820b011e040409884cd09e211bc09380a701c6025405480cf04323bbc3c9871922d1086609884cd09e211bc09380a708fe038c04a80a9019e1e4417f9241138e07ec8038ef30179040609884cd0f2218740989146814b04c426687910c3a451c04e8791099a04c46f0820b011e3ff405286eb14fd029607180950262417c26684f108de049c05380a50c3a11fc05480cf0ea214ac8a38a5f14d20eb4080871522d104063c18581079215743668c9e814b29c408b8b11152d023e0718095099a04c46f08791011e28bc0528a5b0202417c52640a5813a28ec265905f148a02945264101899a04c46f0809d011e28ec2628791145e226c05480e3007e025406784411c360cfc1ac87930f0a374404c8a4502d6107c0578bed00de302a047c0a9019e13042478eef0f1a10d43c8809d011e28943839241146613744d6408f8f221304247808f02020cfc3c8809d0152038c01f848f08820d6409884cd0e0e16fc30e8c0c82031c1c513408f8152033c2478eef0b021f943cb87090f1a1d4c32684c3090a10d407180950f2204c4266809d0d2e0eb47d3888110fa21fc8068343011e49041ef85bb13d626ac17986b7052a039c33b82630d32372408082650436086408487bc891f04c418d80a9019e1e4404e811714521c1c920848f147e26c44ed806f052a039c5a287888c5b04c418d44c1898204c404e86eb20be293a260c0e3012a1e4404e84850c5a19fc51e870709820cfc3be467f813a1baa316c6eb146116fe0378a268a6f02ac4f744c98b7e14da212c227003d04d606a81d307dd0276757849b092a11b409a8e89084a1d4406a84c903a602742cb84b707660fbc023844f0e4248ec0e4862d0346390c37682a923f2094233dc909125e0b4c48c467982de38a2335cb3d16821b3459a4611896a12cc3088abf170919866018c190d9a305200dc05300350ca61948c108b9f02bc0c940779eb23cac03b44fd81b6035c00f43a9844e0aa210fc225055108761d885cf0751064e06b80db0035000639f8749043a087c00084fd0325197e043805d003d196e55884b88c232e9c25c45af842e094a1d5c4030b5d079e0ea81e6850f1a24143437b8bfe462a132c6790aaa09921b1c7ab1e321e9c3c3806f1e720d8c1d5837a85c31afc17082ca8c1b149c2aa817b0af50ca61948c1b016630a22f3c5311c491786405860d0c1e32ba0d3c457034d1776126823b1bc5111e72e84468237080c08d45db84062e0a193c215064e1baa050c0a124d510062598401244211f2174c203000506b651c82e914ad01f60d6807c801b003403e45138a2601f22ecd1f100f9175e809807c85b30b6403e409d813a01f2193c32700f917563ab807c8933126403e42ed85da01f2248c49100f90e461c8807c8993132403e45d39d6a01f22e8d18100f9172e3aa807c88a3114403e45c99d5201f22e3cf8d00f907160e2807c8b8b3f4c03e42df85be01f22d9d1c100f916a680e807c8b33441403e4597a0e601f22c9cde900f90d4e1a9807c8b1f172c03e45718b9201f20dbc1b700f905460a8807c836b06d403e41b9837201f204fc09f00f906be0d7807c834b069403e41a9835201f20cbc19700f906660cc807c8133026403e44d58b8e01f20e5c1cb00f912262ed807c85e3176403e425f8ba201f20a9c15300f907060e0807c832b065403e41f189aa01f2051c20b0146287412f8aa914a2056428e40a384be2aa40f88a51092601f435c82f10912028c2ee8fd320e6191c123823d049a3dcc0e583ff03e6164c18b448984be2aa40f88a51053601f435c82f109b2456c17b831f0ec61d9c3c387a31d32122437086470a2a24fa244c1f100fa23442ec85c906f21f8c03e81f10b92176446885e90ae2180c24445719516395c54d425f8cd207c6555858f03e215c452883ff1dd61d8c3b387531d3224fc1ff859301ce29447068ea7020507c650e86c50b1e0ffc2c9857104060c246c7879f0322085c2cb867d0de6383477a85e904be1d1c0f8459794a20564554459385f229422c7caab14a2390c50e82d306160bdc1018d6c8ae3294414b893e8acf0a342a9c0e71565148e4ad807c8233080c08c452185f2397a28ece4307fd0afe2af82be8a3311ac23c847719d1) (ReplayFast.packedGroup 6 0x2b0c1cd81aa82770f0456d8add07362ac207ac20b16de2d2c5b88b7b16ba1b340628b47033e2b541e08a3d018f080449b40c5841612d40c882b3059a27e40fa8916818700cc0158239049a090c1018373027e12d421e8433095a1b2c3708353035e06fc2a68b470276030c5b78b4b16e22dec5578b5d15aa0cc429a8639056600bc16b875d0eb61d2c3b982a50df2000411183470ca2168c2d080c5018e110c33b84ab039e073478240c3896a00ac11c8203049a12b4370813f087a0d4c12180c308e611d4141820b01ea161c26440f5841611cc23486af0991030e25a802b0406093425686e1027e10f41a9847108d2157c07a40b78066082c0158239049a090c101843908e611d40618283016e2d1c0d78b8717622d4c5bb831502ea1864869818b03122e9c8548ac682eb00cc05b8b47035e2d4c015824316ee080c5c38315049a2ec423984750472030c141820b087209a45d7817521a6062c15f8ba682eb00cc05b8b47035e2d4c01582430472030c23984750506093423486af09ca077457a40b788e611d401582430472030c1418033027e2d6405b8b7702ee3ef485e40b7805608e4101847308ea090c0618283049a01142388469016e2e1c0df80f5032211cc23a8283096610fc2af896d0126138c0ba4173971610e423984690d5e05e45c240b788e609641058045087211a418a817316d62d9c0df80b70d5e2d940bcc18b21a502de0c8847308ea0a0c259843f0abe25b404984e3016d05ce18a82b300020b52061c03302a6082c0158239049a090c101813f096a10e40bc8b47059a030c0df8b8717622d4c5bb8b67062a0acc0b98f1313f226645d3858704b616dc859866a82f300cc105802b0472090c10181af170e2d4c5bb8b67062a05e483e8b3c82f311c423490c721560e920bbc47108d202141d240c3827e00ac121824d047200cc061847108d2431c07a40b7957a02dc5754175958202dc57740f581ea0e92061c203041611cc23480c30d5e13240a8c47308d21abc25a8191059a10e45b78b4b16f62dd45ae8b33056605d448789170c9a2452061c191038a082c7de81470736030c85e8b4a8187080c5c18151096a080c0c882cd169226d415980c282a3073459c4147840605440a38b3503c62e220a8cb3303c62de20a3c20b02a2051c5694151896a080c0c882cd0566054418a89b5018505464838999136a096c0c48ab8828f2d2405c8abc818723d414b89988067054c105802b0472093412182030cfe0dcc09f84b508e611d425681b5034a06dc5a382cd0dc200cc061828300822e1c5bb8b6715be2cf4159825b133a23d40d5817707362b1a061c55f1e3616da020c0411702066c56b404188e611d4141804101861b340a7819b15a6051c567414f96c22cdc0a3c2b304b626a2061cb9f03362b82020cad503362dc2019c02b049a12d42568203036e1b8411c81a5059a2d1c0da82430cfe0dcc06180410065030e2388469074a00ac042c0571d0d010623984690d5e010403c819b15c22b4c56a8add0d360acc3488a2280f311cc23a828308d21abc5cf8b7116c22cdc5cd86cd04b61a444f4404188e611a43578b8117162dbc5c28ad7166a0f043488179126900ce015824316ee08e45b38b3d04b611cc23a8283049a11a43578147174e1574481402b80820914019802b0d7e432455d4033840612b401981bf023900ce10184ad006601e45a3403386e6080c02085490056053c01d823b027e10fc09d86bf21923b8c5808b4f16922d4c57480c300660cc41598085073a1d0437b804b0dc5053e1058b81169a2e1c0da8f330a622b5c5a383c10b36167c3ba87cd1e8e1702015c041048a08ec10184b50056053c5a382cd0d7e05441cd8b83168e08ec0e882b316c50746101820b096a08ec166824503a20c545b941d183ee241a0a8c151027e3b8c0f081d1039a2cc20e8c20b08e211cc23a84690566074457981730d39078609f803b087e1c1a0b9c3150316241a0a8c1cd01ea2cd20a7c203095a01e636e811c805700ac0208245096a12cc25680790dba053a03cc04100f2080c12281e080f312d40208245005612cc2568079029f2b5456680f90cb501e65a38151041612d4020823b04060b34122846908e20e841d285490cfe04fc21f8473037e187c03c808704e2053c11981730d2e03e4584417384162ccc5ae817305661c2234bc189062a13244918f150cc616f436d4233839a2ae203ccacb016e2bea020c14900f21afc36e8b55040606fc0a98b0d008204fc23884690d2e0e941d08ac90c3e1c6c11980f916f51c6e5a38b8b041612d421f82cd16d60acc0e88af904e22d040b98709920e081c4894697829201e435f86dd168e2d5409f8ee30d2d05260da86be80f32d6435f86dd168e0104101813f096a11c4256846900f22e0410581bf02a61b845ce86cd03a22bc4771814907411b6e10386d1840a249a0a4c43f08e211a47718271074a2b0c59b861f0e1101e635f8203029201e41018b830dba2d1c101813f087211c4234820b037e054c36881d10c3e2bbc77183a482931afc36e8b470082080c09f84b5095a082c0df81530db61b840a484450d9a1c6c77181d115c91c6e21f847108d20e941d08ab50c3e02dc572827115fe1c260b99163124d1b7633f91e88db71afc09f81bf033e054c36d8ee30db91c1e02b86e38132)) (q (ReplayFast.packedGroup 6 0x17e2358c4b102351a9e1d68b3e8d3b042c16290d08853310463580b3182905c636281708407080c2144139840604e20bac20302e90476101811c8293080c0a444f1840613c2247c203091d198610186608597080c16540a184060282072c20301c9171e10185c68b53080c2d442118406084234dc203227d175e10185d685b3080c16c4697840631b233fc203223919ae1018a848cb7080c5ca4651840625120dec2030379187e1018cce8c33080c3cf46118406329a11fc203047d172610185c88c17080c93545e7840630ca2ecc2032429072e10181ca875f080c1d745d1840645622e0c203238d16ce10185b28b7f080c8d445b784063b6a1f5c20307d516c61018cf88b47080c576419d840606722d0c2032081070610181c0861f080c187459b8406353a0e4c203039104ce10181328b2f080c5a64587840634622afc2031a7515761018b8e8593080c164454984062ff229ac203180114c61018d548a37080c66844fb84063472277c2031aa1138e1018c948957080c5f542cd84060b32163c203058d11261018c588887080c6874401840635321f4c2031aed0f8e1018ce687af080c6ab439d8406300a1a9c473050a47621a2c2031a423adc61b434197c6341219bc3b50971005633b8014838702a407183e307ae070a18ec20303820f8c09943159e961f0a189c14504a90b5610185d0857f14b40b78e26854b080c2cb428b84063cb465f4287840635d2141c203197d04963628e93024a112212dc20309923e8a119c02d1c31088e1058212841f0dcc2274077840601da0e1c10b038507d63668cc883e327741468a4e83c30ddc68441df86e61f72019c037010e00ca0e7c1cf1b4636843058d3283bb1f9c09641d18b6213ba0e7d21f1a6a18243078d3682eb143428d85df02e907166028d7f06ee36020d5c1a312ca405a0cdc02d03bd06268cb84010b7d05ee2468ea282f30de43794177805e14c41e08dfc818f135c06340f381e60a1a0bac13f028604ca0b9c4d70b7203548b741719b8e1bb42d2837882ab0c2c8c580f112d105460a880c91d75054636283091d760cdc095411d899a04720a7c2a31615009e0898e0707d2009a0a4d1590591051e35882470d5104ee31586aa81eb330c658817b179d031e06a83f2818b148c07140c381aa038a05bc0df0f6d01e610180df0b2d01061018d208067014c00f40158536122c17c8014800706d421c80010e42000c0db8439096612b41f9873d022d00ae0d58ada800706dc00182390291000e5d984b3095a10e40008721036a0fcc25a800302aa2d1c10182cd0d7e0934370802b010600cc2cf8b8116c21a9c85a4033849a05545a3802f078200cc5c7402b8872000439080408007080c0158149096612b421c80010e4206d41f984b5034a2d1c166824d0dc2000c020cad915ae2b4c34d82b31f25000e25a81a5059a2d1c239847500060a0c25984ad0872000439083f30dc2010403c8b81029e2dc203cc47308ea0a0c01783c10066083c4e84041896a0694166843900021c840018b47095a1b8402086b50cd604ec35381e3004612b40d28b4700020ddc019861117062e243158df48057052425984ad0872000439081b507e612d4101824d0dc2000c101802b049a10e40008721096a082c0d28b47059a01041a0833f00f200cc569869b0566283203cc47308ea0a0c5b78b5f166a096c3e288fa8067020c6f9870b0e221cfc381839d0bce0acc3668b6a8057093403380cf08e611d4141843900021c845c08b61173e2cdc5b880790d9a096c105856b018e1e3c4e34003836a12b484840018006080c0618000800700cc3658001009210e47c2813f08e611d4234820b040600ac001835f09f62d1c05b8395018a093411c86af01ea054414184c881eb10fc02b801f225a478205bc001000613ec5a384391f0a04fc21e849107b60d7c015820308e211a41d38fbd0abe165c239847504720a0c0a34003800210e47c280d50002080c01986cb0a9611cc234874f018a093435780f5016e000a062c00104060312015c001041610e47c284b3095a0c7401540f5887a10e43388bb8816f1b345d94033840600cc0008439049a02da062c439016d030e21c8f850486165a05bc5971f0900ce21c80011f0a02dc0e984b503e2082c019917b0da2063205bc43900023e1401984b3095a02dc1f8838f159602e457140b78872000406a8f848067082c256800108723e142598b59036a00ae2ec8212800312d433f82030056090c1268239041600cc06180b701ea03145a78b4d16921b6406383c115a2067c5a382cd056627e448b82d7051600043ad40c7947a0a5c49b40c58cfe080c0158243049a08e401980c3016e03d42dc84ad018a031c0c5818902e21844335855f215a04ee8668ac8818f031406180b7041600ac11c824d0486080c33f84b5087211cc063891b0b7a1ad4491819f0c322d1c16690d3120e2e2c1598b6a818f03141b9867f040600ac121824d047200cc06180b701ea0c541898b8116262dfc298813b0d6a1a6c1a2808102462bba062c67f040600ac121824d047200cc06180b701ea082c063819f168e031409d8926818b082c063818b031204ec0b980c516ca2af41cd8b6282e705cc560839b170504ee18a810b1625031e09d831517022b5c1e080c6827716e451e89270316062409d8ad91736) (ReplayFast.packedGroup 6 0x82c0e18213059e0dec33e82dd10fe0ec41a488e9054a03545148475087e10f40678e8b0ba6086c19e850b031245bc24483ca83bb082c1bd867d059e28b416e81ff02aa28c40e182131b661eb43ea848d06121b1474985e903ca184c51285b9076204447ce81dc86f7082c16e8a2f06f627ac362845f1ece11cc474437b84160b740e182131b661eac74c87a30f4e1d4c43f83eb0d66089c19042dd8416070c109815514620b3c6d987ad0faa1ecc77d87a70f0e28b416e842f0416231451284d707f9055610581c3059e055416e842f06f628bc4a68123112d0dee10582cf0386055421782dd0d7213641098db30f5a1f543d98efb0f4e1e1c516837b13561acc8c580a70bd20bac1fe8a2486f7082c26c81c3042636cc3d58e990f4636e46378647019e39940d983e7004e3a3c2818b9882ab082c35c84d90386084c6d987ab1d321e8c3d3875310fe19a45178155087e12cc2e9850b0d6607741f5830913d5055610586b9178a0dec4f584d90386084c6d987ab1d321e8c3d3875302aa0fae105868d1356039c33b8db9052a31bc17d8647019e154a1bdc20b09b2070c1098db30f563a643d185f924ce3a0c51789ab1b7231bc32380cf0d763fec0d942cf841621fc22982cf146213641f542cf8416070c109837b145e46343d98efb08fe123c35982ce891f082c24781f71231123e10580a71e1602fa229c45308ff082c0e18213097e12f451891d11449114e1058f0b1232070c10982dd1b5e1ecc77d911086f7082c0e1821310fe123c51884bf06f60b746d787b31df62464785911086f7082c0e1821310fe123c51884bf06f60b3e4d58fb31231070e3bf820b0262114c5148a2f0152033c2668ee913560a5480c8a310ca21ae40e186ea825f1a3430382ab025e0b3c1508159138d0b3e1098607055601dc72185ff17b6463405387b31df6056436f807a843307ec23f42138416084c500821914ee28ac72185af138108661058a2b0426280472189c105f2115453681fb090e0a34073858912f5084e1058a2b059e29e44548219044e1acc1098a771c8201dc2c3c4b10643174c2854213841628ac10c88a906160b3c53c82a307aa028c103820b06160b4c17b82130b0d08664e0820b01ce28ac14682cf14f23bac10c876714ee3a6422a8a6d090e040c49642cf841628ac45483ed0146081c3348a7705360bdc18f87670f463a64544892c827b027c3714077859e0b7409e864f06420b4c3598e41096201dc18586b505ee16242a446b58da64632190c20b0d960b7419086b51ed617a47218a0120b219ea35ac20b05ba0c8435980a70d961b1450091890f663bec36f867a86431acc0538e410d8a280414d89670641193e4e0829b23121e9c3d487ab0f0e1e0c73587a30c9e266c3628309091612fc05581fb0fe23ed47f48095045a26fa327c4bf05a6467c81a89bf0c8e134c06f881f0d320cf404a8dd1054a26ea09ec13d043228042d7c619042e039c33b828f1565086610580e7092619dc14782590d1a0b4c17a89c304322ca43b18647019e1d4c2a9c5af04c504f633b828f05ba12fc8c6813d0f521ecc323864d0f061db44e1855313fe134c06f881f0d320cf404a80d51ba227ea2a9c619042e154a167c62d02a302a406780e3007e04c42668ee90c9e26fc4258eef02a23984167899a8c9f02a406780e3007e04c414d8493099a4064452852302a20bcc4ff85ef85a62ca216ec20b144e0b7453285ef14d6193c534829b015204c40678ee9137a406406f8a628c9f0b7435a45ef85ba29942f7877f14d117be10582dd14ca289c14d88a3011e038c054852314ce033c17988050ece3a646378f3513790b7616e8a630db2136406f866d03663a3c35c8e6485bb082c51386dd14d2122c36c84db086a36dc3d387ab0f661e8c74c876d05ba06cc04a86e1137a3cbc3f59131086e1b5432780690bde412a370c20b144e1b6417f86b314ce029c1038b0285bb082c51386dd14d236dc3d9876d0f563a6414d86d9019e31bc4de82dd10be27f236ec6690db31b7453586d910b627f236eca69091629ac38f87ab0f463a6436e8a630c9a145449446dd94d61b644fe80790db91b661058e81144d1ad63bf8a648a333dac87786b289cf15d48de42a184160a82210c4710a310f0e07388e68543186410f82a085c30f0c355407b85c201ec334890485c30b841ff807b120a20241f642e1841623dc550820b0552082c21088ff120623dc24584e70f563a643d1807b120a0b8415280cf12ae191c33fc6b90b890b86105842111fe240c47b8a8305e6081c303807b120a136410982f71696344c47a867f1eae0b841f2840317b5108603d89050dd6082c04e83ff11ee202409880e30a461dfc21082f312060df447c407b8d6a23fc3bf820b09920aa447b807b07fe081c1098d1680f7082c35a88ff099a1dfc76482a9099223e403d8ebe8d6b1b6435a885b11e91b6636c820b120623dc16988f50992463437b87ab0f461b8237bc2df00f2033c70288fc8dc30c2448186dd11fa3fa43398f648dbb134c22f46db84160aa236cc20b11ee2a841058903231a1ecc3b688f7064307ec19046b5841623dc16986b70d6a240c72c86470c9a23f426980df08b20aa434c82570a96035471c46b58416115447e848111ee1ad4368c1fb13a91ad610582f711ed07465d4830903a2))) (q (q (ReplayFast.packedGroup 6 0x205401c912d24691d361e584128cb3004c32c42038746080c00a474b86161acc7b5850b087e25a23a4cb4717260abc2ed4747839644ec0e04741819e1a6239fc1b707dd16d636285f911d616d47b3846d22aa0de21b4c369002906660d5819924311cf693680148e43033c152449b8936005238ecec700291c6e18480c48e17372c00a470987aa3a2c29145d582820014007805d02d1053626b80d50396071c04685d50b1a0534152860b018e048c259869d0655175606a81cb038e0b5409182a50e1217540a680c7058a43442514709838e023442d89648e0f033c37cc21704a508ae115825484170aac0ce41f1841607c212dc20b04b514de10585368993082c26443a984160ea210fc20b043d06b610581ac8673082c19c42538416094a148c20b05210636105818c8def082c3f046eb8416434a371c20b101d1b8610588948dbb082c44446d984162482369c20b10211b46105889a8d6b082c447467b841626e2338c20b1091193e10588448c97082c423461d8416246a2f7c20b147517b610589ac8bd7082c51c45df841628da2e0c20b110916be1058a448b2f082c5214589841624722c3c20b13dd154e10589ae8a53082c5204523841627c2290c20b1361147e1058a488a3b082c52645038416291a27bc20b14b113061058a54891f082c527447f8416296a229c20b1479113e10589228887082c48f443184162492207c20b124d102e10589f687fb082c48343ed8416218a1f5c20b13310f9e10589ec87ab082c4f9437b841621921b7c20b136d0d261058a568627082c52943058416292a16ec20b13f10b3e10589f48553082c4d9421b83a603540e48ce303a2128a109c5c11b3d055624f84f6800310e4000872082a30e8c00a412f8a1a04fc28f8671062503de64185f881b30c1411282c880ef14fc19d407383f61482012c29b01ed00760e381c10a8a177a00ac01d004a00544348073004a005400e808f042605548c487b30eda21a403b8a050186230c4cd40c386160a8c1ea4077804a005400e808f0426055443480770bfe08644cd86b31ed6089c2c3401582aa0bdc00a82d3003a023c10984bf091a07ec7cf4015803a0bfc0aa801d11620bdc00a89c7061607ec061831f05120a6c1ea8a7e8187007404782130ed639cc6db8db114e601e4530401582aa07ec0aa828d003a023c109831f002a1dac53f8e730435007600e80c314f6124c0aa8025140604bc1ff82f501b202a419380cf0bde29f206cc155003a030c06c8a7a825f00740618a7b02aa3ba409880d984260a6c06c81fb18e60c7a06cc01d02aa009417b8a02818700740aa802514060bdc0aa877f042600740128a0301860ffc915866914f9030e0aa877f042600740128a03111629f424686d080e70fb4503402586121b140aa85bf018a084c00e807303f6030c9338a7d23121ecc3b68e430049030e0aa8213003a29ec00a851c80e705542df80c5042604bc65a82ff14fe0a840fd918900e6271200ec1550186007410940c381860c2406c80c48187030c0aa82a904261dfc0548327140a281c06f81508553055400ec01d03bb36cc3d9876d163506e634c81b3812a026404f8b0301c3029c0b440d98186084443440c3803a0364109877f01c20c9c05480cf0556055406181dd240605ce7618c6e81c30a340aa40c38186036410980e301520b3c04c84cd05560384082c20b1e8d03862cb84430656090c09940c38416030c06c8213064e1334098861d01c602a401f877f055606cc3038155227244dc0dc81bf02ea0b3c08287b505522a8433d844281870364061821281b30b3c0aa801d05ea13046d9401d836600744cd830901b2084c0aa8db30f563a643d180e1138e25344e28a8900f5038606c821302aa06cc1848db30f5a1f5410386071b8e17a47268613137605cc1528079067a033c74589be803b03641098155040e06cc17b801d137e36dc24087b313aa1db44e3831f0cd20b7200ec0d90426055410381b30c0e12346d989d50f66271c3b6801d05ba0c7a06cc1b3109605543bf80e3015204c44e28523007e033c14d82f3100a1d9c3d18e9912ae410c32380e1240e049c4e3807701b2054216ec29b13890b3e1038154836749040d9421b88aa47d20d9c1b304261acc0538801125e084c0aa8db30f661db435980a710023c5c72189088367084c0aa8db30f5a1f543d58e990f461acc05382071606025430386b9111613640d98f6b019e17a430985b91cca191c22787c912ae45bc8778a7083bb055453f82d31409070e16982e88313046c0dc8c8c82ab082c0aa818905aa28920c4c20b02aa3ba44d581c304262fe448c41558416070c10982cf145a36cc3d687d502aa28c416e81ff031212bc26b8a25086239342f491230816048c23b86f08313082c1678a2d05ba07fc0aa8a310386084c6d987ad0faa0dec0c484b70d82077415280cf08aa086c51485e91d16184c19e81728437082c15280cf01aa070c109887f08aa174c06b8a290a163a2c7c3833d06de124416241dd8416070c10984bf1b661eb43ea8a2d10fe28942188e4d0bd2103c05380ad015e195427e80950d3106261058155146207744f586b706f61a341678a2d03fe070c10984bf1b661eb43ea87a91cd6220443e8189144a16f472682d10d9e17a42f685eb0a523dac22a89ab14523ecc325879c8313) (ReplayFast.packedGroup 6 0x286a01dc2ff014a0022012c0d500510026488806d029e287c00484d90b52024c8a089a30d12088c18586b32316174c0cc8261225a2f42004c14f00121b6c344814f00121b6c359802504c2462a012ca21029e002436d8c85004a1acc18583a910e6014c01d42e58ba23902029d1a50ba500ee28584a70ba21bb2012c14f0db61acc053830b0752287c1ea806d040221cc002800f0f1e175402982e701e63a9411b8595079100261ea8009004a01747a582b7134500960078005029e287c1ea820110e605a435982f3004a268a004c2e500ea002406d8037007617443e183150d6609847b542e5829e1c1450f414f85ca268c359830b018603c443982270546053c7b985d504c204f47b585d10472088c2eb42e5856e0f52167c7670ed23a6438c80fb05ca030215bc29705f2230c0ab8e0f03590ac620e8369073d0096249868d051a096418f83170ec61d9c32387531d3200943838c6e8373033c32386f8831b0da420840e5892e3c1a052c1dd0125028e26c81b881270ac433480e506160bcc04980a501461d644be40e581ca09fc35982b109b21ae47b5818d08121e64190418d831a039435982b10d723dac84980a5059e0adc21642cf81ca1acc0c682b10d723dac84985e9014e029405182b7059e282c1758a10859f039435982b10d7213647b5818d21260adc3a48f4c856f0854152824d0cfd0ac6158809301ca1acc05380a5014636cc3d98efb0dbe1db4049886f128d0ac604980e50d66029c05280a31b661ecc77d86df031a244a0d6c28d01ce01b4100897a831b390c072c0a501260ffc146818d01c9049e3d9876d1185039617c8784814b024c09880a901c61dbc3bf905f019e0254237849b024e01bc05380bb014a1c5455285811c360b54548409381ca02a40498131019e10e418281ad064e13da072c09308720c142198319059e028c24082ed09ee1adc07285eb056e165c21692050bb60ad41588b6317260c2c8ec42b78126028c25680e50ba610fc370850b0d660ed41ff40e5854a033c051809308720c14745833d05da13dc072864d0692191c25d84b5096610f423486e1018e124415b83ff1f66113a15bce1d0ab23daa072c7210f91024e04980e5056e1942172c0950e810ade19380e589ee039409880a90636033c18281ad9dd21dfc1ff875920320d22072c0e5012613dc18c82cf014606b424682e50c8e0ed41ff86810546164c227822300da07dc27d84ab00b20e642dd40e5812617ac27b80e506ea028c6d887b31df60ed41ff844f00da03ae0fb897281cb024c2f584f7098a1b8436680eb02621334054831b0b3203940b580cf01ae0c14053850b0896165c3c687871c563ba43bf84610eb23fdc1a440eb89ee1b3404985eb098a0c6416786b7014606b426d8455060a36c421a84470f922f643d387a9077e0f04067849f0f0e0adc3b882b10cfa115c14c841908fa03c40908c2f1872195c075822e88af024c2f580a3035a36c43d3878708aa0c145ec849f0dc2026404f84cf08330d841b48b230b2d0dd6049837506320b3c35b86e10262133405480e30636039406780d7027a0c140b5879500be0d2433e849d099d0ed62f58bf9089d0dd62f584c506320b3c35b809f01c6028c0d68daf0f521eac7358e990d9e191c2c982a3089e44c41ff40938832135c37085d305aa035415280790262033c18280a31b6e1f2474587ab0c8e0cf474c85c709ee38141a4871b076a3cfc7d0833701260ee41b984891c0e047c24f845708fa0dac1ba471b819e1b8427e871b07fe1e3e642830b0ba91c6e37080e71d5619f424f836d099d106626b831901aa1a6406f83050656135c34c80cf01c6028c3e486471d160cf406b8fa11bce02340d786b307fe05940738251051205ea18cc6c509423d9c42d8ba908e6158418c81ac829b074c0a6421d88320872088c1111391092e1258040866f135c19b41718b7e05c2250c2110e3510be021878e818709fc061409b813647821b9c373085d0e9e1b984a086af0dcc1ab435d86e60d721acc37306b100561d38014873f0e7c00a43a1874200521a7c34f0029105620a8014883b107400a438d871a00521c7c38f00290d2e1a58014870f0e1c00a4383870600521c0c381002916362c680148b0b161400a434d869a00521a8c3510029162e2c58014872f0e5c00a4395872a00521cdc39b00290e2e1c5801487330e6400a43938726005224bc49700290db61b6801486d70dac00a449f893e0052396d189091a039c146872c8d2701bc1ce46518cd206b2176c6690d720bb40d64391872219420c3c791182103d607a80ed904e061c34940cd81da0332213c4270029116e40d87130e2e1e1c74c83fb08b61b223cbcc3b23ce3182343c68708f91d661ff828d052a0d221d1c3a3002a1d645f8479387b646d23c8cd9706ee36223c7c3dd1c151e266d08c1506ee363220dc41b0029094e76782528f0b3b34051478197ee343405c8c308efb040c77986de8ef30c2410889c90442044412f81530395044608986c51752117c184811084eb0b0412a426b82c209ac13a41c5838a05423b9c0f11aa61b6a331c6631aa51dae41780148ebb2ef4631837718d11d6e27e86988eb3349c1bb8d2a81170c1c8b8869901161a6a1d2c3a50029108e21180148eaf01247c2887b0eab037c34c4751839615043a3474f8532)) (q (ReplayFast.packedGroup 6 0x422c025805d06421fd4311862b01ea0d241ad8361184a07b4621435b81ea330c65d8cc519622f3c306825d06b50d861b08da31b4e3eec6764361a05e07b46754349987633046c3902f1b090c860468ba508be0caa02fc12d025205ec18b80df021e042c8ff810d06420b2416386c70326006c02e805f162a0d240e591b508a214443fa86250c3615a41d243498f02054c121824d035e144c24c8b190fea161440c86ab00f61324830432180120c840de912d162a0ab43c043218012023400d832b162a1e04156855c862f0044096417b825a00448ff842d1b060a1c18b817b1a0d0c5e09691ff085a04a4085801b04461442188c30102a10406046810106550c063fa818685ff07fc1d142eb893612541ae42e58846088a038c41b195100d6038803485bb0164216849f06d2133a153c36b002908fe15585d6842b31fc0f18c78839f073c3178092841b27240044205855e00220f2c36d00aa00520bdc2f3055e1a6c004414d80aa1af2081c5e10c62024a01dc23f00570b1c004400d8b1a024a004c00900da003401d807b054603c4340806f093e1acc7a5830b04c2480425a8ce0801300343bf8103001a0024049803b018601ea004c0090076040c03d802b040e1c9c583410382f600ac075c48d04020a5c6d98ecd0f561ecc1798e991df6040c1c286de80570ff4036814d07ce00ac004848d20aa00ec1f587b31df603aa0a6c14d02f700ac004414d89be12341fe806d001a05ec80490750f561ecc3d68f191df61f540a6897103ee161c1808093044607945f8414da0ea1ecc77d80a7100246bc04981f30299079630382050aea139c1b991c90c2905ee1fe803b07d600340bd88010642024a0bdc0a70e1614da09ac4af0d3100ee00681350efe00ea09ac00d026a1dfc00441359b661eac74c913107f900ae3bf800d801a04d414d802b03ca05ec4d4884109b20bfc35c8327012600241038db315061eac17987a31d32028c06789570c8e3d0c2dc82f10ae20c5c5e9417b801a04d401d808f02f6024a0f2c00d03ca0834047803a841b079409a800d053600ac10a800d03f6023c004802b001a04d414d84930e3e1ecc3b682a5133a1eac3d187a70f0e12fc420831f05e603842e88699076a12bc4d083491fd20394339846107f2267a070c095013e0264070865483cb04d4006829b092600ac049820d1082081c15380a900122a0c17982a5036626742e88fe503c90a9e006802b026a0a6c10ac0cf0e4a037c4d0420d812604d4006803b02f7081c14d80e3026202a404a80cf18de1ca474c87190ece02f48c9831e826b00ac00689a700760a3404780a90c5a024c0678a19090e2cea072c369083a3a72052c0b3184100ae01580e5042a135c13f830b018a002424686b3014e0a9406a81d30602033c0bd871f041a284c1b18423014a04d450c833d1d150836006827f06160314004848d0d66029c0728215005603540e98301054a033c0bd871f0f563a643d1829b12ae3fac801868f00f20a9a0bdc4d7091a00345118a15053605ec6d984630f4e0d8c3c3842322ca0fea015c27f0616031400480931b661eb43ea802a81cb09fc18580c50012003407280932316081c6d987ad0faa0dd2072c00d01ca09fc18580c505fe2834004848d0e3e1ecc77d86b3014e1b7c48540e581ca390413f830b018a0024006848d0d66029c82a87ad0faa00ac04987b31df61b7c3d587a30f4e1e1c25e80f10d1212d4106890d1c56439c1b0846108fa125c153c00d122e2454487864d2419083636186c1096e1acc053800d04fe0c2c0628009091a1a240cc820d08a20cec0fd8fb5012a172a106c5fd06221072015c02b00190396006827f06160314004848d20aa1eb43ea82ff012600ae8c5820706e900361bd80e5041a0b7426c86b90056035404f800d07ce0c9c359918b0e96002405385e905d6161a015c20d05ba1ae426c80e506f60c9c18586b32316085407886990012029c2f4896921de0f9c06782eb087a1c242c3833d0796101c178802a841b102c07282a70126023c0048ee9041a033c0858e05076a148a106c0e5041a0254172420d881603941538093011e002435980a7231a1ecc77d881b07f9039620583eb052a19dc24983c901260f5472580e505ba136435c820d0a46125c1e8420d852a19dc72580e505ba039c24983ed1b6e12ec6b087a70f521eac6e187830f4618ec6dc856f0ada191c32484450b8a39941f385b904190f561f5800908160a5433b8327015218b416e80cf1fee148a1e4c3c9011e00221e4c40b07920bfc16e829501ce12fc80743c985fe0b741e4800901cb3f5407284d30a450f2626683c881cb124c38f8fd50f56039429143c9884e1c72052c0d501490ed62698754873f125c48043778d121372153c68904b20a9c18580c50de20024246871f0f5a1f540ff837584b20a9c18580c500121acc84985e90c0e06cc30985b90446071a1a4c48d0e3e1eac74c87a305363fa43268efd08ca3cdc22e4321893e16341518f4086330c6438b87270dbd0c663d18e9915110c5e2f48178862b088c3a742b1812616341584305893e387210ac6b30d7219fc1528f6b2126093410a42ed86ee0e92173c1d30125053e17f8092807700ec0048053824e462201dc03b00a502961a5842307dd014e00480a50c0e039c146805302b2288a029c00908aa) (ReplayFast.packedGroup 6 0x20e059812b0192323c0918c5480f3008c5fd8079015a054a03cc55f03220b1c20082bd0011008e2dc8191012a07240418bfb004601e4004923701661d143878097077a054422484e30bce048c7c285a1047229d20a8c079246e1d0c3af82d70d9a35aa03ccbfb00f20f5c15786cd02a102b609184e280f316e40c880950392020c5fd80230b3e05dc03c85310b3614bc0b280ad012d05962dc8191012a071c3888703020a36fa0a9c0b3089101e61578bfb00f205466ad812b816631740918c9880f3020c157859f02ee16e40c8809503922fec297812b0b860ef403c8bfb1ab2325c09180b318b504ae157859f010605dc059812b18b635640918c968257020c01187cd0e1e025c1de85b90322025403c81c881931b3415982d71c0648da056c3bd00f33e1411c8a9e80c70f84004406180f2018c3a780c90652061c0318329019201e40c980630192071c2a2874f00c205042d385d10c86059419d406380f206fc1d181ff0c6e024a030c15302a206fc0818079033e42cc081812b00c601841d1814103fe024c056863d08f902b613d8277015904ae0a0813d044e376a03cc141009200042a5887b00f206fc06a81031f0a158c06f8a750cba16b419d40798a960124194815104c21d5c175815500f20e9c09541518192071c2a2832902a2012443d869901be0d74153896c82a30324194874f074605441a0816d0ba2061c0c9ce3102a20d0410181c5059608120c3c123015905b61018261048608e4056896d216210842b2827919c23f24166800905662da2056c2c7015a00220b2c563049a090c06f812b02621aac1d3412b820605447c281d30253208c04940c981920ca402b909d215206bc08140c984c210ac2728102802300ec095810f0056050c00880ef01e2032423a81651bce13f208fc03b007204362c1800881431e843118324807700ac00880ef032500e6015801101de064c155803b0056050c1ef8039039608e40504039802211d423c80ef003200ac0a183df055604ac0878039044503de0b682e88073050c01c84a9021a188c07b410d8946103207bcdcf065500e601c86bd083a1e8201dc011005616ac90c812b021e050c1ef803a81430d1409482ad02e100ee2d5921901e2032423d847908ea11bc7ae81a902ca0282015c019002203bc07683df077213f200cc0f70056006401d81c904be03b4110403b807604ac01580f7002211ec23c847508de04fc022832f096e3b4201dc02b002211ec08f86b10dd900661118018805703dc08583df028a00ea00cc01101de00ac08583df003204aa015c0f7038200443a7811f047200ac1a240f7802203bc2bc8143018a0f7c0258bd5002203bc07880c908f611e423a846f0256043c25c8165014203dc74381a5021a1884378410d88f211bc0c38dd90219061e18083a481ef050c21682871b0630f46a38c67055a02cc0048c110072065426740a182860d14254812902e200e4156817b099d012e00880ef01e2032423a804b028a028408f84fd066e059404d404b85d2004407680a1023e135c1ef804b013603dc0948171055a05ee0ca800882e339bc61d412998ae343405a8c3081ef0044237876f01da028408f84d707be04a4025809b08ea0cdc0ca81a9001203dc1628373071e05b63cb82ad18ae30c40598bf6809703b423a843b008e00e425482e902da00ae025802a82db0cac0d482c5059104a600880ed0142047c1ef80ef025213f426b80071f423cfc31484230d7a12a2094c01108de03b4050811f07be03bc23d847908ea011c0e984cf01ee0cdc04d84230b921af425481a50c5604363b9825081ef135c008847b08f211d423783ef0646011c19b82c9099e0cac09f81c881b3342c1568d22815b05440e28203055e0ab45f18cf280bf061c0a8404b821a2c72008c0db0021006e6818cb317ce33340b688668023004409681290216043c02f80d7015a0024076850b01ed00460de8171025a04a408580ed021e037c02f80ad001205ec046821d002202c400d804b00ba036421181d90d3a072c27886231a01076621183cd06ba054c2d9853d0c46368c5db8d87198e33b433c8f5b04ba352a06cc19701da0fbc1f883230cd6434406c82350436141429e82e10992358a0dec12d02f617a40ec4171825a04a4085810f00be02b4004848902e105ee02f812d0252042c08780ad019717e400440ad855602b42ae80cb02f606f2056c2ab015a08f467f82b302f6350a11ecb970197023419540ad855608f404680cb015a0caa065c08d019613b411a805d06a60caa11ec2ad055e33d40bdc239038207240e9822281db05140a185bf001206f4076810d855e0ab467a40ed828a050c2df8009163a06f2056cb6d055a2e5a02fc17b025a017c05680af0252043c085912d0eb604a408591ff028204fc08685bf039207cc11180090c52184411e862701d908f62df8009103a1b4c18782f71d9905ee09685cf00bd04066b38d650c1235a202fc0df0252043c08591ff025a05ec02f8235047a08e4140819302020174234847316fa0a1435684c8850307040e48139236a189c896831080bf037c0bd8129021647fc096805f062e0b1c00485a3058e00240de87f50c5604e41218f85049a44b435583210992238c14083a4864335741578cfa862f017c096812902f60c5c303810f021647fc0c9801b034a)))) (q (q (q (ReplayFast.packedGroup 6 0x8601283810716008421c834f120211541da8027046e00a436d826d01da02640794027804200941c5838f07020d3c1a583b51202197422a80df09a60d3421c86fb0132133c21d80830d121bec04c8e7b0992009c73c813d00ca02bc2ec4027865635a467281e319f50086013802b004a0e341c78001007a008428385250a8e00ec661860702961cd43af83e92266368460982d71bde0aac6d18623033900ee012803d00420d442a385250a0e1414303802700560e341c7838b0002012c03f81cb0272188c90c896d00760b0408f8257043e1a342bf87c10e62052c662828303ea032201dc60704aa00ec0918c75184232ac7dd8c7c80ff0004012838b071a009c01e80210a8e0d442868507083a108c04c83bb00fe04cc0ce83090132047c196825504ae087c0898f5b08e61aa203fc001004a0e2c1c7802b004e00f4010854706a2012c20e8095014e108c19e81f3017a1c5438c87830f5a06ec49c89310a6624ea025c50d0a0e012c04c816b02d2042c12a825700fe029609982c1033901fe133862307ee1b6a025c5050c0e072c31180870852012c0b1826b0ba9012e0258c25188607bc60e404b9f7640bc6764021804a10742118607004e00ac1c6838f000210bc70581cb000a001c0108623016202740438e190e721d84818804b0a5a15ec2a78da68097149c2bd877b0a9a058c676403d804a0e041c7838b007a10b41ee83d9079a0b54152804b024604840568dcc807b009c01283810002105403f9011085e382c01e8299000e002c052840701ef048c26840c9998633143d28cc6814b072420981d112c9021e6238bcf0166308a03fc093004e00941c6807f17662eb4307822316b101fe01283510a1a14241c78027071a0e041c5807f010e1acc2c180090142005c04c822f01ee1ba423e8121178e029462240a1899e1ba40b44087804a0e34013804680ff101c023c223039d009e02383db22520d7c0128027083a150c000869909b2088c3a3405b8b4a0eda023c025004e10741ed85430716134c21c8eed1c11009e1ed8025071e10b431480470f2610e4012838f07b610b431480470f26150c1c0838b0002009c02d85d70e9e048c08d405b804a0e2c1c783810a860f6c2168629008e1e4c01384d51ff6021c26980b124ba004c02e805b1c5e069c31f84510d161b6c2648ce519f6073468b40278952026482884a90216009c03f84cf0df6115436d826d01d901fe26a83790dca03b2023c005000e010c05884a8807b12bc808842f0d3100ae012838d071e000407a8001004a0e2c1c78381071a060c0148bad09962b2a014c18f1cf500960158001023201fc3fa8047007a134c01480a100860094286825f0a8e04cc06f8df704aa08ac23782c10a1604b2050c00103963a442a181de807b0004064835704be072a014c0470232000401480250a0e097c0ce4029808e01fc08c8001039604e42a184d5005200f490c84a8808f01fc08c8629023a028426980470a8e083c01286988143000406481030391011e08e81190056011c07686230c5201fc3fa80010872134c05081c902a200a4003832a82a3141c1aa92190649028608c802b008e03b403f87f50002010c06f825712ea0ea428580a0823b046431180471b8d046e269811f1d21011e08c862900fe000408d84d301920d641ab81c9000e011c283854704ea068a08dc07f0002046c06480250a8e115418d810b0246095c35986da82371a6402380df06b101fe08c800101aa0f6c1ec83cd05b213c4311811d01aa046c091900901aa00040e483bd015a0274161832b00fe01bc095cbbb179e30540cd8c16823b035408f8698823300ac000805904460b62056cae3159602cc57d402b8056150c01280e2813b30fc63480b3182500ae015820f0a8e0474012c043004900ae000907b0192072405684cd0056065c36285d306ba0d6428283cd013a105c302824080570724015810386b20d5c00390a08193010c06a8358815b000416c81cb008600a41ac854720f5008e20e80928003008c0be800080fb0c2400440498c320022000c0231f0a152c0248029092e240432e887b000204fc2ee83b5037e06d409e809901de0db4267807d0106073c31991b6810716b42b0833a80fb008c7c2854b009200a424b8001027e24042ee83b5027a0db404c84cf01de06d40df80df10f6046411d88c10bf6420c03e812d0dd2073a03ec1b5033e048c138807d04fa206400484c900f6196c04182fb19ed00ae04e8222804701242a5802302aa02b4004800105aa11541ae82a50486093401c81210cfa1abc1c1847c8047035405680090192040c0db81a50092152c43d86990a96012443d8001027e090c126823901be0d74095832319c60cdc08d83b30eb60db40158121024601942f1801508da191419d815d09922fec27785b109fe008c1598c2c8257152c02480df06ba0b92081c0d501921d3c152811f024612a2064d009071e012403a8001072601542a5813f10f603241f883b306f1032609f858f06f102b606480ad0d8a01242a5800101aa21ec16f860b21a212e41e681230651032636280c8815b1b1405680c9834a0b3411c82de815b40241c7804900ea00041c9839503ca1b1400082df21a20f4c3748102812f088c25440838322025a03cc3070011008e0c88bfb004601e40418097858e002415982af1a79) (ReplayFast.packedGroup 6 0x37c0224047804a1fd424b90e8808b013c02280b9019101160648047008a030c07589488193013c0238045011e278c0618aac809f011c027808f056e250a027c003091a08240938f1e808f011402782b7008e032404789408193014c0274047809e014c001804f056e14ac06480e5008d0326047881d0cfa07cc0aa814505a623b42618647093e1aa2027c045011e013c03d806d019205244f040c9809e01ec036829701aa19f4086814502aa0b4c1ce83d7201242ac24f8e7101910436100804101cb0b4c0aa40d580f6023c0758856809f035402280c3009e46243d9876d14ba0272027c08f12820a5c03690370ece3a6407d80cf033a0c2c17b81350a91011e0fd8040808b011c02281150d1a013c072821900f5039602380450d1a045402780e502b219dc14d808f1efa24ea072c045022a0a6c047817b13b10116001868d008e04540278045126d013e36d81ce808b06b40f2868d021a04bc02380eb008a013c01780e500460da409c818d096e32a409181790de6022c236801483cb000c24982091e3e1eac3d181150536079434287f2808b06b4001849304123c7c3d9876d022a011446189dc808b000c1d6849304123c7c3d9876d0f4e136c08a8435008a02e43a9829b01ce19dc17a91ad0eed013e001849304123c7c3d58e990f461ea42c087a709b6045454c89d7086a2a1c8268ae70daa013c21b41ad822a04340478045022201b44a141158006011c249808f022a06b44a18a8f00da1acc05386df0efa3044389871708c61e1c68a8e2b00462a720d6c9830089045608a91890f661db414d82490089045614d811502f70114186919e822b023c49d804700da0114169830b05ee1522086c17b019e124c047810d023e0bcc08a89e3035a250a08ac0030412370c05c410d819e0a6c3928493011e047c179804505a6045459489d8808f0a6c0478067021a033c07d80471d321d9c0f482030e4a27644e18044840707a4033829b021a033c07d8e990ece011c04781f59186278a0f4c10d02f70c2c08f410d821a011403385f50926023c09a81491276276417a81ac82931cb405c410d80ce04340228111026b40243598371225a04d40728dde82230a6c346808f13c6039c21b86771e7a0bd439186470ea6094a086c0030926082478f87ab00ce3a6421b87b31df602e403386b3014e466a05cc0eb00f5011e001820910610116065817b013a01f414d868d0222026c086802f0db63e94022400b804e002c063807901260522022cc35039e2fec03780b91ac6345c0128047008a00d468f8d651ace16446b441e580de3a643d883c323aa03ea0f0c7f5092d077e2388acb17420bb45d641d98132133c21f813c83a7127c00681478cfa1aa40a386570cca17440be8f888393000c26984390d120c2c28c86b31c5e047c2e8861f20761092081c003097e12f422940d585a60272058c2db05a6083203fc49f0561000e06a800303a60b9c03f80b103920a940818ce283a7000c08281ff1a61074669c80410d9a34d20e7c297039b01b45fd40938246047a001c0d5000501fe03f8092838f181c81041c58c0e0b7202cc60700b10136303804c837b181c21640e581ca024a045c58b0125002604580088377181c3a841b5855644d20ccc2ab033106ae2da80088223044400441a7894200220d2c6070e8d068e004877901250076303801c833b0a8400440c38186024a0cdc1d1001104960928008832f0aac0d541758c0e05d209dc13b012505260a48008819b0334004408f811e024a0cac2110011064e3038338832308a404941878aa200220c1c60704e506061558f5c82fb17dc0494177975200220b6c45f0011059635d800882c7181c890415d855648620aac85b0011054e155909282a3181c704414b8c0e49920a2c3f50125050e181809282833d9c004413f8bb2002209ccf61012504ae30391488253181c89b411da2ba002208dc60720fd0466303851681eb181c53740f38c0e3e52063c8e5001102b61c4809281430aac3dd409d9c86002204dcdc70011025e26a8092808f18ac04940458c52024a01ac623012500be2ff80928037097c04940138c4a024a005c2250011000e071860b005e108c005801b00260a94022811f0242048c04d809707320e1c1cd800308fa1a1c05086830922011a001cae315f6000c01a40978846025a009c01300370a9401784d7004a182c08f8121024602741e781a90035027606383090945006e2548399070e021c6e64013863a00bc172400b8026002c03a813f028605040a2802f004a0ef404e82e9003603d410880090c220acc4338d44813b00bc09f81430392050420a8423004a0ef4174801b042200240568141028a0acc66f81e31a95021e5718afb006b02d45ac402fa01200bc01a8314805f0a9408f812309ae009401a837307620fcc1de84a9036e06a4043806f17762f9c606802f030214e4834870c806b00941de860703a60a9430581190c4618ac804811f1a021e24091859d013a1d740f480f3034a021c01a812b01022eea08cc02503a60a9406381c70207128c184811e81e7340c0f08be681db1b64223844280ff074c03f40c985160f8a058c0010e7d02b62ac8f5080ff0fbc00081ca809708b4004403d92d60ba201dc585012500ae31a8128805338e434c4025804204c4012838b1cce0082013ce750011)) (q (ReplayFast.packedGroup 6 0x38c067811f012a0bcc40287670ed23a6438c90d7209e02f2014c02f0052000c0068a35037900be001800d040e00542798029061609fc08f802f151a028c54a402f80060034359830b2316081c14d8493063200bc54782fd013a054c4b5402f80060c2c08f827f014624c2014c003001a081c4e8884f1396273c14d8a8305e6006e08f80a2802b000c33489d124822a3c07589368027125c86e400d8006011404780150036004c323861d0da611540768443067e127c00686650cae051c33e817d0132027c263815f06d6133a00dc01b091a011400a814302063c7c3d58e99002644c4014802f0cce1482017c0030036123402280150286040c78f87ab1d3244c401485ed0026191c03687b31df6111c5ec833d00fe44442a940298186005600d80130c8e011400a8db70f561e8c74c814f0052006c00a8db70f561e8c74c814f0882032401980130c8e111c017834317b21ecc77d87a91cd60cc43e480d301a21e9c25d843509b6011401a86b70d9e0efc1e0879b02121acc053880d103601a407c84310dc61bd47f4845d0f7e19d42bd4035803600546db87ab0f463a640a7844101920274019c0130c8e011403d851506dd00be00d80151b6e1eac74c87a30006004c3238045005e17ba011c0cd0279005600d80130c8e011400a8db30f561e8c74c8023003601146d987b31df6004c1da80df0cde197433680950206027c0198035018207cc0018095008a006c081803509a610e46088659201201d424b805521ba020c822802a806b000c00d80451b661ea43c1806f00da125c30e8589078a4372019c003011e011a00ac003003612340098647008a00542f781170cda040c78f87ab0f463a64017c5150c39005600d80130c8e01146d887ab0f463a6400a83b50047147428a8442802b000c0098045005e019c037806d00460da409c8033214a113432e80150da600ea019c0450742125c221402f803602546d887b31df60304022802f03ee10c2017c01b1b621ecc77d80bb014e1eac74c87a30026191c79e85150d6601ea014c47f0a2a103a00dc01b005d008600191848037000c014801b002600cc33280211fb201fa019c667002500a6022808f0052008435a81d3005f01140478313005e3ba43598093026a006a017c01b00ce004c3238045011e00ba014c003011e011435a801b00520aa429480950bbe0eb4055845b0db100be79e82a88053089c01986b28043402400dc0030036011404786b50bbe004c22a86650cae147c0be80ad0db23e24263806d0962174c7058c0d067e0dac3b5401b808a023c00986470626124c00d82a91b721fb439586c90db1006e022808f0036147c1da809f0616000c022808f01e2006c28f86b5025a072424b806f18221fd4113850a80371104022808f0626004c0a782e300361c0436c86db0399006e022808f062603c418586b30db21a24009806d053a2fec11b81b080270114047814f00261304010851f0db201b400d868906161acc04e80c3023e0c4c09a864d180e14d4157819917c9006e01480e52012000c022808f0026008428f85df067e1b64036814f0982198400d8357181900a60098045011e1b64154806d0042147c0a784c11f9a0c4a010c029004201bc1cf40298006134c14480b68043037c00184d3008a023c00986b5153e095422c8df7067a125c2db86990052025402185070f621c5c05d80c1014e07cc04c80a502d1004e0a78045020600bc037801309a6008441887cb0461008600980210512037c12b40138042053c0178013008a12340818f1f0f5600d41448257019e013a01ac00300de011401a40218006053c017801300de01140818001103e008401ac4e10462039c01a85ec8043000c2468045029e040c78f87ab005e004c000881f009e033c010806f18223a6478c87a90b020a2426482910276022c27a8b050885022e0018045052201bc03d8521067e120c1bf818b17dd013e001806f1d3212340228f0301fa03ec0738291006b0cfc2904021a01200ba009c14f005e00d4037808f008a40246088021181a0cfc40f804f091e004c330404f80de40246098c19029e011440f81db0dd615dc28e403580060114017814f020606442f78f210c3900be06a8045006a029c35980ab0aa600bc0274035829e011408180351dd20274344827f06161acc720918b0126066436185d1017203843dc81d4806b011406a864b012e066c0bb81a3003600d40454097808a03540a7867b020e32a41098c67012e048c05c41078006053c02280d50cf603941b786b7091a040c78f87a91cd617b4338864f0b021e9c3c384db011e008c0108553103e0eb480f8e2b0a421a542f985f108c20d943268a871c0a143c0838109056a0d9c2f240d581aa039633e849f001a1aa206ac48d008a053c0818f1f0f563a6489880d5019e370c21840d58006053c06a8a9f0191035612c86db04ad0326246804502063c7c3d58e9922621e8c20784310fee110a05cc28702ba25aa045c1f3091a01140a781031e3e1ecc77d8213017e01b4207403b811600ec19d404f80460632022c14f00060354036804508aa02e4027808f076a0324169809f01ca23645568111044e1acc09a81c91822142c0f040e581d6035602284550172023c06482d31286260c4a440c9832a06aa05cc04f008a115412d827f039204d43498496809f) (ReplayFast.packedGroup 6 0x540228327002a019c6d987ad0faa0054009804500aa00cc0394015802a004e0188021002600dc0168068806f004c01880eb00f6014c009403180620272010c131004100c60e18012805b0adc02140218162004e00980210efe020c054862d2482033c045901900fd0086009877f01060a74056401380ce12fc05680131f6601fa009c0670e4e051a006c01300421b2c00683d705a6326c05d8d67006a345c0db80ed00960bbc087812e801b00b4010800d051a27840e1809c805b0a6c010c00d0626004c018802d004100c605d8d67005b0a7436c40218d96358c012802106261b2c28f80f30c9a35aa010c4d3005a00c2006c00d006602ec6d887ad0faa013c2f48021025605da010c0bb1b621eb43ea804f0bd21eac74c918b06de44c4218400d8176131482d87ad0faa0084009803301a2051408685e902ee15ac262905b0f5239ac05d86b70d9e191c3268691001a03946b181b7004a197c89e8d5e804300ec060802e80271b2c00986cb0066041402040138066008405d8013098a0a240288057009236bc3d987ad0eda1f5418f8037009d012602f864d013a01240a0805d13b1017e04e80490282278402ec2170ce6159a02bc02100ad014601980210176004c02883130a3e193402bcda91a7204240654051806602ec6d887ad0faa013c2f481768083053c01080bb0026131402081d11a620b4c012805902da0da402b824301ae036c11a8cb90a16092c629805b036a046457b80511a65015e421851f0a3a0524221401381be004c07a8d9a806f0bcc2f4809a80633b746c98059092d004e02c8025002500b62a080f30872049a010c021048e02a2010c24500421b6c1d48105005a00cc646402d820a053c0ac8113006604f46988b5902da016405783691bae031c016820a8043199c12286a3048e0084082815901f602a402b402180421a7c3528245006204140ac4031806e16ea010c667048a0a8c35182470d4a1a345958bad161e00c402e80211742017c77886bf0e723f6c3b08b4320120afa02fcbad165605bc8558b4280bb077c07d86be80af017c01cc059007100b62a080b68057078c027400b835215ac01580251a5206bc65c852d1a6e153c7fd8c2b005a01045ac800b00ba33740b782330e6a1cdc39c875f0eea1d840f78c53027e068403181591a720b5c02b80e300b1015e1a3864d0af9002e0d48041035e32e42b5802b16b23fec0058007011a024462992350952015c209846b08ee05341b4400b835215ac01581b5001604fc063400b835234dc0da800b19ba07b403c8d24801706a47fd81b516b2018c083800b215a12a2005cffb0342002a02ec56b035200ac5ac806b027e01740d0816700c6041a02bc04d00ae05b2035c1a91ff642ac254405780a206a402b8cdd03de34da02bc4eb09d2029c0128ffb035e06a42b58087095230ac1c3802d0102056436b86cb1bce01ac02b8d1680d714b40c2806b0e6636aa02bc057031e40fc33186da810334a42968d390a021cdc3ba8347010a210a028c08f012601440d4826919b90146040802d0bd2029c012852d026e3fec0d485b90aaa05bc0288dab0e5e1cdc39c81eb01561cec3b0815b246a021c6948b5b16ae013c0b883310faa1bf4074809709d201642be8333227a19dc2428466812f1b9c0bf8de7022d024e0478ffb035230aa047cffb016a075c1348c2480d706d416b403982da00941b4876a8023004417a815f002a00d435c806b007101ce26c829f072216e42f4804e80d70a3c06e86770ece1e8c06687630ea603fc74c87650b021e0c26c80e7092631bc167863b1b72098c632806b0186032431c8653066a0eba008c15f002200e619382b71281004617c828f00e61d8c3b387530f4619dc02480cb00fa085c0088263023a1a147fd864702c900a601c80e10d310056014815f002900a60148015011e024c33480a2812704d402140298efe005419380a9034e025c067817301b9009e35c84d901e2462c359830b0272054c00187488047031c0138093015e008c08e4015802a00a2006c1010019000e00181c7001905d60068003038901660018059001901360068003009905b600680030379058e353800c82bf0774006415d85fe00320acc00d000606ea0a8c00d0006069200ec003003a00320a7c00d000605d20a5c00d0006064a06ec0dd0019052645a800c828f2004006414585a200320a1c557001904fe00183e48277060c0064105820a003209cc00312d104d68a0800c825f000c0b6412b8b9a0032094c00d0006058a093c00d0006054208dc37d00190466001814b0019045e00183aa822b000c09f411185260032086d1b90019042600680030255041e00680030251040e3c5800c81fb0034001811a81f7000c85240f98006046400640f5800616da079c00301ea0032076c00301e60032072cfc10019035687d800c81a7443400640d19c9a0032066ceb9001903262b7800c818715b400640c18ae6003205dc5bd001902de0018e17001902b6001861c8147000c546409780062a52047c003151d022e00181168107000c2f7407f800617b2034c0031395019e00185de80ab000c2e0404f8c260032023c5750019011600184528087000c498403b83f2003201ac1fd001900ce0ff800c805f185c0064029800600a44e780031e6a2a52014c00d053600a410381310152))) (q (q (ReplayFast.packedGroup 5 0x426086d90176131435b806d017e1c5477d8e6b0fb61b3c01786470ad6011c18240018026001c078812d014e053c0628033023e006c3408029243a025411f86bf000200c402b8020800f00a400d802b006e1dfc33e803b129a011402580f9025214ec2a1883b00a601240e08197001e001c00b8fff023e00cc03a869700720362024c01b006e1dfc37b803b129a053c01981b2808b072c0998089032d00ee01b801b0efe19f40158033008a053c028803b039604cc6968b530112027c0ba403b8052006c3bf802b007607040a881b50a76150c007800700ea00e40ae403b829e00cc01b801b0efe1bdc04a8099013e00ec0b580a7160500ee0098ffb0b7200dc00d877f0dee36c43d687d500a900de0198cdd005600a400d80a1216605840998f8b020d00ae00980290036012401b802b129a01740a580bb0076103a02ec049006e006c33e802b129a015c0198cda80af151407e402b8036012401b867d0efe00ac3a781210066335c5968030809719f402b403780561d3c025801b00a61dfc33e86f71b6e1eb43ea80370b7206bc2a2805500af253407e4055824600cc02781e303de312201bc0130056000401986ee8057006c0df8037053e1dfc02880370dee012c0298db70f5a1f5401981bf033e00ac67740538886055c2904051802602ec0a58157081d012e22a801a806f00cc0df819f0092000400d829f0efe1154009802919aa332c66d8b2f0a360aec15c80bb077e123c01b84c0807700ec17d8cd28093006c86390ab00c21dfc01c40458cd2006a014c155003500860098d3f1a59006e014801b00420c4c36880331b661eb401ec7d500e5006e0148013001a00f4260848b097a416c3d587a30036010c33d8111081d010e04e918b06161acc3008407017100f601e801a8047009c011403d80261ae426c812f053e384c7208647007a1ad4897864a807b15c417886b91c260e4430184f904ca12e40c084030b4500a600d80a901c60c9c0989241019e025403880df002600a423f851d01760f1a014c01300de035429082950cee050a00dc01b0ede04c424d804d1c79006e009801b001a130429481030b720a7a00dc013003636c43d3878702c5006e009800d0a0600f42a985af00360bcc25e905b0f561e8c3d387530cee039c14a8db904c606e4478401b8026006c25e84d90dba00cc014401b8dba01f400d403d8026003401e85030dba14a4185801b8066006a01ec013001a00f42608027033900f600983ad1b621e9c3c3830b0d66462c0c3816d02a600f2020c027013900de73480128063016439e816c805b04140198d308043004c006847e802b016465440138026) (ReplayFast.packedGroup 4 0x7c200dc41f0001005e76280008027034c009400f867e004a005c29b0001001617b800080070004009802d004a001401a81050dde16e40018d33029e0da46468017003a003c00540178a0e169407b805a801f004c0038001005a106c01a85e9080e013c35987d90fb639cc3b68db103e9001608280050086000401a86db0992345a002c099020a053c04f843b0002127c01a836916b241ba001c1050002000c01a8c2b0132053c016839b06d2005c00280ef015e05a4032801b21860084007801e80430da4016839b015e03bc032814f0a7e04ec21e84b30e99007e0a78169026612941274017813e053c016836908360e5c0018017014e006c00f843b02d207640b5843f1bc6156c0898dd70c82046403b80a4803700fc085816a802f00040098007006a02f490e87190ed2201c4f1809f06ed000e016838d0836025408280170006006c0008013006a1bba00dc001012a00d408c853b0b5605445ac8d370276085409181e6802f00040098105002e00b41c6803506d231341e0800f18a1005e0098095005a0e341cd8369014e02cc37f800f80b60462006c0070002046c55340078026000405d8035000e133409881891955001e00081c3002605540064001820a000418580068003006c4a68013029e001c014801b01e20314019812d014e)) (q (ReplayFast.packedGroup 3 0x13640198857023e1a6404a809f013205a405380bd0e261c643c387690026005c4e98005005a101c20281248013000c0008007129a27840018007129a235426c8033004e008c08a8019001205b45a840078616000c00080070cd22782003c00305e6000442b80330016005c01e87688003000c00086690007003409880070005003618d800f00060044654804d0152047c17980e3007e033c019800d00de006c144801d01ae1a04137400f8006004405480e3012a033c019800f0d41004600a8002800f016401640038006126c3b74003820a000c019816d1a6100060038011000100860758000803f057c000401d800e) (ReplayFast.packedGroup 1 0x1064e000a000c00300820004010801f00f500060018041000600240058001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27671 : (runProg 6 (evenMask 217) (s27671,get4 s27671 0) p27671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6355 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  intro h8 h12 h16 h22 h23 h40 h64 h76 h78 h79 h84 h87 h90 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s27671 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u8 Z1218 8),Z5720,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2023,Z6854,Z2023,Z2023⟩,(R u127 Z2827 127)⟩,⟨⟨(R u1 Z195 1),Z4555,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,Z5817,Z1409,Z1409⟩,⟨(R u43 Z2243 43),(R Z7321 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u12 Z589 12),(R Z5359 u84 84),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u79 Z1604 79),Z6186,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2502 49),(R Z7612 u40 40),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3327⟩,⟨⟨Z1002,(R Z5485 u22 22),Z1002,Z1002⟩,⟨Z1864,Z6574,Z1864,Z1864⟩,⟨Z2654,(R Z7803 u40 40),Z2654,Z2654⟩,Z3656⟩⟩,⟨⟨⟨Z35,(R Z4300 u84 84),Z35,Z35⟩,⟨(R Z1278 u26 26),Z5745,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2086,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2086,Z2086⟩,Z2873⟩,⟨⟨(R u78 Z291 78),Z4592,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1440 90),Z5854,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R Z2294 u76 76),(R (R Z7371 u16 16) u40 40),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3087⟩,⟨⟨(R u79 Z756 79),(R Z5377 u84 84),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6322,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z7659 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3418⟩,⟨⟨Z1093,Z5657,Z1093,Z1093⟩,⟨Z1885,(R (R Z6650 u64 64) u128 128),Z1885,Z1885⟩,⟨(R u49 Z2699 49),(R (R Z7845 u64 64) u128 128),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4470,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1346 90),Z5769,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2155,(R (R Z7033 u64 64) u128 128),Z2155,Z2155⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4652,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1503,Z5994,Z1503,Z1503⟩,⟨(R u45 Z2334 45),(R (R Z7467 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5409 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1746,Z6394,Z1746,Z1746⟩,⟨(R u113 Z2553 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3521⟩,⟨⟨Z1142,Z5675,Z1142,Z1142⟩,⟨Z1962,(R Z6770 u16 16),Z1962,Z1962⟩,(R Z2757 u22 22),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4508,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,Z5794,Z1382,Z1382⟩,⟨(R u43 Z2222 43),(R (R Z7151 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2984⟩,⟨⟨Z512,Z4724,Z512,Z512⟩,⟨(R u78 Z1555 78),Z6094,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7522,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3209⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5459 u22 22),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1784,Z6506,Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z7754 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩,⟨⟨(R u23 Z1160 23),Z5699,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1984,Z6810,Z1984,Z1984⟩,Z2782,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4266 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1242,Z5726,Z1242,Z1242⟩,⟨Z2038,(R (R Z6862 u64 64) u128 128),Z2038,Z2038⟩,Z2841⟩,⟨⟨(R u65 Z226 65),Z4562,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,Z5826,Z1413,Z1413⟩,⟨(R u43 Z2247 43),(R Z7330 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u45 Z638 45),(R Z5364 u84 84),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u127 (R u79 Z1614 79) 127),Z6218,(R u127 (R u79 Z1614 79) 127),(R u127 (R u79 Z1614 79) 127)⟩,⟨(R u113 Z2508 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3339⟩,⟨⟨Z1006,(R Z5495 u22 22),Z1006,Z1006⟩,⟨Z1873,Z6590,Z1873,Z1873⟩,⟨Z2665,(R (R (R Z7822 u40 40) u64 64) u128 128),Z2665,Z2665⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4308 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1284 90),Z5755,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2097 u72 72),(R Z6976 u40 40),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2882⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z4602,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5863,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2309 45),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),(R Z5383 u84 84),(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨(R Z1674 u128 128),Z6342,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2524 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3436⟩,⟨⟨Z1125,Z5661,Z1125,Z1125⟩,⟨Z1889,Z6678,Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4475,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1350 90),Z5774,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2177,Z7095,Z2177,Z2177⟩,Z2949⟩,⟨⟨(R u65 Z434 65),Z4676,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1515 u77 77),Z6022,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u109 Z2357 109),(R (R Z7488 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5415 u84 84),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1756,Z6450,Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3553⟩,⟨⟨Z1146,Z5681,Z1146,Z1146⟩,⟨(R Z1967 u40 40),Z6779,(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2769,Z3811⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4518,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1388,Z5799,Z1388,Z1388⟩,⟨(R u107 Z2226 107),(R (R Z7166 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2989⟩,⟨⟨(R u43 Z528 43),(R (R Z5318 u22 22) u84 84),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u78 Z1561 78),Z6122,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2476,(R (R Z7545 u64 64) u128 128),Z2476,Z2476⟩,(R u127 Z3255 127)⟩,⟨⟨Z990,(R Z5466 u22 22),Z990,Z990⟩,⟨(R u107 Z1815 107),Z6522,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R (R Z7767 u64 64) u128 128),Z2626,Z2626⟩,Z3617⟩,⟨⟨(R u23 Z1164 23),Z5705,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1989,Z6819,Z1989,Z1989⟩,Z2787,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4274 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5734,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2047 u111 111),(R (R (R Z6873 u40 40) u64 64) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u65 Z239 65),Z4572,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u12 Z1421 12),Z5832,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7344 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3067⟩,⟨⟨(R u78 Z711 78),(R Z5368 u84 84),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1627,(R Z6254 u16 16),Z1627,Z1627⟩,⟨(R u113 Z2512 113),Z7644,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3380⟩,⟨⟨Z1042,(R Z5500 u22 22),Z1042,Z1042⟩,⟨Z1877,(R (R Z6599 u64 64) u128 128),Z1877,Z1877⟩,⟨(R Z2676 u84 84),(R (R Z7832 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4330 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1334 90),Z5759,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2101 u72 72),(R (R Z6991 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2889⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4614,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1469,Z5954,Z1469,Z1469⟩,⟨(R u109 Z2316 109),(R (R Z7410 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u79 (R u78 Z807 78) 79),(R Z5392 u84 84),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6358,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R (R (R Z7677 u40 40) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩,⟨⟨Z1130,Z5666,Z1130,Z1130⟩,⟨(R u109 Z1918 109),Z6694,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2720 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4484,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1355 90),Z5779,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2202,Z7114,Z2202,Z2202⟩,(R Z2968 u26 26)⟩,⟨⟨(R u12 Z463 12),Z4694,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1519,Z6054,Z1519,Z1519⟩,⟨(R u109 Z2361 109),Z7503,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u90 Z926 90),(R Z5446 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1773,(R Z6470 u40 40),Z1773,Z1773⟩,⟨(R u49 Z2577 49),(R Z7735 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3561⟩,⟨⟨(R u23 Z1151 23),Z5685,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1973,Z6793,Z1973,Z1973⟩,Z2773,Z3818⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4532,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1394,Z5804,Z1394,Z1394⟩,⟨(R u107 Z2232 107),(R (R Z7264 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2993⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z5324 u22 22) u84 84),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u78 Z1565 78),Z6142,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R Z7577 u64 64) u128 128),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z994,(R Z5470 u22 22),Z994,Z994⟩,⟨(R u107 Z1828 107),Z6542,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R (R Z7781 u64 64) u128 128),Z2645,Z2645⟩,Z3632⟩,⟨⟨(R u23 Z1170 23),Z5711,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1993,(R Z6823 u40 40),Z1993,Z1993⟩,(R u23 Z2803 23),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4288 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1266,Z5740,Z1266,Z1266⟩,⟨Z2078,(R (R Z6883 u64 64) u128 128),Z2078,Z2078⟩,Z2867⟩,⟨⟨(R u78 Z281 78),Z4576,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1431,Z5841,Z1431,Z1431⟩,⟨(R u107 Z2271 107),(R Z7360 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3076⟩,⟨⟨(R u78 (R Z720 u77 77) 78),(R Z5373 u84 84),(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨(R Z1647 u64 64),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2516 113),Z7652,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3395⟩,⟨⟨Z1078,Z5653,Z1078,Z1078⟩,⟨Z1881,(R Z6630 u40 40),Z1881,Z1881⟩,⟨(R Z2680 u84 84),(R Z7837 u40 40),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4352 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1341 90),Z5764,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7014,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u8 Z365 8),Z4632,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1474,Z5974,Z1474,Z1474⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z7433 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5398 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6378 u40 40),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7687 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩,⟨⟨Z1137,Z5670,Z1137,Z1137⟩,⟨(R u109 Z1931 109),(R (R Z6710 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4496,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,Z5784,Z1360,Z1360⟩,⟨Z2206,Z7128,Z2206,Z2206⟩,Z2978⟩,⟨⟨(R u78 Z492 78),Z4702,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u78 Z1548 78),Z6074,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7507,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u23 Z954 23),(R Z5451 u22 22),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1779,(R (R Z6490 u64 64) u128 128),Z1779,Z1779⟩,⟨(R u113 Z2602 113),Z7741,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3581⟩,⟨⟨(R u23 Z1155 23),Z5693,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1980,Z6801,Z1980,Z1980⟩,Z2778,Z3831⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4544,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1403,Z5809,Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R Z7308 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u12 Z579 12),(R Z5354 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u23 Z1577 23),Z6162,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2492 49),Z7593,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3322⟩,⟨⟨Z998,(R Z5477 u22 22),Z998,Z998⟩,⟨(R Z1858 u40 40),Z6558,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2650,(R (R Z7793 u64 64) u128 128),Z2650,Z2650⟩,Z3642⟩,⟨⟨(R u23 Z1208 23),Z5715,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R Z2017 u40 40),Z6843,(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2816,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3934,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1219,Z5721,Z1219,Z1219⟩,⟨Z2025,(R (R Z6855 u64 64) u128 128),Z2025,Z2025⟩,(R u127 Z2830 127)⟩,⟨⟨(R u1 Z200 1),Z4556,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1410,Z5823,Z1410,Z1410⟩,⟨(R u43 Z2244 43),(R Z7323 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5360 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u127 (R u79 Z1608 79) 127),Z6194,(R u127 (R u79 Z1608 79) 127),(R u127 (R u79 Z1608 79) 127)⟩,⟨(R u49 Z2505 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3328⟩,⟨⟨Z1003,(R Z5486 u22 22),Z1003,Z1003⟩,⟨Z1866,(R Z6578 u40 40),Z1866,Z1866⟩,⟨Z2659,(R (R (R Z7807 u40 40) u64 64) u128 128),Z2659,Z2659⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4302 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1279 u26 26),Z5750,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2087,(R (R Z6945 u64 64) u128 128),Z2087,Z2087⟩,Z2876⟩,⟨⟨(R u78 Z293 78),Z4594,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1443 90),Z5855,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2299 45),(R Z7375 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3093⟩,⟨⟨(R u79 Z758 79),(R Z5378 u84 84),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1654,Z6330,Z1654,Z1654⟩,⟨(R u113 Z2521 113),(R Z7661 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3432⟩,⟨⟨(R Z1094 u87 87),Z5658,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1886,(R Z6658 u40 40),Z1886,Z1886⟩,⟨(R u49 Z2700 49),(R (R Z7847 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4472,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1347 90),Z5770,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2172,(R (R Z7035 u64 64) u128 128),Z2172,Z2172⟩,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z414 1),Z4656,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1507,Z6002,Z1507,Z1507⟩,⟨(R u45 Z2335 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5410 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1748,(R (R Z6398 u64 64) u128 128),Z1748,Z1748⟩,⟨(R u113 Z2554 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3522⟩,⟨⟨Z1143,Z5676,Z1143,Z1143⟩,⟨(R Z1964 u40 40),(R Z6771 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R Z2759 u22 22),Z3795⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4513,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1383,Z5796,Z1383,Z1383⟩,⟨(R u43 Z2223 43),(R (R Z7157 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R Z5315 u22 22) u84 84),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u90 Z1556 90),(R (R Z6098 u64 64) u128 128),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R (R Z2457 u16 16) u40 40),Z7526,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5462 u22 22),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u43 Z1789 43),(R Z6510 u40 40),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R (R (R Z7758 u40 40) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3614⟩,⟨⟨(R u23 Z1161 23),Z5700,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1985,(R Z6812 u40 40),Z1985,Z1985⟩,Z2783,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4268 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),Z5728,(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨(R Z2043 u111 111),(R Z6863 u40 40),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2844⟩,⟨⟨(R u65 Z227 65),Z4564,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1418,Z5828,Z1418,Z1418⟩,⟨(R u43 Z2248 43),(R Z7335 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 Z708 78),(R Z5365 u84 84),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u127 (R u79 Z1617 79) 127),Z6222,(R u127 (R u79 Z1617 79) 127),(R u127 (R u79 Z1617 79) 127)⟩,⟨(R u113 Z2509 113),(R Z7637 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3372⟩,⟨⟨Z1007,(R Z5496 u22 22),Z1007,Z1007⟩,⟨Z1874,Z6594,Z1874,Z1874⟩,⟨Z2666,(R (R Z7826 u64 64) u128 128),Z2666,Z2666⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4322 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1286 90),Z5756,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2098 u72 72),(R (R Z6981 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2885⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4604,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1466,Z5864,Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),(R Z5384 u84 84),(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨(R Z1675 u128 128),(R (R Z6346 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2525 49),(R Z7673 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3437⟩,⟨⟨Z1126,Z5663,Z1126,Z1126⟩,⟨Z1890,Z6682,Z1890,Z1890⟩,(R u113 Z2714 113),Z3760⟩⟩,⟨⟨⟨Z88,Z4478,Z88,Z88⟩,⟨(R u90 Z1351 90),Z5775,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2178,(R Z7101 u40 40),Z2178,Z2178⟩,Z2952⟩,⟨⟨(R u65 Z440 65),Z4680,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1516 u77 77),(R (R Z6026 u64 64) u128 128),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u109 Z2358 109),Z7489,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3158⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z5443 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1768,Z6454,Z1768,Z1768⟩,⟨(R u113 Z2558 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3557⟩,⟨⟨Z1147,Z5682,Z1147,Z1147⟩,⟨(R Z1969 u40 40),Z6781,(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2770,Z3813⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4520,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1391,Z5800,Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R (R Z7169 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R Z5321 u22 22) u84 84),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z6126,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨Z2479,(R (R Z7560 u64 64) u128 128),Z2479,Z2479⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨Z991,(R Z5467 u22 22),Z991,Z991⟩,⟨(R u107 Z1818 107),Z6526,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R (R Z7768 u64 64) u128 128),Z2628,Z2628⟩,Z3618⟩,⟨⟨(R u23 Z1165 23),Z5708,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1990,Z6820,Z1990,Z1990⟩,(R u23 Z2791 23),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4276 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z5735,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨(R Z2048 u111 111),(R (R Z6877 u64 64) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R Z244 u77 77),Z4573,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1422,Z5833,Z1422,Z1422⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7345 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z712 78),(R Z5369 u84 84),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1630,(R Z6258 u16 16),Z1630,Z1630⟩,⟨(R u113 Z2513 113),(R Z7646 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3392⟩,⟨⟨(R Z1067 u22 22),(R Z5501 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1878,(R Z6606 u40 40),Z1878,Z1878⟩,⟨(R Z2677 u84 84),(R Z7833 u40 40),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4332 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1335 90),Z5761,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2102,Z6992,Z2102,Z2102⟩,(R Z2890 u128 128)⟩,⟨⟨(R u8 Z354 8),Z4616,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1471,Z5958,Z1471,Z1471⟩,⟨(R u109 Z2322 109),(R (R Z7422 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u79 Z813 79),(R Z5393 u84 84),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6362,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7681 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩,⟨⟨Z1131,Z5667,Z1131,Z1131⟩,⟨(R u109 Z1924 109),(R (R Z6698 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2725 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1356 90),Z5780,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2203,(R (R Z7117 u64 64) u128 128),Z2203,Z2203⟩,(R Z2971 u26 26)⟩,⟨⟨(R u12 Z474 12),Z4696,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1523,Z6058,Z1523,Z1523⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7504,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u90 Z927 90),(R Z5448 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1774,Z6478,Z1774,Z1774⟩,⟨(R u49 Z2578 49),Z7737,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3572⟩,⟨⟨(R u23 Z1152 23),Z5688,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1975,Z6794,Z1975,Z1975⟩,Z2774,Z3823⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4534,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1395,Z5805,Z1395,Z1395⟩,⟨(R u107 Z2233 107),(R (R Z7286 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2999⟩,⟨⟨(R u107 Z558 107),(R (R Z5325 u22 22) u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1572,Z6150,Z1572,Z1572⟩,⟨(R (R Z2485 u111 111) u128 128),Z7583,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z995,(R Z5471 u22 22),Z995,Z995⟩,⟨Z1837,(R Z6546 u40 40),Z1837,Z1837⟩,⟨Z2646,(R Z7782 u40 40),Z2646,Z2646⟩,Z3635⟩,⟨⟨Z1201,Z5712,Z1201,Z1201⟩,⟨Z1994,Z6824,Z1994,Z1994⟩,(R u23 Z2806 23),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4292 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1267,Z5741,Z1267,Z1267⟩,⟨Z2080,(R Z6895 u40 40),Z2080,Z2080⟩,Z2869⟩,⟨⟨(R u78 Z282 78),Z4578,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u12 Z1432 12),Z5843,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2273 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 (R Z721 u77 77) 78),(R Z5374 u84 84),(R u78 (R Z721 u77 77) 78),(R u78 (R Z721 u77 77) 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z6291 u16 16) u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z7653,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3397⟩,⟨⟨(R Z1089 u87 87),Z5654,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1882,Z6634,Z1882,Z1882⟩,⟨Z2681,(R (R (R Z7839 u40 40) u64 64) u128 128),Z2681,Z2681⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4356 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1342 90),Z5765,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2916⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4636,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1475,Z5982,Z1475,Z1475⟩,⟨(R u45 Z2330 45),(R (R Z7443 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5403 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6382,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),Z7688,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩,⟨⟨Z1138,Z5672,Z1138,Z1138⟩,⟨Z1939,(R (R Z6730 u64 64) u128 128),Z1939,Z1939⟩,Z2742,Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4498,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1362,Z5786,Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z7130,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4704,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z6078 u40 40),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7508,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z960,(R Z5452 u22 22),Z960,Z960⟩,⟨Z1780,(R (R Z6491 u64 64) u128 128),Z1780,Z1780⟩,⟨(R u113 Z2603 113),Z7746,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3598⟩,⟨⟨(R u23 Z1157 23),Z5694,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1981,Z6804,Z1981,Z1981⟩,Z2779,Z3832⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4548,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1404,Z5811,Z1404,Z1404⟩,⟨(R u107 Z2240 107),(R Z7317 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5355 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u23 Z1583 23),(R (R Z6166 u64 64) u128 128),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2495 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3324⟩,⟨⟨Z999,(R Z5478 u22 22),Z999,Z999⟩,⟨(R Z1859 u40 40),Z6562,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2651,(R (R Z7795 u64 64) u128 128),Z2651,Z2651⟩,Z3649⟩,⟨⟨(R u23 (R u8 Z1209 8) 23),Z5717,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R Z2018 u40 40),(R (R Z6847 u64 64) u128 128),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u127 Z2818 127),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4254 u22 22) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1220 8),Z5722,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2026,(R Z6857 u40 40),Z2026,Z2026⟩,(R Z2836 u87 87)⟩,⟨⟨(R u1 Z206 1),Z4558,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1411,Z5824,Z1411,Z1411⟩,⟨(R u43 Z2245 43),(R Z7324 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5361 u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u79 Z1610 79),Z6198,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u113 Z2506 113),(R Z7618 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3335⟩,⟨⟨Z1004,(R Z5492 u22 22),Z1004,Z1004⟩,⟨Z1869,Z6582,Z1869,Z1869⟩,⟨Z2660,(R (R Z7811 u64 64) u128 128),Z2660,Z2660⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4304 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1281 90),Z5753,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2089,(R (R Z6958 u64 64) u128 128),Z2089,Z2089⟩,Z2878⟩,⟨⟨(R Z296 u72 72),Z4598,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1446,Z5857,Z1446,Z1446⟩,⟨(R u45 Z2303 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3094⟩,⟨⟨(R u79 Z767 79),(R Z5379 u84 84),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1656,Z6334,Z1656,Z1656⟩,⟨Z2522,(R (R Z7666 u64 64) u128 128),Z2522,Z2522⟩,Z3433⟩,⟨⟨Z1122,Z5659,Z1122,Z1122⟩,⟨Z1887,(R (R (R Z6670 u40 40) u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4473,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1348 90),Z5771,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2175,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2175,Z2175⟩,Z2942⟩,⟨⟨(R u1 Z420 1),Z4664,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1510,Z6010,Z1510,Z1510⟩,⟨(R u45 Z2337 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5412 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R Z6426 u40 40),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3524⟩,⟨⟨Z1144,Z5677,Z1144,Z1144⟩,⟨(R Z1965 u40 40),(R (R Z6773 u16 16) u40 40),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2762,Z3799⟩⟩,⟨⟨⟨Z139,Z4514,Z139,Z139⟩,⟨Z1385,Z5797,Z1385,Z1385⟩,⟨(R u43 Z2224 43),(R Z7160 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z5316 u22 22) u84 84),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z6102,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7530 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z986 u84 84),(R Z5464 u22 22),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u43 Z1802 43),Z6514,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2616 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3615⟩,⟨⟨(R u23 Z1162 23),Z5702,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1986,Z6816,Z1986,Z1986⟩,Z2784,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4272 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1249 u84 84) u87 87),Z5730,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R Z2044 u111 111),(R (R Z6868 u64 64) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2847⟩,⟨⟨(R u65 Z232 65),Z4568,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u12 Z1419 12),Z5829,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3052⟩,⟨⟨(R u78 Z709 78),(R Z5366 u84 84),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1625,Z6226,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3375⟩,⟨⟨Z1008,(R Z5497 u22 22),Z1008,Z1008⟩,⟨Z1875,(R (R Z6597 u64 64) u128 128),Z1875,Z1875⟩,⟨Z2671,(R (R Z7829 u64 64) u128 128),Z2671,Z2671⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4324 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1292,Z5757,Z1292,Z1292⟩,⟨(R Z2099 u72 72),Z6982,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u79 Z341 79),Z4608,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1467,Z5866,Z1467,Z1467⟩,⟨(R u109 Z2314 109),Z7399,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z5385 u84 84),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R Z1677 u128 128),Z6354,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2526 49),(R Z7674 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3439⟩,⟨⟨Z1127,Z5664,Z1127,Z1127⟩,⟨(R u45 Z1892 45),(R (R Z6686 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2718 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4480,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1353 90),Z5776,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2195,Z7111,Z2195,Z2195⟩,Z2958⟩,⟨⟨(R Z455 u77 77),Z4684,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1517 u77 77),Z6034,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7500 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3176⟩,⟨⟨(R Z906 u22 22),(R Z5444 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1771,Z6458,Z1771,Z1771⟩,⟨Z2575,Z7733,Z2575,Z2575⟩,Z3559⟩,⟨⟨(R u23 Z1149 23),Z5683,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1970,Z6788,Z1970,Z1970⟩,Z2771,Z3816⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4524,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1392,Z5802,Z1392,Z1392⟩,⟨(R u107 Z2229 107),Z7229,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u107 Z554 107),(R (R Z5322 u22 22) u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1563 90),Z6130,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z7565 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨Z992,(R Z5468 u22 22),Z992,Z992⟩,⟨(R u107 Z1819 107),(R (R Z6530 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2633,(R (R Z7775 u64 64) u128 128),Z2633,Z2633⟩,Z3619⟩,⟨⟨(R u23 Z1166 23),Z5709,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1991,Z6821,Z1991,Z1991⟩,(R u23 Z2794 23),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4280 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5736,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2076,(R (R Z6880 u64 64) u128 128),Z2076,Z2076⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨Z247,Z4574,Z247,Z247⟩,⟨(R u12 Z1423 12),Z5835,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2269 107),(R Z7353 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 (R Z718 u77 77) 78),(R Z5370 u84 84),(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨Z1636,(R Z6282 u16 16),Z1636,Z1636⟩,⟨(R u113 Z2514 113),Z7647,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3393⟩,⟨⟨Z1076,(R Z5504 u22 22),Z1076,Z1076⟩,⟨Z1879,Z6618,Z1879,Z1879⟩,⟨(R Z2678 u84 84),(R Z7834 u40 40),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4340 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1336 90),Z5762,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7000 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u8 Z356 8),Z4626,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1472,Z5962,Z1472,Z1472⟩,⟨(R u109 Z2323 109),Z7426,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩,⟨⟨(R u78 Z819 78),(R Z5394 u84 84),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6366,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z7684 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3493⟩,⟨⟨Z1133,Z5668,Z1133,Z1133⟩,⟨(R u109 Z1925 109),Z6702,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2726 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4492,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1358 90),Z5781,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2204,Z7118,Z2204,Z2204⟩,Z2973⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4698,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z6062,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2363 109),Z7505,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z932 u84 84),(R Z5449 u22 22),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1777,Z6486,Z1777,Z1777⟩,⟨(R u49 Z2579 49),Z7739,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩,⟨⟨(R u23 Z1153 23),Z5689,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1976,Z6796,Z1976,Z1976⟩,Z2775,Z3829⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4536,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1397,Z5807,Z1397,Z1397⟩,⟨(R u107 Z2234 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u12 Z568 12),(R Z5352 u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1573,Z6154,Z1573,Z1573⟩,⟨(R u49 Z2490 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3317⟩,⟨⟨Z996,(R Z5475 u22 22),Z996,Z996⟩,⟨Z1840,Z6550,Z1840,Z1840⟩,⟨Z2647,(R (R (R Z7786 u40 40) u64 64) u128 128),Z2647,Z2647⟩,Z3639⟩,⟨⟨(R u23 Z1206 23),Z5713,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1995,(R (R Z6828 u64 64) u128 128),Z1995,Z1995⟩,(R Z2808 u63 63),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4294 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1275 u26 26),Z5743,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2081,(R (R Z6900 u64 64) u128 128),Z2081,Z2081⟩,Z2870⟩,⟨⟨Z283,Z4580,Z283,Z283⟩,⟨(R u12 Z1433 12),Z5845,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2274 107),(R Z7362 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5375 u84 84),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6294,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7654 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3399⟩,⟨⟨(R Z1090 u87 87),Z5655,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1883,Z6638,Z1883,Z1883⟩,⟨(R u49 Z2682 49),(R (R (R Z7841 u40 40) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4358 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1343 90),Z5766,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7026 u40 40) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4640,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1477,Z5986,Z1477,Z1477⟩,⟨(R u45 Z2331 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5404 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,Z6386,Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z7689,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3506⟩,⟨⟨Z1139,Z5673,Z1139,Z1139⟩,⟨Z1943,(R (R Z6747 u64 64) u128 128),Z1943,Z1943⟩,Z2748,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1371,Z5790,Z1371,Z1371⟩,⟨(R u43 Z2213 43),Z7135,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u78 Z503 78),Z4712,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1552 90),Z6082,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7511 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z982,(R Z5455 u22 22),Z982,Z982⟩,⟨Z1781,Z6494,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3601⟩,⟨⟨(R u23 Z1158 23),Z5696,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1982,(R (R Z6805 u64 64) u128 128),Z1982,Z1982⟩,Z2780,Z3833⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4553,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1407,Z5812,Z1407,Z1407⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5357 u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u79 Z1601 79),Z6174,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u49 Z2499 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3325⟩,⟨⟨Z1000,(R Z5479 u22 22),Z1000,Z1000⟩,⟨(R Z1862 u40 40),(R (R Z6566 u64 64) u128 128),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2652,(R (R Z7796 u64 64) u128 128),Z2652,Z2652⟩,Z3653⟩,⟨⟨(R u23 Z1210 23),Z5718,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R Z2020 u40 40),Z6848,(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2819,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4256 u22 22) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1221 8),Z5723,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2032,Z6861,Z2032,Z2032⟩,Z2840⟩,⟨⟨(R u65 Z221 65),Z4560,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,Z5825,Z1412,Z1412⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7329 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u45 Z637 45),(R Z5363 u84 84),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u127 Z1611 127),Z6214,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2507 113),(R (R (R Z7622 u40 40) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩,⟨⟨Z1005,(R Z5494 u22 22),Z1005,Z1005⟩,⟨Z1870,Z6586,Z1870,Z1870⟩,⟨Z2662,(R (R Z7816 u64 64) u128 128),Z2662,Z2662⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4306 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1283 90),Z5754,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2092,(R Z6965 u40 40),Z2092,Z2092⟩,Z2879⟩,⟨⟨Z300,Z4600,Z300,Z300⟩,⟨(R u90 Z1452 90),Z5860,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2306 45),(R (R Z7377 u16 16) u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3098⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R Z5380 u84 84),(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨Z1668,Z6338,Z1668,Z1668⟩,⟨(R u49 Z2523 49),(R Z7667 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3434⟩,⟨⟨Z1124,Z5660,Z1124,Z1124⟩,⟨Z1888,Z6674,Z1888,Z1888⟩,⟨(R u113 Z2712 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4474,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1349 90),Z5772,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2176,(R (R Z7081 u64 64) u128 128),Z2176,Z2176⟩,Z2946⟩,⟨⟨(R u1 Z423 1),Z4668,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1513 u77 77),Z6014,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u109 Z2356 109),(R (R Z7487 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z883,(R Z5413 u84 84),Z883,Z883⟩,⟨Z1755,(R (R Z6446 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R (R Z7722 u40 40) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3540⟩,⟨⟨Z1145,Z5678,Z1145,Z1145⟩,⟨(R Z1966 u40 40),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2764,Z3800⟩⟩,⟨⟨⟨Z141,Z4516,Z141,Z141⟩,⟨Z1387,Z5798,Z1387,Z1387⟩,⟨(R u43 Z2225 43),(R (R (R Z7162 u40 40) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z5317 u22 22) u84 84),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u78 Z1559 78),Z6110,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7538 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z988 u87 87),(R Z5465 u22 22),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1807,Z6518,Z1807,Z1807⟩,⟨(R u113 Z2617 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3616⟩,⟨⟨(R u23 Z1163 23),Z5703,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1988,(R (R Z6817 u64 64) u128 128),Z1988,Z1988⟩,Z2786,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4273 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z5733,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨(R Z2046 u111 111),(R Z6869 u40 40),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2853⟩,⟨⟨(R u65 Z233 65),Z4570,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1420,Z5830,Z1420,Z1420⟩,⟨(R u43 Z2250 43),(R Z7343 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3054⟩,⟨⟨(R u78 Z710 78),(R Z5367 u84 84),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1626,(R (R Z6230 u64 64) u128 128),Z1626,Z1626⟩,⟨(R u113 Z2511 113),Z7643,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3378⟩,⟨⟨Z1009,(R Z5499 u22 22),Z1009,Z1009⟩,⟨Z1876,(R (R Z6598 u64 64) u128 128),Z1876,Z1876⟩,⟨Z2675,(R (R Z7831 u64 64) u128 128),Z2675,Z2675⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4328 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1306,Z5758,Z1306,Z1306⟩,⟨(R Z2100 u72 72),Z6984,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u79 Z344 79),Z4612,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1468,Z5915,Z1468,Z1468⟩,⟨(R u109 Z2315 109),Z7406,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3102⟩,⟨⟨(R u79 (R u78 Z806 78) 79),(R Z5388 u84 84),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1678,Z6355,Z1678,Z1678⟩,⟨(R u49 Z2527 49),(R Z7675 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3488⟩,⟨⟨Z1128,Z5665,Z1128,Z1128⟩,⟨(R u45 Z1898 45),Z6690,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2719 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4482,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1354 90),Z5777,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2201,(R Z7112 u40 40),Z2201,Z2201⟩,Z2960⟩,⟨⟨Z459,Z4688,Z459,Z459⟩,⟨(R Z1518 u77 77),Z6046,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u109 Z2360 109),Z7502,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5445 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1772,Z6466,Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z7734,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3560⟩,⟨⟨(R u23 Z1150 23),Z5684,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1972,(R (R Z6792 u64 64) u128 128),Z1972,Z1972⟩,Z2772,Z3817⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4528,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1393,Z5803,Z1393,Z1393⟩,⟨(R u107 Z2230 107),(R (R Z7237 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z5323 u22 22) u84 84),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z6134,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R Z2483 u111 111),Z7574,(R Z2483 u111 111),(R Z2483 u111 111)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨Z993,(R Z5469 u22 22),Z993,Z993⟩,⟨(R u107 Z1827 107),Z6534,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2639,(R Z7776 u40 40),Z2639,Z2639⟩,Z3620⟩,⟨⟨(R u23 Z1167 23),Z5710,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1992,Z6822,Z1992,Z1992⟩,(R u23 Z2797 23),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4284 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,Z5738,Z1254,Z1254⟩,⟨Z2077,(R (R Z6882 u64 64) u128 128),Z2077,Z2077⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4575,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u12 Z1430 12),Z5840,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2270 107),(R Z7355 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 (R Z719 u77 77) 78),(R Z5371 u84 84),(R u78 (R Z719 u77 77) 78),(R u78 (R Z719 u77 77) 78)⟩,⟨(R Z1646 u16 16),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2515 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3394⟩,⟨⟨Z1077,(R Z5506 u22 22),Z1077,Z1077⟩,⟨Z1880,(R (R Z6626 u64 64) u128 128),Z1880,Z1880⟩,⟨(R Z2679 u84 84),(R (R (R Z7836 u40 40) u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4350 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1337 90),Z5763,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7008 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u8 Z359 8),Z4628,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1473,Z5970,Z1473,Z1473⟩,⟨(R u109 Z2325 109),Z7429,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5395 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6374,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7686 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩,⟨⟨Z1134,Z5669,Z1134,Z1134⟩,⟨(R u109 Z1930 109),(R (R Z6706 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2731,Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4494,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1359 90),Z5783,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2205,(R (R Z7127 u64 64) u128 128),Z2205,Z2205⟩,(R u90 Z2976 90)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4700,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z6066,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7506 u40 40),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3189⟩,⟨⟨(R u23 Z941 23),(R Z5450 u22 22),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1778,(R (R Z6489 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u49 Z2588 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3577⟩,⟨⟨(R u23 Z1154 23),Z5691,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1979,Z6798,Z1979,Z1979⟩,Z2776,Z3830⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4540,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1401,Z5808,Z1401,Z1401⟩,⟨(R u107 Z2238 107),(R Z7307 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u12 Z573 12),(R Z5353 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u23 Z1574 23),Z6158,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u49 Z2491 49),Z7589,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3321⟩,⟨⟨Z997,(R Z5476 u22 22),Z997,Z997⟩,⟨Z1853,Z6554,Z1853,Z1853⟩,⟨Z2648,(R (R Z7790 u64 64) u128 128),Z2648,Z2648⟩,Z3641⟩,⟨⟨(R u23 (R u8 Z1207 8) 23),Z5714,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z1996,(R (R Z6838 u64 64) u128 128),Z1996,Z1996⟩,(R u127 Z2815 127),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4296 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1276 u26 26),Z5744,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2083,(R Z6924 u16 16),Z2083,Z2083⟩,Z2872⟩,⟨⟨(R u78 Z290 78),Z4584,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1435 u26 26),Z5853,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2276 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3082⟩,⟨⟨(R u79 Z755 79),(R Z5376 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6310,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z7658,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3417⟩,⟨⟨(R Z1091 u87 87),Z5656,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1884,Z6646,Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R (R (R Z7842 u40 40) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4360 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1344 90),Z5768,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7030 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4644,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1493,Z5990,Z1493,Z1493⟩,⟨(R u45 Z2332 45),(R (R Z7460 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5408 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,Z6390,Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z7693,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3517⟩,⟨⟨Z1140,Z5674,Z1140,Z1140⟩,⟨Z1949,(R (R Z6763 u64 64) u128 128),Z1949,Z1949⟩,(R Z2756 u22 22),Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4504,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1381,Z5793,Z1381,Z1381⟩,⟨(R u43 Z2214 43),(R (R Z7144 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2983⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4716,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u78 Z1553 78),Z6086,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2435,(R (R Z7521 u64 64) u128 128),Z2435,Z2435⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5458 u22 22),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1782,Z6498,Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3602⟩,⟨⟨(R u23 Z1159 23),Z5698,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1983,Z6806,Z1983,Z1983⟩,Z2781,Z3845⟩⟩,⟨⟨⟨Z194,Z4554,Z194,Z194⟩,⟨Z1408,Z5814,Z1408,Z1408⟩,⟨Z2242,(R Z7320 u16 16),Z2242,Z2242⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5358 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u127 Z1602 127),Z6178,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2500 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3326⟩,⟨⟨Z1001,(R Z5482 u22 22),Z1001,Z1001⟩,⟨(R Z1863 u40 40),Z6570,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2653,(R Z7797 u40 40),Z2653,Z2653⟩,Z3654⟩,⟨⟨(R u23 (R u8 Z1211 8) 23),Z5719,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R Z2021 u40 40),(R Z6850 u40 40),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u127 Z2821 127),Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27671 ok27671)
