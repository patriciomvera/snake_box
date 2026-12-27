import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s36390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 7674728330355460833316) (lf 57349)) (node (lf 26941055131661) (lf 774711501327269928) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772246155) (lf 116007603929096) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 1098968476816801804) (lf 15906726059) (lf 15906726059))) (node (node (lf 109962438189188) (lf 1080971123556745246) (lf 855787287454646320) (lf 109962438189188)) (node (lf 4094058533) (lf 94564442914860) (lf 4094058533) (lf 4094058533)) (node (lf 132505178595529) (lf 1004417077119418404) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488242360368) (lf 6789203537927871021070) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1261056277933637652) (lf 139648916504634) (lf 8781695128555888640080) (lf 1261056277933637652)) (node (lf 94902964506261946789871642) (lf 8855392018564662329398) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007691) (lf 639585917098639368) (lf 1007691) (lf 1007691)) (node (lf 139654823035114) (lf 7010609506107596963860) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 1026913085091496068) (lf 756691607138664478) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 9371900858127027437632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 8707691939896383438856) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 1044936279357980728) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3309933) (lf 8560118003799113007142) (lf 1597587)) (node (lf 59926403915789) (lf 1080956277062320168) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 116010422517772) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630956) (lf 103358119936012) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10671480971) (lf 107213659013160) (lf 1099005860212703280) (lf 10671480971)) (node (lf 11363464596172407341076) (lf 918828888426643500) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 102762089264516544363790356) (lf 1004406082405629994) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 855771900063236116) (lf 16577896691) (lf 16577896691))) (node (node (lf 12684894363) (lf 1144021520621748288) (lf 12684894363) (lf 12684894363)) (node (lf 1564735) (lf 1144019866924613690) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 765699906710355976) (lf 1663131) (lf 1663131)) (node (lf 17114816703) (lf 801730904363253796) (lf 17114816703) (lf 17114816703))) (node (node (lf 26940786663461) (lf 7822239229252087496734) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 954873078608461896) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 9003083039456151584776) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506485) (lf 1044949473497514064) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 6789203553321033809962) (lf 13221666949)) (node (lf 16040419471) (lf 918826689403387944) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967695) (lf 950373880517230612) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994217999302828) (lf 936849882931986444) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5436219405) (lf 878307492667850806) (lf 7231970454783723536440) (lf 5436219405)) (node (lf 105015777091735) (lf 9372026947921477763116) (lf 105015777091735) (lf 105015777091735)) (node (lf 778263) (lf 950367285460631602) (lf 778263) (lf 778263)) (node (lf 8523800691) (lf 9002749779680795328532) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777367054) (lf 954876376337989699) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325175) (lf 113258019799098) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 7674584199774221926408) (lf 778271) (lf 778271)) (node (lf 3252619) (lf 1098969579281874982) (lf 3252619) (lf 3252619))) (node (node (lf 31339370061833) (lf 864777996316704798) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 9371900864724097204300) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 57731139051561) (lf 828743699054886924) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506497) (lf 765702099828031524) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 10939531331) (lf 9003074050948594499626) (lf 13356032135)) (node (lf 7583703081) (lf 1080956277868068904) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 122609506451536) (lf 5436465225) (lf 5436465225)) (node (lf 16040911055) (lf 6051198666989325418510) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 107215269134394) (lf 8707718990081450033212) (lf 14295408773)) (node (lf 466999) (lf 8855301946572114755638) (lf 466999) (lf 466999)) (node (lf 1630359) (lf 639585914816921608) (lf 1630359) (lf 1630359)) (node (lf 2023609) (lf 882786895388868628) (lf 2023609) (lf 2023609))) (node (node (lf 319523) (lf 13087244384) (lf 319523) (lf 319523)) (node (lf 12953575613) (lf 8855337980866691924032) (lf 12953575613) (lf 12953575613)) (node (lf 1876163) (lf 846751500763267080) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 114359947362352) (lf 3424537) (lf 3424537))) (node (node (lf 8560118005452542083208) (lf 8855392005370522796062) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013001) (lf 1144027563506499662) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 107762877497356) (lf 15638241481) (lf 15638241481)) (node (lf 3359055) (lf 7010564478907416199204) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 9002947946860493013028) (lf 1106053)) (node (lf 59926403964965) (lf 819747495050919976) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 1004403881100640264) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 801734195516096524) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 1144021518340046878) (lf 1062952873400696880) (lf 5033271307)) (node (lf 7852154917) (lf 7379562415175108132908) (lf 7852154917) (lf 7852154917)) (node (lf 131955422773452) (lf 1062972118612672548) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507192107217) (lf 7674692289463813898254) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 918841539252813888) (lf 8781713156148537688168) (lf 1269787)) (node (lf 4362575931) (lf 100063880413238) (lf 4362575931) (lf 4362575931)) (node (lf 1827037) (lf 7674485120582419595272) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 9002866873271107174420) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10847144912192706764834) (lf 7084324430306089467934) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125907840344261) (lf 1080969472007602240) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 7231970428395444469768) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 855787294031331388) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8560226090190170095654) (lf 2483101701)) (node (lf 130304812884139) (lf 7527136365566029725736) (lf 130304812884139) (lf 130304812884139)) (node (lf 990906280989769924) (lf 122608163454988) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110016824881924623227781164) (lf 127550328537100) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 113810124955783) (lf 107213926907948) (lf 7010591508201761865778) (lf 113810124955783)) (node (lf 34638441930803) (lf 7822347323339725979692) (lf 34638441930803) (lf 34638441930803)) (node (lf 134705007206549) (lf 1098994318964588586) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 1071944682177413140) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832607393) (lf 109962102308936) (lf 14832607393) (lf 14832607393)) (node (lf 35738356211743) (lf 1080973869248479290) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 846764700003172360) (lf 6510321749) (lf 6510321749)) (node (lf 140204578889919) (lf 882795697656070180) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 31339370061863) (lf 9371765731446508404766) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503794375) (lf 109959485063240) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 78068546912268) (lf 7449927719) (lf 7449927719)) (node (lf 3506487) (lf 1062977066146562152) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006706695) (lf 3473789) (lf 6936804527508742930474) (lf 1006706695)) (node (lf 104465014505614) (lf 7822347321140702724136) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092566125297862) (lf 122606553661476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584177088541573222) (lf 1098979471933243404) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1225023082331226120) (lf 954870335600754742) (lf 9002857885863061717048) (lf 1225023082331226120)) (node (lf 105015642841255) (lf 918834384642457654) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 1098994319501459506) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7986798647) (lf 765693303735009300) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014166282383) (lf 1144027568137027662) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 116556554731578) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 6789149491433807593480) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 846770199171924010) (lf 3547567) (lf 3547567))) (node (node (lf 89462576903014139050622984) (lf 7527172388865490616350) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912455614661) (lf 1080976069077368908) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 936830091722391564) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227973) (lf 7674611236765148987428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73733) (lf 878301993499017246) (lf 882803388063301680) (lf 73733)) (node (lf 3959873587) (lf 7084369473998944649260) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 1004393987374891044) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 738678309348737038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 450583) (lf 109964249595962) (lf 8560226102284798001212) (lf 450583)) (node (lf 532537) (lf 900819987475267638) (lf 532537) (lf 532537)) (node (lf 6510288981) (lf 765686706262343688) (lf 6510288981) (lf 6510288981)) (node (lf 16443580601) (lf 1098959680723877908) (lf 16443580601) (lf 16443580601))) (node (node (lf 1368227) (lf 1144046257687216240) (lf 1368227) (lf 1368227)) (node (lf 12953559201) (lf 7822338327135587500096) (lf 12953559201) (lf 12953559201)) (node (lf 1892547) (lf 1062924286098276360) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 134151156957232) (lf 3359007) (lf 3359007))) (node (node (lf 10994520700901422022666) (lf 86869740879902) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560226109437932765320) (lf 1080980467123880020) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145129) (lf 130852622024716) (lf 16175145129) (lf 16175145129)) (node (lf 3539279) (lf 6936804524210208047140) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 801731996492890150) (lf 1597573)) (node (lf 33538393350181) (lf 819747499480105000) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 116008409006092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930667) (lf 882798990016725004) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476885643) (lf 107213658472488) (lf 936856480001851440) (lf 11476885643)) (node (lf 7852236857) (lf 864785692898099244) (lf 7852236857) (lf 7852236857)) (node (lf 942163) (lf 122606686961702) (lf 942163) (lf 942163)) (node (lf 16175177961) (lf 8707800029585975410702) (lf 16175177961) (lf 16175177961))) (node (node (lf 3959644179) (lf 954870336271843392) (lf 3959644179) (lf 3959644179)) (node (lf 8389107771) (lf 1144014369366966326) (lf 8389107771) (lf 8389107771)) (node (lf 1810587) (lf 666607514862911496) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 8560226080294565445652) (lf 2089087) (lf 2089087))) (node (node (lf 15503532199) (lf 774706003769131038) (lf 15503532199) (lf 15503532199)) (node (lf 125908377247941) (lf 918844281589432392) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8781496930589865377800) (lf 15638241477) (lf 15638241477)) (node (lf 3326251) (lf 1062952876890751036) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 846770192460939306) (lf 4630618117)) (node (lf 129754989961386) (lf 864783495753891880) (lf 129754989961386) (lf 129754989961386)) (node (lf 1062970472298815684) (lf 116009215361044) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507057823917) (lf 828760191729549324) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739465) (lf 878307491996762156) (lf 9002839868166017318962) (lf 1006739465)) (node (lf 65425170161703) (lf 954857685445673004) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002018649834406036) (lf 116011093688368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566579) (lf 738671705970737172) (lf 8389566579) (lf 8389566579))) (node (node (lf 990895282853200020) (lf 1144024269602144328) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216705591) (lf 954875276826345530) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369941) (lf 1044923083607834632) (lf 8389369941) (lf 8389369941)) (node (lf 2089153) (lf 1098968479770247204) (lf 2089153) (lf 2089153))) (node (node (lf 57728185999399) (lf 954849988058759198) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 1144024264971616328) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 855761998686830604) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 1099008062188847212) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9002839863767970807850) (lf 9597689991)) (node (lf 130854635749518) (lf 9371873823335123632168) (lf 130854635749518) (lf 130854635749518)) (node (lf 8781650092016033906830) (lf 14161281072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 1044938474622779404) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 1080971125167358006) (lf 8560226100085774745656) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1080963973643714614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 1062965522885083192) (lf 2023641) (lf 2023641)) (node (lf 2023607) (lf 7231889370199221420052) (lf 2023607) (lf 2023607))) (node (node (lf 8191210140627843104918) (lf 116561319559252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222010417) (lf 139646433230906) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457315920) (lf 765686706665242632) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293453) (lf 1044928582776586282) (lf 3293453) (lf 3293453))) (node (node (lf 101716168335497) (lf 9371846796239801221150) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 8855392031758801862734) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145191) (lf 90170691190796) (lf 16175145191) (lf 16175145191)) (node (lf 3424585) (lf 828752495148138532) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4899282953) (lf 878307491057238046) (lf 1098976173398310960) (lf 4899282953)) (node (lf 100067571941522) (lf 8855256905078282829868) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510223437) (lf 801730899195871268) (lf 6510223437) (lf 6510223437)) (node (lf 62129856913457) (lf 936836692953399310) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546503) (lf 6442926115) (lf 8707908141265799938108) (lf 10671546503)) (node (lf 12953526455) (lf 7822338321638029361206) (lf 12953526455) (lf 12953526455)) (node (lf 794713) (lf 846751500762972168) (lf 794713) (lf 794713)) (node (lf 15638143161) (lf 7674647256766074994708) (lf 15638143161) (lf 15638143161))) (node (node (lf 88255274378863047984037892) (lf 6715371534432717832222) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 9371864829330008408128) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 7674647250169005228040) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 936846589766008882) (lf 3490079) (lf 3490079))) (node (node (lf 10994736881380117200906) (lf 1144001175227432990) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1663051) (lf 1144046255204073568) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 90163174998028) (lf 1925227) (lf 1925227)) (node (lf 3490133) (lf 9002839860469435924516) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1044926379994775590) (lf 1597575)) (node (lf 59927477755949) (lf 918826688061063208) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114897932) (lf 116009885581324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 1071950177184858124) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5167751181) (lf 927848736896958504) (lf 1071971067906097200) (lf 5167751181)) (node (lf 4093943829) (lf 7822320301741961707564) (lf 4093943829) (lf 4093943829)) (node (lf 1728659) (lf 122606955397162) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 87970862727188) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1269899) (lf 1080971125838446656) (lf 1269899) (lf 1269899)) (node (lf 68723839311917) (lf 954868679756480570) (lf 68723839311917) (lf 68723839311917)) (node (lf 1728715) (lf 8707529810309797806088) (lf 1728715) (lf 1728715)) (node (lf 14093884494345342271550) (lf 9003074038853966594068) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15503646887) (lf 819741997492781086) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 927851480844189768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 8560226073697495678984) (lf 15906676901) (lf 15906676901)) (node (lf 3326257) (lf 1098982773421408318) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 1044928579018031146) (lf 10000343173)) (node (lf 11476983951) (lf 8855337967672552390696) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465358) (lf 950357387842568212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 1044932977064558604) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5435940873) (lf 1144008871808172067) (lf 8781587025672157134898) (lf 5435940873)) (node (lf 105015777091763) (lf 1080958476085887020) (lf 105015777091763) (lf 105015777091763)) (node (lf 729159) (lf 127558314950704) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 7010501419716539875348) (lf 16443662549) (lf 16443662549))) (node (node (lf 1302559) (lf 1080976073842098252) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 1144026463994478650) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 6125057697579801018376) (lf 1810637) (lf 1810637)) (node (lf 3162371) (lf 828753601639153702) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128485) (lf 1144001175226892318) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 9371873843126332932172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 738671705165299724) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 6789149506826970382372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 8560136020396645777450) (lf 10134610055)) (node (lf 62126769446957) (lf 9371900844932887904296) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 122608164274236) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773485263) (lf 936853181466918924) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5704425491) (lf 1144021519950659638) (lf 8707908139066776682552) (lf 5704425491)) (node (lf 9076653869361651826838) (lf 7527136373262611120182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728663) (lf 1098994320709419076) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 801722100888240148) (lf 17114783927) (lf 17114783927))) (node (node (lf 12953329823) (lf 1144030866671910996) (lf 12953329823) (lf 12953329823)) (node (lf 1441187619047702576) (lf 7527172407557188288576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 7674611221371986198536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 101165807632432) (lf 3490065) (lf 3490065))) (node (node (lf 128105521160329) (lf 918821193724297246) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906181) (lf 113258019946574) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257833) (lf 97867272699916) (lf 15638257833) (lf 15638257833)) (node (lf 3375437) (lf 1062939679261065252) (lf 3375437) (lf 3375437)))) (node (node (node (lf 109960357789828) (lf 954870333990141982) (lf 936849882931986480) (lf 109960357789828)) (node (lf 4094107699) (lf 900814488306401324) (lf 4094107699) (lf 4094107699)) (node (lf 7583965257) (lf 1004403882979688484) (lf 7583965257) (lf 7583965257)) (node (lf 62129722499121) (lf 7674611224670521081870) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825393673) (lf 131952334995514) (lf 9002947961154144174142) (lf 3825393673)) (node (lf 34638710399027) (lf 9371864823832450269238) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777865) (lf 1062924286097981448) (lf 1777865) (lf 1777865)) (node (lf 8389615675) (lf 7231952420594004721684) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905692565637) (lf 7527028273677414498334) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 927847084676726848) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 7010591485112017682440) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 846777895753318456) (lf 3227941) (lf 3227941))) (node (node (lf 1053936882281627786) (lf 7379472340983537303592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 87970057707528) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 882795691481792524) (lf 7449960491) (lf 7449960491)) (node (lf 3391835) (lf 8707709969688055742500) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 8560226089090658467876) (lf 90119)) (node (lf 59926672416811) (lf 8855211866882985787432) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 122604673695752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 91262686642188) (lf 16846282987) (lf 16846282987))) (node (node (lf 1138699) (lf 89620801880094) (lf 882808885621522480) (lf 1138699)) (node (lf 4094058517) (lf 1080958476085575724) (lf 4094058517) (lf 4094058517)) (node (lf 132505178579145) (lf 1044951123033391140) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 8707664921597154050062) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573028832359645192) (lf 139651063988282) (lf 9003056057440805912656) (lf 10330573028832359645192)) (node (lf 94905178124558541550665770) (lf 954863184882860086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 614427) (lf 6789041405042750504968) (lf 614427) (lf 614427)) (node (lf 68727329366077) (lf 7674692292762348781588) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026915284114751620) (lf 9371702681051725103134) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 1080969471202164800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 8781478916191355863048) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 1062950677867495480) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 8707691956389057855526) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 92367298707496) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306960662733) (lf 116010825220108) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016382146554406048989228) (lf 104457765781516) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955787) (lf 1144021519011135528) (lf 1071986461069115440) (lf 113810124955787)) (node (lf 11363716799950966112276) (lf 8855355984270085161004) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 102762974726248130400632852) (lf 950367284923760682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 936836693356052500) (lf 16846332147) (lf 16846332147))) (node (node (lf 12684845205) (lf 918844288233209928) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244535) (lf 927851479636181050) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 87970057420808) (lf 2056347) (lf 2056347)) (node (lf 17114783983) (lf 828752502127525924) (lf 17114783983) (lf 17114783983))) (node (node (lf 31338833174565) (lf 819742000042917918) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912811079) (lf 8855392028460266979400) (lf 6912811079) (lf 6912811079)) (node (lf 1892455) (lf 666610811518697484) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 1062963872007028816) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 6936777505910978658346) (lf 13221798021)) (node (lf 12819161231) (lf 8855355982071061905448) (lf 12819161231) (lf 12819161231)) (node (lf 113813078204559) (lf 1044957719029415956) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1044936275599491084) (lf 1957999) (lf 1957999))) (node (node (lf 5436219401) (lf 900827140072210486) (lf 7674692312553558081592) (lf 5436219401)) (node (lf 135802505339063) (lf 1144008871808827436) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 950373882530496562) (lf 974919) (lf 974919)) (node (lf 7986896951) (lf 747678905225494548) (lf 7986896951) (lf 7986896951))) (node (node (lf 88521357615247) (lf 954876383787122766) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551833759) (lf 1144027563506122810) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 8560027915313891016712) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 93469226172458) (lf 3293443) (lf 3293443))) (node (node (lf 57728186064937) (lf 8855301933377975222302) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754491495030974873608) (lf 1080976068271931468) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 62129453998121) (lf 846758097832804364) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 6567806592340562624548) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 756694358199435294) (lf 828760191729549360) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 9372026945722454507560) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192783) (lf 129756533358700) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 6789068429939049660430) (lf 17114718415) (lf 17114718415))) (node (node (lf 116558232961156) (lf 109955995090979) (lf 9002866895261339729980) (lf 116558232961156)) (node (lf 4362543159) (lf 864791192335286326) (lf 4362543159) (lf 4362543159)) (node (lf 2023575) (lf 666607512983797768) (lf 2023575) (lf 2023575)) (node (lf 2007273) (lf 936830091722620948) (lf 2007273) (lf 2007273))) (node (node (lf 352291) (lf 139648916504672) (lf 352291) (lf 352291)) (node (lf 12953575609) (lf 900825486912454720) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 882780298319101960) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 127554087092272) (lf 3473689) (lf 3473689))) (node (node (lf 1044936279962468488) (lf 954849990743326750) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035209) (lf 1080980466318442580) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241449) (lf 114359947362316) (lf 15638241449) (lf 15638241449)) (node (lf 3408207) (lf 7674647265562168016932) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 8781695104366632828964) (lf 1138821)) (node (lf 33538124898317) (lf 7084369471799921393704) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162573) (lf 950362884595482632) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 828755793682972684) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403045515) (lf 774711505823563816) (lf 1071960072789655600) (lf 10403045515)) (node (lf 7852154901) (lf 7527136367765052981292) (lf 7852154901) (lf 7852154901)) (node (lf 131955422773448) (lf 1098994318561935396) (lf 131955422773448) (lf 131955422773448)) (node (lf 16175194345) (lf 8707709957593427836942) (lf 16175194345) (lf 16175194345))) (node (node (lf 2080595987) (lf 927847087293972544) (lf 2080595987) (lf 2080595987)) (node (lf 35738222026797) (lf 1144014369366736950) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810643) (lf 720657313366704136) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 7674728321559367811092) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144904496058220550) (lf 7379472335485979164702) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713432342661) (lf 9372026958916594040896) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 7674692286165279014920) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 882808891795603516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 9002947947960004640806) (lf 4630585349)) (node (lf 130304812884133) (lf 7822284270745919422504) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697860) (lf 134154579509260) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057873101) (lf 129749620228108) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706439) (lf 864785690750451747) (lf 7231952437086679138354) (lf 13892706439)) (node (lf 31339772796967) (lf 8855364991469339918380) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 122607492284464) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 1098966279941685268) (lf 16846315699) (lf 16846315699))) (node (node (lf 14832607381) (lf 109964249792584) (lf 14832607381) (lf 14832607381)) (node (lf 69823350956087) (lf 109959484866618) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 855771899257929736) (lf 6510321741) (lf 6510321741)) (node (lf 140204578824383) (lf 936838893184614436) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 26940786663433) (lf 864777994169171998) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 1144024264971386952) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 801718802353078284) (lf 16040927463) (lf 16040927463)) (node (lf 3522871) (lf 1071984265401319528) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 7674674290458467172394) (lf 2617319431)) (node (lf 130854635782310) (lf 927833888658145320) (lf 130854635782310) (lf 130854635782310)) (node (lf 8191291231262545068174) (lf 116009618112550) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503521126143666995278) (lf 855787287454646284) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1225023082331209736) (lf 100066497658934) (lf 7674701319752812838968) (lf 1225023082331209736)) (node (lf 105015642841239) (lf 927841584031416374) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777875) (lf 1099000916571226162) (lf 1777875) (lf 1777875)) (node (lf 2023667) (lf 6567806583544469602324) (lf 2023667) (lf 2023667))) (node (node (lf 87421577519247) (lf 116554675683363) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356260921) (lf 1144030862041055290) (lf 35738356260921) (lf 35738356260921)) (node (lf 12986944728738600517712) (lf 6936723444023752441864) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 855777398426681386) (lf 3178765) (lf 3178765))) (node (node (lf 101716168335525) (lf 900806793335734302) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 9372026965513663807564) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 1044916484389896204) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293509) (lf 8707628904894762926116) (lf 3293509) (lf 3293509)))) (node (node (node (lf 335881) (lf 89620801339422) (lf 936846584397054000) (lf 335881)) (node (lf 7717969971) (lf 7379517379178834346028) (lf 7717969971) (lf 7717969971)) (node (lf 62127843418185) (lf 950352990869733412) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 87970460073998) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691241495) (lf 112163272884282) (lf 8707800054874742849596) (lf 3691241495)) (node (lf 466985) (lf 8855337975369133785142) (lf 466985) (lf 466985)) (node (lf 5973385289) (lf 74770012012552) (lf 5973385289) (lf 5973385289)) (node (lf 1908953) (lf 6789203541226405904404) (lf 1908953) (lf 1908953))) (node (node (lf 1400995) (lf 139648916504700) (lf 1400995) (lf 1400995)) (node (lf 12953526433) (lf 918839883542921280) (lf 12953526433) (lf 12953526433)) (node (lf 1990891) (lf 1098953083654111240) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 828760198708920370) (lf 3408159) (lf 3408159))) (node (node (lf 10994736881380184383522) (lf 1144001175227203614) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262138234951729288) (lf 9372026969911710318676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 134151156957196) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375445) (lf 7674674287159932289060) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 828753594659766310) (lf 1138823)) (node (lf 26941055082509) (lf 9371765736944066543656) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 14161281036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 936842186350477324) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624500363) (lf 864783498371137576) (lf 1044942872669356080) (lf 13624500363)) (node (lf 3825508373) (lf 8855301941074556616748) (lf 3825508373) (lf 3825508373)) (node (lf 1745107) (lf 1004403883113906214) (lf 1745107) (lf 1745107)) (node (lf 132507057856721) (lf 9003083042754686468110) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959644171) (lf 105564055797824) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860077) (lf 900825483422728250) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827019) (lf 6567707497755597504520) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529118) (lf 9002947938064399990804) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100616656707719) (lf 8855211861385427648542) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 8855355999663247949896) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 9002857859474782650376) (lf 15638241445) (lf 15638241445)) (node (lf 3178801) (lf 1098981673909780540) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 855777391849898026) (lf 2483200005)) (node (lf 1062952877763674276) (lf 9371810772940340330536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695823) (lf 950349691261059092) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 846774590507466764) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288457229) (lf 918828887084204067) (lf 7010609522600271380530) (lf 3288457229)) (node (lf 93694038668630720082395158) (lf 8855392013067104190508) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9002984002601856041108) (lf 122608163455024) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329300565) (lf 6567779561946705330196) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 120958896832666) (lf 927853686511222860) (lf 120958896832666) (lf 120958896832666)) (node (lf 69823216705567) (lf 112156629106746) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 1062937482117349384) (lf 8389369933) (lf 8389369933)) (node (lf 17114734785) (lf 765703206855852070) (lf 17114734785) (lf 17114734785))) (node (node (lf 57727112241161) (lf 86867861520414) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 927853679867445324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 936826793187459084) (lf 16577847527) (lf 16577847527)) (node (lf 3244351) (lf 1099009161700474990) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 7010609518202224869418) (lf 10134560903)) (node (lf 35737416605737) (lf 954855486422417448) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 14966587440) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 1062952873400696844) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013756563) (lf 100066497888310) (lf 8707800052675719594040) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 100063880101942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 1062972119954849848) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 8560054943508725055508) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140627843104910) (lf 1080980471888609364) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11806208975238779568176) (lf 131949717749818) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 6567806576947399835656) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 1062942981286101034) (lf 3375377) (lf 3375377))) (node (node (lf 101716168319113) (lf 7822338308443889827870) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 954876379022393422) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 91270202834956) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457353) (lf 846766893926055972) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110512261111943) (lf 900827138461597726) (lf 846777889042399280) (lf 110512261111943)) (node (lf 133053122240674) (lf 819749698503360556) (lf 133053122240674) (lf 133053122240674)) (node (lf 7583965261) (lf 950357388916310052) (lf 7583965261) (lf 7583965261)) (node (lf 62129856716849) (lf 6567779558648170446862) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282224791) (lf 10939531322) (lf 8781695117560772362300) (lf 12282224791)) (node (lf 12416639145) (lf 918834385984782390) (lf 12416639145) (lf 12416639145)) (node (lf 729161) (lf 855758700151930888) (lf 729161) (lf 729161)) (node (lf 1108019664322756792) (lf 8707664924895688933396) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 95119098552453) (lf 756691602709479454) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 7822347334334842257472) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 8707664918298619166728) (lf 1597603) (lf 1597603)) (node (lf 3522847) (lf 1044932980823097394) (lf 3522847) (lf 3522847))) (node (node (lf 11611234443) (lf 6715389554328785485864) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 139646433460320) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 801730896981164044) (lf 7449976939) (lf 7449976939)) (node (lf 3539285) (lf 7010609514903689986084) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1098969576328527910) (lf 1204363)) (node (lf 59926672416781) (lf 927833887450021928) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 122606955347980) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 1098971775351734284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887797121270128132100) (lf 954870334661230632) (lf 1098992666072973360) (lf 9887797121270128132100)) (node (lf 7852236837) (lf 900814489917128748) (lf 7852236837) (lf 7852236837)) (node (lf 1744981) (lf 950357389318963242) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 801728704534691860) (lf 1990771) (lf 1990771))) (node (node (lf 10671579283) (lf 105564056027200) (lf 10671579283) (lf 10671579283)) (node (lf 8389107757) (lf 105559559241786) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 9002677715489687502856) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 747687708834709540) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503515783) (lf 7084369466302363254814) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 8855365006862502707272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 8707800026287440527368) (lf 16443547845) (lf 16443547845)) (node (lf 3375413) (lf 1044942876427747396) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 1062942977795948586) (lf 11074084997)) (node (lf 16040419495) (lf 900812292772921384) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929432590) (lf 950362885400789012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855504637150434525356) (lf 1062947375842476044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5436219407) (lf 100066497347638) (lf 9002947954557074407474) (lf 5436219407)) (node (lf 101717107957927) (lf 94566322274348) (lf 101717107957927) (lf 101717107957927)) (node (lf 974937) (lf 134154579509296) (lf 974937) (lf 974937)) (node (lf 16443547861) (lf 7231862348601457147924) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960965571011592206) (lf 112163273277516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691372703) (lf 954876376337989690) (lf 106115691372703) (lf 106115691372703)) (node (lf 794719) (lf 738665108900970504) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 855775199403425830) (lf 3187075) (lf 3187075))) (node (node (lf 31338833158153) (lf 7379562407478526738462) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 954875277631717452) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 765693303332175884) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 7674593222366639472676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 8707709972986590625834) (lf 11208351879)) (node (lf 7583703085) (lf 1080956277062631464) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 122608298491966) (lf 5436465229) (lf 5436465229)) (node (lf 17114718443) (lf 1062963868517138444) (lf 17114718443) (lf 17114718443))) (node (node (lf 5704425477) (lf 105557411708963) (lf 9003074058645175894072) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 7600923349557583544374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 1062965524495695952) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 828743699055116308) (lf 16577781943) (lf 16577781943))) (node (node (lf 12886220958) (lf 131952334995552) (lf 12886220958) (lf 12886220958)) (node (lf 1441187619047669808) (lf 7600959383852160712768) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 9002776794681489833992) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 103364830920752) (lf 3522833) (lf 3522833))) (node (node (lf 828755251310133384) (lf 9371864810638310735902) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119310502109321) (lf 1144027563506270286) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 101165807632396) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391821) (lf 1098968476816900132) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900812293645844612) (lf 89620801650718) (lf 1044936275599491120) (lf 900812293645844612)) (node (lf 3825623077) (lf 918828887084318764) (lf 3825623077) (lf 3825623077)) (node (lf 7584096337) (lf 950362886474530852) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 828740400520232974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825377289) (lf 131954482479162) (lf 8707800059272789360708) (lf 3825377289)) (node (lf 34638710399019) (lf 927841585239539766) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 1098953083653816328) (lf 761931) (lf 761931)) (node (lf 8523833403) (lf 7674674278363839266836) (lf 8523833403) (lf 8523833403))) (node (node (lf 774711505958748292) (lf 7822176178857304195102) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 954868680561950784) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 7231952413996934955016) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 855785095008075832) (lf 3309861) (lf 3309861))) (node (node (lf 1417261) (lf 7527046293573482151976) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1004392885984198664) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 936838887815544844) (lf 16040960235) (lf 16040960235)) (node (lf 3318163) (lf 9002857874867945439268) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548871) (lf 3490145) (lf 8707800041680603316260) (lf 548871)) (node (lf 33538124898341) (lf 774711503206318120) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 1004400582565707784) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 846767993437601804) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 107212987924510) (lf 936852081955274800) (lf 1006739467)) (node (lf 7852236851) (lf 94566321963052) (lf 7852236851) (lf 7852236851)) (node (lf 1080978823360118984) (lf 1044957720103157796) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107241) (lf 6936804512115580141582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261056277933637640) (lf 900825489529700416) (lf 8781713142954398154832) (lf 1261056277933637640)) (node (lf 94905178124558541550665754) (lf 9371900852629469298742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007643) (lf 6936615357632695353352) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675347548) (lf 9002857866071852417044) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368103) (lf 6715389548831227346974) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 105561438552128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 9002839845076273135624) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 1071957877122252856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3162479) (lf 7674692302657953431590) (lf 1089541)) (node (lf 103915460059301) (lf 1144006672785031208) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629957) (lf 122607894986764) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630434348) (lf 107756703318028) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13892706443) (lf 819749701120606252) (lf 1099008059235991600) (lf 13892706443)) (node (lf 11363716799950965997588) (lf 918828890305691692) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 134704738771141) (lf 1044951123436044330) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 1044923084413141012) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684894357) (lf 927851487487967304) (lf 12684894357) (lf 12684894357)) (node (lf 35738356244511) (lf 954873077803057210) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 801728703729385480) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783935) (lf 846766900637040676) (lf 17114783935) (lf 17114783935))) (node (node (lf 22542605918217) (lf 8855256897381701435422) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528711) (lf 9371900862525073948744) (lf 4899528711) (lf 4899528711)) (node (lf 7449944167) (lf 87970459795468) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 1071971071261786192) (lf 3408183) (lf 3408183)))) (node (node (node (lf 882795696851320965) (lf 3416479) (lf 8707664936990316838954) (lf 882795696851320965)) (node (lf 16040386703) (lf 918826691282436136) (lf 16040386703) (lf 16040386703)) (node (lf 131405532717199) (lf 1062965520469164052) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 1062950674377408524) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1225023080049508360) (lf 918841538581725238) (lf 8560136028093227171896) (lf 1225023080049508360)) (node (lf 101717107859607) (lf 864791188308705334) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 1062965522482430002) (lf 581655) (lf 581655)) (node (lf 8523800679) (lf 6789149498030877360148) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357582479) (lf 113262784675918) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 116554675683386) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 9002749773083725561864) (lf 2089183) (lf 2089183)) (node (lf 3326211) (lf 801734202898137130) (lf 3326211) (lf 3326211))) (node (node (lf 57727649128457) (lf 864777998195752990) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 112158508318796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960349040712) (lf 855765297221763084) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3547567) (lf 6789167521225479897124) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 878294296917508126) (lf 846774590507466800) (lf 1122313)) (node (lf 11216124835161333661736) (lf 1144006672785571880) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510223439) (lf 134154579869812) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762366017742) (lf 8707529813608332689422) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 109962102112314) (lf 7674728343549600366652) (lf 1237015)) (node (lf 3825655849) (lf 9371810780636921724982) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002143725928598) (lf 87970057125896) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007257) (lf 1044916484390125588) (lf 2007257) (lf 2007257))) (node (node (lf 417827) (lf 139651063988320) (lf 417827) (lf 417827)) (node (lf 12953575585) (lf 9371846814931498893376) (lf 12953575585) (lf 12953575585)) (node (lf 1925351) (lf 936823494652854280) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 129753110380592) (lf 3490073) (lf 3490073))) (node (node (lf 1044936279962452104) (lf 9371900839435329765406) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769540) (lf 116556554829908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 127554087092236) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440975) (lf 8707664933691781955620) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 9003074047650059616292) (lf 1204357)) (node (lf 59927477723179) (lf 7527091329569755938856) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 950373879711924232) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 846770192460890124) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 878296496611885096) (lf 1098981670956531760) (lf 11476787339)) (node (lf 4094107685) (lf 7600923344060025405484) (lf 4094107685) (lf 4094107685)) (node (lf 131955422757064) (lf 1099000915631702052) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192074449) (lf 7674701296663068655630) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080595979) (lf 927848738507571264) (lf 2080595979) (lf 2080595979)) (node (lf 68723839311931) (lf 1080963974449463350) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810635) (lf 6051198663690790535176) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 8707745989688981749780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282306727) (lf 7527046288075924013086) (lf 12282306727) (lf 12282306727)) (node (lf 125908377215173) (lf 1144019866925105216) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 8560136001704948105224) (lf 15906709733) (lf 15906709733)) (node (lf 3244331) (lf 936852087324147772) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 801734195516145706) (lf 1409392645)) (node (lf 103365704237220) (lf 864783493874843688) (lf 103365704237220) (lf 103365704237220)) (node (lf 1062970472298815690) (lf 122606285078542) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057873069) (lf 130849266073612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892837519) (lf 864785697394393132) (lf 7674674294856513683506) (lf 13892837519)) (node (lf 34638441930791) (lf 927836089560449068) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 116010825220144) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 6125057704176870785044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103364831690900) (lf 1080973874818842696) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823350956063) (lf 1144024264971190330) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 882793497022201864) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 1044925284241702948) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727649128487) (lf 900806791725006878) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 1080973870054113352) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 828740400519954444) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 1099005863165591656) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 8560118005998136262698) (lf 2617368583)) (node (lf 130853293572238) (lf 8855364989270316662824) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092566125297806) (lf 116009886548010) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 882808885621522444) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10134659219) (lf 107214598307894) (lf 8707718987882426777656) (lf 10134659219)) (node (lf 135802505322675) (lf 954863182198292534) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827033) (lf 1004406083345154104) (lf 1827033) (lf 1827033)) (node (lf 2089207) (lf 6789167512429386874900) (lf 2089207) (lf 2089207))) (node (node (lf 105014031999119) (lf 116559172075604) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356260913) (lf 131948912312378) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457348696) (lf 7674593206973476683784) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195149) (lf 882798996190953514) (lf 3195149) (lf 3195149))) (node (node (lf 92919941079177) (lf 8855337962174994251806) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 1144026463994871884) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960348811304) (lf 1062930883167813644) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342661) (lf 9002776810074652622884) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598025) (lf 107212987383838) (lf 1044932977064558640) (lf 598025)) (node (lf 7718002739) (lf 7822239236948668891180) (lf 7718002739) (lf 7718002739)) (node (lf 5436448841) (lf 116009482977316) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946225) (lf 801728704132038670) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 113262784528442) (lf 8781587031169715273788) (lf 10671546515)) (node (lf 4362543145) (lf 900819989354315830) (lf 4362543145) (lf 4362543145)) (node (lf 729173) (lf 801715503818178568) (lf 729173) (lf 729173)) (node (lf 1908921) (lf 6936777493816350752788) (lf 1908921) (lf 1908921))) (node (node (lf 1466531) (lf 139651063988348) (lf 1466531) (lf 1466531)) (node (lf 869299194305118368) (lf 8855355995265201438784) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925315) (lf 6789203534629336137736) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 846774597218435122) (lf 3440927) (lf 3440927))) (node (node (lf 10994736873683535806474) (lf 1080950780309930014) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443769480) (lf 1144030862041382996) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638012073) (lf 747687700647411724) (lf 15638012073) (lf 15638012073)) (node (lf 3391829) (lf 8560118002699601379364) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 846767993437683750) (lf 1204359)) (node (lf 59926672416805) (lf 864783491727310888) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 116009482878988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930661) (lf 1044928579017981964) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 909820593553129611) (lf 878307491728326696) (lf 1044949469739221040) (lf 909820593553129611)) (node (lf 7852204069) (lf 864785694777147436) (lf 7852204069) (lf 7852204069)) (node (lf 1728707) (lf 1044957720237375526) (lf 1728707) (lf 1728707)) (node (lf 16175177937) (lf 738678309751390228) (lf 16175177937) (lf 16175177937))) (node (node (lf 1302683) (lf 107215269396544) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 918839882200645690) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 7231790284410349322248) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902398014) (lf 8707908119275567382548) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005875314855) (lf 774706005648179230) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 9371864833728054919240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 7674701293364533772296) (lf 16443613413) (lf 16443613413)) (node (lf 3211569) (lf 936853186835775550) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 882798990016774186) (lf 4630683653)) (node (lf 129754989961380) (lf 7822320299542938452008) (lf 129754989961380) (lf 129754989961380)) (node (lf 100949364644900102929465414) (lf 950352989795991572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 882803388063301644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435940877) (lf 918828892922937388) (lf 9002857882564526833714) (lf 5435940877)) (node (lf 93696104730989123407855654) (lf 954857687324721196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 116012436029488) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566565) (lf 6789140490831622602772) (lf 8389566565) (lf 8389566565))) (node (node (lf 120958896783508) (lf 112161125564492) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216672799) (lf 1080976068271767610) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 1071944681372106760) (lf 14832804045) (lf 14832804045)) (node (lf 1974465) (lf 91270202916902) (lf 1974465) (lf 1974465))) (node (node (lf 31339370061861) (lf 1080950779504181278) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 8855365009061525962828) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1098956382188716044) (lf 16040911047) (lf 16040911047)) (node (lf 3277119) (lf 747687701318516772) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 7231970447087142141994) (lf 11208302727)) (node (lf 3288703017) (lf 8855392010868080934952) (lf 3288703017) (lf 3288703017)) (node (lf 44535523156041) (lf 122607493185586) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114734831) (lf 1071960072789655564) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 107214598537270) (lf 8781587028970692018232) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1144014369366425654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 1098994319904112696) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 8707628896098669903892) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140627843072142) (lf 116561319788628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238779568176) (lf 1144046255204073530) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 6789167505832317108232) (lf 876645) (lf 876645)) (node (lf 3440913) (lf 1098971778305130538) (lf 3440913) (lf 3440913))) (node (node (lf 128105521160357) (lf 918821191845249054) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 9371900865823608832078) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404841) (lf 93469226123276) (lf 132506789404841) (lf 132506789404841)) (node (lf 3539273) (lf 936838887815643172) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110512261111941) (lf 918841536971112478) (lf 855785088431358000) (lf 110512261111941)) (node (lf 1089971177395601554) (lf 9371765739143089799212) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192777) (lf 1004400584444756004) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 6789140487533087719438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159239) (lf 6442999866) (lf 8781713131959281877052) (lf 12282159239)) (node (lf 12953526441) (lf 8855355989767643299894) (lf 12953526441) (lf 12953526441)) (node (lf 14564368585) (lf 936823494652559368) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 9002812830075578630164) (lf 2056315) (lf 2056315))) (node (node (lf 125905692598437) (lf 7084306415907579953182) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 927847082797678656) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 9002812823478508863496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 1062947379332612146) (lf 3178789) (lf 3178789))) (node (node (lf 15772000427) (lf 774711498777133096) (lf 15772000427) (lf 15772000427)) (node (lf 99740291179273090748661770) (lf 1144046255204171888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255283307) (lf 828752495148040204) (lf 8255283307) (lf 8255283307)) (node (lf 3424599) (lf 7674692301558441803812) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3195245) (lf 6789203551122010554406) (lf 1335435)) (node (lf 33538124849165) (lf 954855485616898088) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 14160363532) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792429645) (lf 97859890708492) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 92369916264488) (lf 1062977062656868400) (lf 1171471)) (node (lf 7852236821) (lf 900814491796176940) (lf 7852236821) (lf 7852236821)) (node (lf 64327135043605) (lf 950360687853895722) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 828750302298963988) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579275) (lf 107215269625920) (lf 10671579275) (lf 10671579275)) (node (lf 12953559213) (lf 1080969471201902650) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 738678308946083848) (lf 1728667) (lf 1728667)) (node (lf 17114816759) (lf 765702107344224292) (lf 17114816759) (lf 17114816759))) (node (node (lf 8486322021408760414342) (lf 7379517371482252951582) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 927851482723237960) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 8781587002582412951560) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 1062957274937262148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 1071950177184907306) (lf 13221568645)) (node (lf 12819193999) (lf 9371846801737359360040) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644899552838074382) (lf 950367283447365652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080994218401956012) (lf 1098976173398310924) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3288440841) (lf 107214597996598) (lf 9003074055346641010738) (lf 3288440841)) (node (lf 101717107957911) (lf 1144008871808598060) (lf 101717107957911) (lf 101717107957911)) (node (lf 729111) (lf 950360688390766642) (lf 729111) (lf 729111)) (node (lf 134706416615636) (lf 7674584206371291693076) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10551960982613777399830) (lf 1144026468625399884) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 113256140750906) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 6567779555349635563528) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 882796797167697958) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999397) (lf 7527136360068471586846) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 8855392030659290234956) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 81367081844748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440961) (lf 8560036937906308562980) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 107212987195422) (lf 8781496949281563050026) (lf 13355835527)) (node (lf 4362477609) (lf 92367299018792) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 116011631378500) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 1098992666072973324) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 696341) (lf 105564055535674) (lf 7231979464182001549372) (lf 696341)) (node (lf 1515577) (lf 7822284278442500816950) (lf 1515577) (lf 1515577)) (node (lf 2023647) (lf 1098994321514725456) (lf 2023647) (lf 2023647)) (node (lf 2023669) (lf 846758097833033748) (lf 2023669) (lf 2023669))) (node (node (lf 1335331) (lf 131954482479200) (lf 1335331) (lf 1335331)) (node (lf 1441187618913452080) (lf 7822320312737077985344) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925349) (lf 801715503818473480) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 104464342564912) (lf 3375385) (lf 3375385))) (node (node (lf 1044936279962468516) (lf 927828391100006430) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 1080977168588996686) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 103364830920716) (lf 16175145189) (lf 16175145189)) (node (lf 3440973) (lf 6789203550022498926628) (lf 3440973) (lf 3440973)))) (node (node (node (lf 900812293645844612) (lf 107212987695134) (lf 1062950674377408560) (lf 900812293645844612)) (node (lf 3825623061) (lf 927836086473277484) (lf 3825623061) (lf 3825623061)) (node (lf 114912858317001) (lf 1004406082002976804) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510992464) (lf 846754799298150414) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1261038683465875464) (lf 10939760698) (lf 9002947964452679057476) (lf 1261038683465875464)) (node (lf 33539064487979) (lf 927841587118587958) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 720654014831771656) (lf 1007709) (lf 1007709)) (node (lf 17114816755) (lf 8707691946493453205524) (lf 17114816755) (lf 17114816755))) (node (node (lf 1026915284316102818) (lf 756691605259616286) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 46734412161093) (lf 8855392024062220468288) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 7674674271766769500168) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 882806692772347960) (lf 3326245) (lf 3326245))) (node (node (lf 26941055131685) (lf 7600833269868454576168) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 1004393985495842824) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 1044925280483049484) (lf 16846266603) (lf 16846266603)) (node (lf 3375457) (lf 7674701308757696561188) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8781587017975575740452) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 9371720700947792756776) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 950360685572194312) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 93461709930508) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 1144003926154002462) (lf 1044938474622779440) (lf 2885787659)) (node (lf 3422855189) (lf 1144008871808286764) (lf 3422855189) (lf 3422855189)) (node (lf 114912791199944) (lf 1062965521542905892) (lf 114912791199944) (lf 114912791199944)) (node (lf 16175194349) (lf 7674674275065304383502) (lf 16175194349) (lf 16175194349))) (node (node (lf 1261056277933621256) (lf 900827140743299136) (lf 9003074071839315427408) (lf 1261056277933621256)) (node (lf 1548349) (lf 1080963973644025910) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 7010402333927667777544) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347516) (lf 7674701299961603538964) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10846928731713944436742) (lf 774706001218994206) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747322053) (lf 1144019866924875840) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 7010609499510527197192) (lf 7852564549) (lf 7852564549)) (node (lf 3424553) (lf 1098979474886524984) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409359877) (lf 3211631) (lf 8707709970787567370278) (lf 1409359877)) (node (lf 130303739125925) (lf 7379562412976084877352) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 116011093688332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824868412175078228012) (lf 114354578391052) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671480967) (lf 94568939208748) (lf 6936804531906789441586) (lf 10671480967)) (node (lf 1499191) (lf 9371864818334892130348) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 1062965521945559082) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846348531) (lf 1062937482922655764) (lf 16846348531) (lf 16846348531))) (node (node (lf 14832378005) (lf 954873085252239432) (lf 14832378005) (lf 14832378005)) (node (lf 69823350956091) (lf 109957605818426) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 828750301493657608) (lf 1810525) (lf 1810525)) (node (lf 17114718399) (lf 855774099891798052) (lf 17114718399) (lf 17114718399))) (node (node (lf 57727112241189) (lf 819742001921966110) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 1080973869248675912) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 765690004797243404) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 1098992669026058320) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3441021) (lf 9002812842170206535722) (lf 1105927)) (node (lf 16040583311) (lf 9371864816135868874792) (lf 16040583311) (lf 16040583311)) (node (lf 131405532684431) (lf 90170691575844) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438324303) (lf 1071957873766367244) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1225023082331226124) (lf 927848737836482614) (lf 8707709980683172020280) (lf 1225023082331226124)) (node (lf 135802102669479) (lf 900819985864540214) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 1062972119552196658) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 7674593213570546450452) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014166282391) (lf 113262784905294) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019871287656606) (lf 1080980466318344250) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826975) (lf 747672308155727880) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 828755800662409258) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999369) (lf 9371810767442782191646) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 1144026463994642508) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960349040680) (lf 882786895388639244) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195205) (lf 6936741473815424745508) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 819744752982736926) (lf 855781789896425520) (lf 73735)) (node (lf 1466419) (lf 819749694074175532) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 134155385176180) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 8781316789903305113614) (lf 1974385) (lf 1974385))) (node (node (lf 253975) (lf 109955995164730) (lf 8560172059089269456956) (lf 253975)) (node (lf 4362543145) (lf 7527172402059630149686) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 747672307484426248) (lf 1777753) (lf 1777753)) (node (lf 2007225) (lf 1062930883168043028) (lf 2007225) (lf 2007225))) (node (node (lf 1351843) (lf 131954482577520) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 7600977398250670227520) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 1044909887320358920) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 130852622024752) (lf 3522841) (lf 3522841))) (node (node (lf 1400875) (lf 1080950779504492574) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 1144030862041153620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145161) (lf 129753110380556) (lf 16175145161) (lf 16175145161)) (node (lf 3457359) (lf 9002812838871671652388) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 765703199339659302) (lf 1335429)) (node (lf 59926403964941) (lf 819747497601056808) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 1004417075240370184) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 855777391849848844) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 92369915953192) (lf 936853181466918960) (lf 13624270987)) (node (lf 4094107669) (lf 7822284272944942678060) (lf 4094107669) (lf 4094107669)) (node (lf 696403) (lf 950352991003951142) (lf 696403) (lf 696403)) (node (lf 16175194321) (lf 8781532962685419290638) (lf 16175194321) (lf 16175194321))) (node (node (lf 3959676955) (lf 954868685058244672) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 9372026953419035902006) (lf 4094124077) (lf 4094124077)) (node (lf 2056413) (lf 6272559592575707807752) (lf 2056413) (lf 2056413)) (node (lf 14020088509751603462204) (lf 9002893894868871446548) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11342766215) (lf 7822194193255813709854) (lf 11342766215) (lf 11342766215)) (node (lf 117111478853765) (lf 7600977402648716738632) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 8707709954294892953608) (lf 16443580645) (lf 16443580645)) (node (lf 3260715) (lf 1044938478381236284) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 828755793683021866) (lf 2483134469)) (node (lf 129753983303844) (lf 8855301938875533361192) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062970472097464516) (lf 1071972719321268238) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307900154029) (lf 134148203610124) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927828394254614662) (lf 864785690951942188) (lf 8707691962986127622194) (lf 927828394254614662)) (node (lf 34638307680295) (lf 9371873825534146887724) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 122607894986800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 6272631656766815633428) (lf 2007157) (lf 2007157))) (node (node (lf 120957017735316) (lf 109964250021960) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638576148511) (lf 927853678659469370) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 936836692550746120) (lf 6241820749) (lf 6241820749)) (node (lf 2089201) (lf 1062939682751217700) (lf 2089201) (lf 2089201))) (node (node (lf 31338833174537) (lf 918821190502924318) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 9372026963314640552008) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 846754799297871884) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 1071986464424575084) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617434119) (lf 3359103) (lf 8707691958588081111082) (lf 2617434119)) (node (lf 130854635782286) (lf 927833890537193512) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092566125265038) (lf 122606956314666) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 936852081955274764) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 1080963977066709046) (lf 9002893914660080746552) (lf 12013707411)) (node (lf 100617327796375) (lf 100062001053750) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777863) (lf 1044957721445335096) (lf 1777863) (lf 1777863)) (node (lf 2023655) (lf 6936741465019331723284) (lf 2023655) (lf 2023655))) (node (node (lf 8191075032088930599054) (lf 116554675683395) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356228145) (lf 8322285626) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 8560036922513145774088) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244301) (lf 936842191719497770) (lf 3244301) (lf 3244301))) (node (node (lf 128104447402149) (lf 900806795214782494) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 954876377143345230) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960214593576) (lf 1098959680723648524) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375433) (lf 801730896981262372) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4899282953) (lf 864780749256523806) (lf 1062947375842476080) (lf 4899282953)) (node (lf 133602945163411) (lf 819749696624312364) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192781) (lf 122606552743972) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 846764700405825550) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159251) (lf 116561319460922) (lf 9002947960054632546364) (lf 12282159251)) (node (lf 106115288719529) (lf 9371846809433940754486) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288969) (lf 828737101985054728) (lf 6510288969) (lf 6510288969)) (node (lf 1777849) (lf 7010564470111323176980) (lf 1777849) (lf 1777849))) (node (node (lf 1351717) (lf 6346436652957855711262) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 918839885421969472) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 6936777487219280986120) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 855781796473192498) (lf 3473695) (lf 3473695))) (node (node (lf 90068884532266470469812234) (lf 9372026940224896368670) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443753096) (lf 131949717749856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 765702099425329164) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424597) (lf 8707691955289546227748) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 936839987327270950) (lf 1335431)) (node (lf 33538393350157) (lf 900812289283145768) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 122606552645644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930637) (lf 1062942977795899404) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167489035) (lf 918841537642201128) (lf 1062963868517138480) (lf 5167489035)) (node (lf 7852204053) (lf 9371810775139363586092) (lf 7852204053) (lf 7852204053)) (node (lf 1990867) (lf 116009885630506) (lf 1990867) (lf 1990867)) (node (lf 16175145169) (lf 765699907515662356) (lf 16175145169) (lf 16175145169))) (node (node (lf 1269907) (lf 1080969474624847936) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 927847081589604410) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 7674512142180183867400) (lf 1826971) (lf 1826971)) (node (lf 14093884496544365527102) (lf 8781695095570539806740) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282290311) (lf 9371720695450234617886) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 7822347338732888768584) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 7674728314962298044424) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 1044939577892864062) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 936842186350526506) (lf 4630814725)) (node (lf 12819194023) (lf 900812290893873192) (lf 12819194023) (lf 12819194023)) (node (lf 100948774286038799349235726) (lf 116008409235476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152652) (lf 936846584397053964) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3288457225) (lf 94568939749420) (lf 9002866889763781591090) (lf 3288457225)) (node (lf 93696104730989123407855638) (lf 9371900847131911159852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729171) (lf 122609505796144) (lf 729171) (lf 729171)) (node (lf 8389566549) (lf 6936714443421567451156) (lf 8389566549) (lf 8389566549))) (node (node (lf 120958896832660) (lf 112163273048140) (lf 120958896832660) (lf 120958896832660)) (node (lf 11732696719620923932726) (lf 112158508154938) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1810645) (lf 1098966279136378888) (lf 1810645) (lf 1810645)) (node (lf 17047617728) (lf 801732003874881574) (lf 17047617728) (lf 17047617728))) (node (node (lf 26940786647049) (lf 86869740568606) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 927853681746493516) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 87970862497804) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 6567788577942053109796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 7674692304856976687146) (lf 13355786375)) (node (lf 4362477613) (lf 954855488301465640) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 122607895838776) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 1098981670956531724) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 1144014371850010678) (lf 9002947957855609290808) (lf 1220629)) (node (lf 9076626847213796245654) (lf 7379562420672666271798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023635) (lf 950373883201585212) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 9002776801278559600660) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140077751713934) (lf 1144030864524427348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 139646433460282) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 6936741458422261956616) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 97867272699952) (lf 3457297) (lf 3457297))) (node (node (lf 128104447385737) (lf 8855355976573503766558) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 1080977167783559246) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 10737811468) (lf 15638257865) (lf 15638257865)) (node (lf 3244363) (lf 1044925280483147812) (lf 3244363) (lf 3244363)))) (node (node (node (lf 92368171745412) (lf 927848736225869854) (lf 882806686598234160) (lf 92368171745412)) (node (lf 133052920774802) (lf 864785690750566444) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510223433) (lf 950360687451242532) (lf 6510223433) (lf 6510223433)) (node (lf 62129722695729) (lf 9002749776382260445198) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 819742003734659206) (lf 13087014970) (lf 9003074060844199149628) (lf 819742003734659206)) (node (lf 105565532897448) (lf 918834387863830582) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777877) (lf 1044909887320064008) (lf 1777877) (lf 1777877)) (node (lf 8523849851) (lf 6936804515414115024916) (lf 8523849851) (lf 8523849851))) (node (node (lf 125905424130181) (lf 7379454321087469649950) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 8855365002464456196160) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 6936804508817045258248) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 1098976176351641650) (lf 3195173) (lf 3195173))) (node (node (lf 129204227498123) (lf 7084324435803647606824) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893214411) (lf 1004384089891045384) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 846766893925957644) (lf 7315742763) (lf 7315742763)) (node (lf 3359067) (lf 8560136017098110894116) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597579) (lf 3244397) (lf 6936804525309719674918) (lf 1597579)) (node (lf 59927477723173) (lf 92365419659304) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871749) (lf 14965669900) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 101158828245004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5301854223) (lf 1080971124227833896) (lf 1071984262045827120) (lf 5301854223)) (node (lf 7852040213) (lf 9371846803936382615596) (lf 7852040213) (lf 7852040213)) (node (lf 102762974726248130400632900) (lf 950362886877184042) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395719213236274) (lf 846764700808478740) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10805797013) (lf 1144019869408149568) (lf 10805797013) (lf 10805797013)) (node (lf 12886450348) (lf 105561438289978) (lf 12886450348) (lf 12886450348)) (node (lf 2056395) (lf 747685508200841224) (lf 2056395) (lf 2056395)) (node (lf 17114816751) (lf 90170691289124) (lf 17114816751) (lf 17114816751))) (node (node (lf 1384489) (lf 7527091324072197799966) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 9371873840927309676616) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 9002947931467330224136) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 1098986071956291652) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 1098971775351783466) (lf 11074183301)) (node (lf 16040583339) (lf 7822338313941447966760) (lf 16040583339) (lf 16040583339)) (node (lf 114912858267791) (lf 1004410478975811604) (lf 114912858267791) (lf 114912858267791)) (node (lf 1067481769849749676) (lf 846777889042399244) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435924489) (lf 864791194952532022) (lf 7010609525898806263864) (lf 5435924489)) (node (lf 135802102669491) (lf 1080958476891324460) (lf 135802102669491) (lf 135802102669491)) (node (lf 680007) (lf 950362887414054962) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 8707601874500905631764) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 954876376337989667) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 1080977167783411770) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 6936714436824497684488) (lf 1040479) (lf 1040479)) (node (lf 3227907) (lf 936839992696242214) (lf 3227907) (lf 3227907))) (node (node (lf 57727112224777) (lf 7822284265248361283614) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 954875279510765644) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 801722100888010764) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 9002758795676143108132) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 107214597963811) (lf 9002857878166480322602) (lf 11208417415)) (node (lf 62126769446953) (lf 1144006672785342504) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 116012436684880) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 1099008059235991564) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408787) (lf 105557613084730) (lf 7674701321951836094524) (lf 14295408787)) (node (lf 4362543159) (lf 864791190456238134) (lf 4362543159) (lf 4362543159)) (node (lf 2023623) (lf 1099008065611399276) (lf 2023623) (lf 2023623)) (node (lf 2023657) (lf 855765297221992468) (lf 2023657) (lf 2023657))) (node (node (lf 303139) (lf 10939760736) (lf 303139) (lf 303139)) (node (lf 106115691421881) (lf 900825485033406528) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990885) (lf 828737101985349640) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 107762877497392) (lf 3408153) (lf 3408153))) (node (node (lf 1044928033423917192) (lf 954849988864278558) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668971721) (lf 9372026966613175435342) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388457) (lf 104464342564876) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490125) (lf 6936777502612443775012) (lf 3490125) (lf 3490125)))) (node (node (node (lf 109962438189190) (lf 1080953531370700830) (lf 1098979471933243440) (lf 109962438189190)) (node (lf 7852204083) (lf 954857684640153644) (lf 7852204083) (lf 7852204083)) (node (lf 132505178595533) (lf 950373881590972452) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 936826793187737614) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1261056275651919880) (lf 13087244346) (lf 8707908152260916215888) (lf 1261056275651919880)) (node (lf 34638576115755) (lf 954863183003811894) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 6272532570977943535624) (lf 761883) (lf 761883)) (node (lf 17114816747) (lf 9002839851673342902292) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412490009117514285188) (lf 8855193846986918133790) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904130) (lf 954868682440998976) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 8560117987306438590472) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 936849888300892216) (lf 3162407) (lf 3162407))) (node (node (lf 33538393350187) (lf 7822194198753371848744) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893197963) (lf 950352988990685192) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 1062939679260966924) (lf 15906726091) (lf 15906726091)) (node (lf 3408225) (lf 9002866882067200196644) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p36390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c0268d0883d746840ea8d99039635342d391631ae2067c6ac91c1234a09ac3c5873d0f02062c002869d1b3615e40f5469d839635340ea8d990b4e067c0bb8d59234a1e2c39e87810316001400180010f1a1d0440687890e761d2c8b18d71238209ac0b98175234208ac6c58cf505060a1468b8d9f0d3a365c8a4840501351a763a5857d0ab217c42fc8d9d0d0e026c202863682ef46840ea8d99039635342d391631ae2067c6b281670d3a002c0068025008605dc01f8cf51b2e345c1b8857d232235648d491a322d209ac3c68405081a1d046cd880d0ab217c431f5191a32222d28ecc189236746cc3bf48b59b2e33d46cd842b081a22d234ed1a103aa36640e58d4d0b4e458c6b88167030615dc2cc859f0b3a366c6cb8d9f06e21a740f5916b1ab1469e3cb81890f071d043c1516b82ce060c2cf8d970b32366c6b28cf5085610348b5864083d707ac2fb8791102315643a38810a34335948d391a11ab1469e0fd816723ae469c0c1855d03f1469e8b18d71007e345c14591a6a3af07ec6b281670016060c8eaccf50b32086c6cd51bf82ce09f413f8d17237e367a8e9c405081a45246cb51d182ce09e413e827f1b16345c6cf8225237f00fc2ce8182888f0ddc02e84470b6a0eca8b1c16722c6345c01f80cf237e473e0c191cd8abe09da0f5c5f703d5472e31b91c98bfa17fc29251c78cee1b8c6cc51a5a34a35928dfd1bf1ab207ec8b18d17019e059c8b782711b3e0a9c8e08d7d0522362c1158cf51b36021c2fb81ef008f1e243c5873b0e7a1e4c3c08d7d019e059c13b86ab0ae209c401f819f1aca011c8e2c1cf059236646ca8677069e0992023c2a7181a303c6a68187008e01340118d09011e022c8e1c12b0a4947068d48d58a37f458c68b80cf1aca059c11282271b16366c8b782711b3e0a443818d7d05de0ae46ca834d163d46f63bf883d0f2546e607a82d8a2c7458c6ac91b7044a362c147829d1afa46e46cf51bb84ca1e5c3a088170b8d46e6352816705e609ca8dbc167236e15742af8277003607e28dbc1670306002c00682770ad607e28d6ccf5001635940b3821b2322366a8b1cd6522c646861008cf4a2c7468415391ad235e367c14b8d7d03aa36640e58d4d033e35948db85990b3e458c6cd8d97081a33d28dbc5a702ce060c0068025008609d467a8d970ad645a4202840d0c7e366a8d7c1670b3a1a940c1800d04e946b60cf8d6503f646b46be81cb03aa35346cc85a7235e366c2fb85790cee07ac8dac78923671cec8d8c8130b8d46be1158d8b053a469e3738d9ea343067c6b291a1235a469c6be51ad83f6067c6b2828f052e362c6cf822b19ea366c04385f703de1e2439d8813103646ac0e78d990af219dc3118405081a365c8ca83b50b9946ae16e86e303c546868d48d7d052e46846cf51a9833e35948d3c1cb03aa35346cc85a703121e0439e878b234b33d48d1c087040207a28d0c19f1aca059c2ce86a5030600340088025008609d467a8d97010e08040f487890f161cec39e8781233e06346a6519f8312168c2d491670aea367420685fb1b3546763c0919b907e1e2a8ccc1670305465e8c4874aa32b0dd4021859f0731464e1ba80430b3e0e6a8c8c60103f1463e27b84b2a31b05840c4518b82ce164c0be5189907a1e228c3c6010c75461636882d709a61bca218c4d305b110ae218850d085520868a181348c4f189c3a8c09b10421fec3a8518389ea460629b84b0a2ff07bc8bec7890e76459a8bdc74f10721f228bcc16702f545de0b380430b3e05fa8bac81f0ef320e43bc48b5916a09f41438d7d1a82060c0be8d6503aa072c4598d98a2e7182c04981f8a2e3033c8b7c6a504ed45b62ce86a504ee00340c1516b8b7e22d40c185991b36090433b8699154522ce6a685bf035a27ec2d388b3116a0034012817719ea19048b48d59048236743388aa30d32180431f5169810e459c39d877f0f1206240f482a704d209c46b851678e96026a8b2c741101a15628b1c5770b32366c2fb867703d645863118789107a206a8afc27104e600342af81828c8333d40598d088c7b18f42ae8640a2b321443b44b8fa2b22e3c5c9845b17352e3e2398467171d45760b6915b822e09da8acc47908da11845da51578096169c0c5515582da450c01180cf025d454e26684cb1a87046404985248fa720cc3e94d1b835a06846a14d0d9a1a346c1438d449a1b0a2c1448d0ca2a304540a7514f8a8644d28a6c3d9079613928a5d14b0cf619e486c514ba0f619d483e43efa24e055c08ec11d00450fa61f784cf07d145261ba84ab0b360e728a3c1670b3e060a8a2c6050c0614928a1c1170232008a8a0c7ff0b9f21143f645cd8b9e154c2e6513f823a025289ec8450ffd10461f98410a2770ffc22851398a8a139438e85248e53151427287290a49130626384c10e2944de2a183a707ee11f42255135874e113a213c3f7084d34966938d1f05563492899c6ab04ed44c66a38d5f0362359a897c76910a21d72896c7150ee2201c42c512b8db615d2894c09103f1449e076811b02ad44960ba85e503b9448e16f832304d20ada890c0e901ba040a88fc26906120a8a88ec53b09d214a42a6511b822a054288cc0eb0279445e29d847b09e2154288ac52b0a7611c4889c4f10a9144462b7855d221f00fc0c1510d819e09d2885c15f02e1) (ReplayFast.packedGroup 6 0x6246b8804705023502310c1891ae2011c6a082870c4120a62ca863e8f6b0244292478f8f6a20a43c74189831236666be8d17808e35041468d8b1a5e011c6a082931a2d35662b586389a2f049468b4d4d82da45c2684c05909c933d63688c0f89f217b43794c0d81c61f2e29b81328f130dc420683848eff1fec3e546f185360a7c6c586219a2e049469745898cd218822c0c3ab004506266b280471a8206240d08d4d033e0aec0b681b91b3216c40ce805f00c200546068c0f0de209d20c4c1890576443a0c4cd65008e35040af8189107a1dd43c4877f008e35042c485811b3d1e260238d41042633d22c0c0471a8215fc2c0477f82e200bc67a41899a9a35940c4910e8c4317cc31041898f121dfc0238d4102be0a9c0c481870aae16a4001804d1b3a34248a481ed1ab145260238d4103fa35661208d58a21f05b413880471a82033c68b816d04e61a9414f8d9e9b2f199c31b4189808e35040af82a7057635340d08188954713d427246f18d521bc427248b580c20672459c0412291205e41c8816904717ec31c480d8d0e18e23a6c83f0e991ce639c80068f17166431c47678b4a1d2e33885c68e9320e440f474186e2161c24e83848e7b059c887473b884a107c2924641820a15de3a487668aa7147c216418182ce164c0c0439d8b320d7e0b3818084d7017427241ef86ea0e720f5c06109c9060e2d585ee82fb17dc0b1826a82ef16740b2c16702f9011e0b3816502ee011c0c181fb03de0604006835f1b3e07ac8b78227045635c46ac82fd1b150d7e023816703de060401f8d1719ea00940c181fb0d3a365c0b2829d1b1608941158d591b36154c043840d22fa07b20f7ccf5030607ec023859903de35646b285931b32366c33b85530aee1a746cb816504d7021c206878a8307011c6b2816702fa16646cd87410c81011e0b38047030635f48df8d7104da367c14b826a84db059c8b64183808e05940bb816704da16740c1800d007e45bc68b8d710506362c39d8d5905fe36541af831e8e77059c2ce8183001a45bc6b8803f1a2e33d4021800b1aca07e43008d9b043622d2136c1d51b32011c0b2817702ce367c1368d710e7a362c39d829d1ab21d2c68b426d83aa36642bd81cb1a9a169c023819f02ca05dc0b3826d04d20a2c68b803f030616642cf8d9b1b2e0dc43a58d590bee06242ac8781107e202a3a5d111007e059c0fc91d722d51cf6023873d008e0bbc18f473d82ce457a023c19f02ca05dc6b2816703f6208c6ac873d1ae2011c6be81cb03aa35346cc85a70e76362c1158cf51b36021c2fb85790cee46d40f6473b85f6365415c827304e21a940678d9f053a345a023c73d1ae2059c0238d9b04562032023c2dd0e7a35c44118d5903f605942fb874b1b1633d4043873b1b3e0a5c68b804703d91cee4118d5903f61cf46b88cf5010e17dc0cf81651aca059c352827303da1e2439d8793238a46aa39ec8231ab207ec0b2817704d20bf46c5822b19ea366c04385f7116635f413f8d9f04fa345c0b281fb104605dc1348d5905fa362c67a80870456366c2fb82ff1b2a05cc6b291d30e7a073c6cc85790cee1e2e311881b0e761e240f6473d9ab217dc0cf8d4d03da1e2c39e87810312061c2d4804d1b3a091c68448b39ab2067c0e581d51a9a36642d38189233a07b2411c17303f6067c0b281771aca089c1128d9b1b1633d4188874b1ae20a0c8e8828504d2345c6be8d9f039607548e98d4d1b32169c0c485790cee1e1431487478e8e208a3a5c16502ee0c240cf8d6502ce22cc0678d17053a0a3c6cf8d7d0d4a072c0ea82731a9a3664153874a916705940bb8309033e35940b3916f04e2367c15382911afa072c0ea8d4d1b321d2e2d38677234e09920bdc83d0efd05960b3816102c605946a68d591ae205ec0e58d7d0e960894406cd8b051e0a4468b91711b3d1d2e0b28d7102c646dc6ac426b9a2e00fc06791ce82f7058c6ac816702f607bc2cc822702f905ee0b18d5902ce07ec8d6817a83df07ac320826b1b3d05de6b2816702ee07bc0fd91d502f91d0610d8cf483df05dc34e8d971aca059c0f7859902fa06041158227001a0044012803f1b1633d46ac8d17010e0a7414782831b3e35f46b886a504ea0a9c15d91a51a9a1e243c5873b0e7a1e048cf81ad0b031ba46cc41ef82ee1a746cb81671b3607ac6cf85530c8209ac6ac81ef0302009467a8087081a45fa0f7c17703d6367c320826b1ab2154c6cd85810d3a365c6b285931b3219dc67a8087081a45840f7469d82ce010c2cf81808c83366c6b2816722ee05f40bd8d970b26366467a842b0cee103455186411166091434c45539b3635942f985f71b3a3564120864084d7059c1128d8b050a0a746b88d17007e033c8e6818083d7366c0b3859d02fa06040068025008600fc67a8d971a2e07ac13585f71ab208946c5828322de35c20f5c1eb1b3509ae6cd8583081a0dc4311881f0e821f2406e838482ef35940cf91631ae205dc6be827904fa09fc8e891bf1b16345c6cf8d5903f605cc11591a519ea366c3c4878b0bee1cec39e879310361e048e981eb04ca188c16f85530af206246cc81cf1a9907ae8e38d6482ef458c6b8817703d6089c6b281d51b32366c33b8579039635342d3819f23b235940ea8d991b3619dc2bc81cb1a9a169c0cf82af1b2a46c439d877f047a)) (q (ReplayFast.packedGroup 6 0x1492402c807100a445a169c53b0a5a1bdc4f942d185a2138c169512da25a04f28c1c30d06ad460609e916306b51e9608787a4940f124c8c147a5856e0c143d287af908a1eba502c48f06fa127a3d1c8510f451b5e36986d70ae9280e8f5835a9403124c8c049ff8a0a476a4fdc2811e451f0e3e287c293f3201418691e893ef215c3f3c8330fcd27d603681048ca7194c1d383f7089127ce38a91e50a99139e2738a0092df01b43f6c0dd01fd139e4fd8a07140a1bdc296921b0ffa2144273896f0fda27d2445c29701fd20d629c81328fdb0ccc087919089cf139c502852d24361ff4428884f13f6281c37b8159247627cc19dc1150675152627784750a91139e4fd8a070a7e27dc41a84f713fe2814273896f065a1adc3f644e7940a20d427b89ff223a20243e2875b09f227e426984cd13ee045423b806d09ce0c840ab809d01920d3c44544e7906a13e44fc806d08ee27ec5038a050dee13dc4ff911d100220ec3b087d10ffe211442187fd10a2213c29484e713ee14fc260871501fe130c1e0849d240122361748356906b27dc4fd8a07111a476491789f30da21bcc41a896f065a281439b86f70a5a179c4fc84ef23e6043c4fa48358b7e20d450186970bce27e403f89fd88ee01b46ce4835a45e27cc07981150a8e27dc4fd8a0704c6445c23d8805100e20d4340864513fa0cfc904522fa45e27da920c06d1a4548fe0508022a47b01b407f523b8a7e1b1c38a833113e9482605681568ed31ee43e08851100e1da44029209027947568ea80e7101204f43b9c7c50ee548e67bc8f93052a3c92446c9fb140e14fc44682f113e61b1c500836b0e6a0d8c5018a050dee14b490d87fd10a2213c8ed871312de19142a3811502a602b44fe47a790761e9a91bc101246b2004919c83b0ec148c636786cb0ae922364fb89fb140e22344b7832d05ba281437b831706ae1ee43e08851100e464440284ff24362802446c9f705ba280491789f301e62814445c9fb140e04542a391d91116223437b852d062e486c3ff8805108a201c42187c10e120d5c35b832113fe055c24984f70a6e12c407080a1014e037c011522f940a27ec50386f70a5a47848f2921aa2d345a409e51e9a3d20d5a916c84510861c2a915c7b90f8221444038769100a04f427f854ca3a30cac8e891e0a2c3458442749fb93f61cc44fb52298ca61122913c0e9065e489a8fbd1f70ed1489e278853b021e44bc09e52258dfe1bf42ba5223892e1bf4356518f8926463a910c4930a6a12c290fc6b7234d487624984b0895b0e1c256521b8a76475290cc3f70851153e296853b0f721ff442083590a9e19e438552178b1a18e290acf7b06a23d72909c6170e1d484624984aca41b201c4025207819e09c2897d12f020147c607391b693f748344b786cd0a8a47643978a051406280429682630a7611ec2a788051012201c3e287c1106a1d6c90389fb0e5a190c34085bf23e21bcc16e831706b947c626984f913f201b4064809d022a055a4fdd20d12de28143978a0304c6280423d853b0a5a153c40288070f82481c3ff884510861b342a291d911162234287851b0dea147c29186ff0dfa27d4186835d23e21c2c16e83230c1e185c4f989fb01e60b640ab8197015a484427c848b0859484636686f3227216c42ba85e10765481e1909206810303c41d584e480ff01fc0048080a41f11dc889520d81ce27d4502830d064a46dc3b488510f7247c639791f106b1482e171835aa41312f42a6520793ea0c341ac52058d721aec901c65b0cbe15d28ecca0123b214b450251d989e214ec2a687ff108a210c8ec8a04a38f123c8e351d98d5e47644fb9201a3fa27d28ecd1d90e62281a8dac529091e039c2788541236947fe7bc834f1eb547f637c830d0e1147ee13490b2a35b0c5c8d651d9a3b228128fcc2e1056d47ce29f91f2a3ef21443fe51918a7e464219dc547067603cc0a851f586221c228f9c54d0ffa21448c8c769109e46428d2c53f234947664fa83110df614fc35791d9140147c61318a028fdb0ba43f651a189da123c8d047ab8f8a1eaa8f7d11d23db0d5c8f5c80523d3201c3e051e7862e457a3f6c48f09da039c06e81010eba1d7c42888450ed21fb409e84ff094547963fe91e390a2213a8f0c53f0d8e0cac38a51df8dce0db28eec105051e03fa8edc53f0d8e0cd438a51d98a5a1c2442188450ffe47528ebc4ff0e114756278854ca3a71c548e8c84f10a21ee41ab51a58a5a457c8d28843097621143ff854ca39f043c37c854101d609a419783050f5e21143b5813ca39b0d2418f51c781ba128a8e2c3a707d9470689e8708a37f211442151a789da123c29491a6a36f1504192810f027946d625187ed108a1dac3af87ff027603fc05c854aa34f03748d342a384d20a8a8d8c7f1100e212c38451ad8e1244f488e51ab84d20c123f7c83b0fdd46a624784e9234f128c8a0911ca34b14fc37b915f0e2a468e421884510a546862518101233f1fb4422875ea32304f42638714a27b44f4421517f813e03228bec4930d7645142ba517185be0d5a8b6c6af0e111dc64038770a2d70194064516986ae458e3b4916190a21ee28afc6f70e1105c601b8170a2b713d429b84aea29314d41c384ae8b7316ec2dc84e4916b05a42dd88b4a21f15ac2b7915a8ecb201c3b24d9d9b3a18863108d8a9b3b) (q (ReplayFast.packedGroup 6 0x4ac62a591410945035607680d48e8713c429480dd0a9648d43e445598e861562957c59107314ab68cf80fea557063416c51b9832646e2954c18d03c54a9e9538104a28f010c8a352a7a46620041c052a5a2b24a8e3fe8380a5430fcc21a529f8b7e079294ec4df0de54a6e379837b0b7e0efa3e4c10705ba0bcc3e452998a021c2a94bd211252b01041cc5293a3320792947c387241d49c60c682d0a4571074292520f8bda0fa28d6c52b2486200491987ff237e1f6c2788617081e1404382870b053a0a4408051a986f644828bec42901be0fec01151578da21bca890c0dd0941447e1d383e49a370b949434851873e130c1d08713151a190c2274845807200f4257483f81ea20f602b84e487230e44908483b915a22c438b871306421b1c1f780f314d120e60778022906f14d41c384ad085610a42ca83f90c711f6622c8617081e10d43f087d890671ae48be453d8a7a4a3a415c52d2359209629d922a8ed314ec3b443ef8a8e0fba40ec529235105f6107817c90330b7c88f480f89da4482405c29d24e11f4e24087d2900f14ec90741718b1605c2040c547010116262bc85888f13160c3c447158356346a2a8c1b322ad04fe2a0813e830f05840c343818a7615420c5c161031507b60b181ec83d3058c0f441f182c607c21b8c37107010e0e1b8838286ff0dc41bf438586e20e1221bc53d086d128e24784a2893f123c24f453f8a7e1c5209dc541027505062a081408e2f14fc38b47138a7e1c4a38dc53f0e3510f629e843c887714f421d44358a7a10d221cc53d08711d6640387588e7f20e439f47d7907e1f5a3e3c83f0f8d1dde41f87768ff320fc40e475790661d5a34fc83b0d3d132641d84c88f0f20ec3c3479f90761e7a3a2c8450e891f6e42287da8f3b21143ce450790a2141a3d6c8510f591ede3db882a8fef1edc40c47cd8f6e1f3239cc83d0e711fd641e88248d3f20dc34f4559901e15623ebc80b0ab1141e3fb85068e8b1fe428344c98fea13221fac7d707e9001e3a280068e7f1cfc00351d98df6043c8ec45498a76152292ac0eb027b150409e524389e2152e29d854aa447006c13b44ad89ea14d425647198a7e1c62903c48124a945ce0b69206a2b7124c8ad4741806a1d0267ac2f319e945462a39150a2df05b48b7513b8a8644ea899c16d22650e561ba839487370dd41cd46ad892e1ab2894c16b2251035624c80d482ff059c0bf419d82d2067225ac493096912be24984ae8967124c259440386f2100a1cbc375072d0e661ba83988897150c22543b386ee0eca0fcc16b03f111362a1844c8893150c224444f8a86113a228c54308a11cb62a2872c9a83011c6a04d71831235c213bc16d04ed09d60b6827484e305b4138427382da09ca886c16d221905562a38154a237151c88d414f8a8e053a0a8c54702a1054e2a381528677056419d51278da6488a427c16b22e5210e2a391268fa30e2c21444b189f2179c37941078962139c17581068f8b04543b0c0f30eb70cfc0abc54702ad1706307837b081a490c545454d813a15142a68989022a0d0c07981568a9b151404e809f151a0d041d3866308a2147c39641079522041c33384e700d613c429d872f152a2a5c29686f70a9a1ff43ff880110122144422883b0f8a213c42187d10ec21d6c08280fd01ca131426380e701d20b4c389898914d20c843218547022a1b440ab82d9013a4a4c544807f08ee0f146be83c1018a170434a8d8102fa08e46aa52938da2035c54a872f152e1bdc548852d09f2179c37986af0e0a183c06e8a8f092614dc25784e507921a62083c4e700d613c4549911704c211ec4008caf020e41e46af8cad107613e41e88761020a039407484e50da229a23e4c7c902014a4607380dd0201194e2a28652a5030ea4272527d8a7204ba258ca9105ba139c93e8a8f0a6e124c54884f1152a14b429d854d100220ec3b0928105ba139c03580fd01ae1b9c258528f8276140c21b528d87e6103a945c01501c54a26534928781d2444e278853b020a48d4889528589e249fc88e528387ee10b2940c4f7151e139c16e927ca4ff1904404527da23a0374400883b0ec249ee03580fca4f3150c1d384e4a4ef1c4437b87370e12179c93ac6af0de549ce2df83c6a4e30a5c14f8fe8a2db45b4379526f8dee2a5a936c2e501d246823e4c0e914d11d263a487c88fbf212c40387dea4d71fc442552698a761532933c54101ce04f2932c45d2499498e1e8807ea4c3035c07e525fa46604128b0d16106b549763dc8358a4b720ec3e85259a46a03f292bc76110761ef41ab52558cae44d2929c8510a7e213c38a52518df614fc19886c70e2947ce8f984bd097644b2927c7e10f9d44d62a380ad2269128624784a0a30315048c0524d87420f123fdd13715191d0e00387fb0e8547562a091d4a497039c080522980d6041288cc541066a4462329c45308ca11c4546865315151f4e1d392288ec71f4c3b147f1900e1fc2924c0cb248f1f143ad4755a4661d523f0c8510fc149162d58664820f139c03f806b1abd03f608384bd01f9490e241842aa4770404917d2330f7912b624984aca293124c8a45209901248063e1835c906320cc4185131a032071c89851698a8245a28b1c32501ce0d5c8b191b6a3d346fc3dd51d9866644b629f912ca3a714fc8e9519189c2137c16a49f387ee) (ReplayFast.packedGroup 6 0x4ba8beca950a6245f2947c7ff0b9e448629891208b83019404f85c101622a3454583a70c2e0fac1bd8418a51303cc36c834305a9483e1bd80d7095d46b62628104a33f147c21740d9832a1b6c2de4097a35a2a24036809715222a54296919f151e14dc249845309e20e04400923324b61ff48f1815b0a8e036434b810709ee49d406d92e714d21b4427286f3073e1aec1e0837b095e4b9407092e9252546b68cf8a8f09ea025c29b849308a62a442788381100248cc0ad854701b21a5c08391ad01ae03843e491c72332079403283d107ae4b9c90886dd09c9471e27a86bb071a48428d6c4f50a6e456c90e859b071e0f5c3739292a33f2a5404b8a910a52114c278917d87021ffc2e7912181ba1adc25151198db20d0c3964d17813a055a54bc5ed0bc60e6253bc10f256d27fe02880789163039c29ec09f0a7922b63f3876e906f03748d040d9952a2a4c06c8a8b0c2e025c2468489074e2a4427884530a5a152c3ff91bf0fb6041c39b84f90bda1b3441b927525d920de08385ed09f2185c03283eb06f6103c280870b0eb70c4453b40d9812e2a5406c848b012e114c0ad8a9109e214b42a58a8900da02b44009233022a036c973875b14d11fee37b871281b314e43fd8a8f095a0e1c27a8493152213c404b8453152a14b42a5880124661ff43f0815b022a151c54981070e6e1b742f686bb01b213941f5806525cd1fee54884f1012e114c54a852d25b9036645688b10752489406c47e5807a10aa3a1d19f01f91ce619f92aa8d67140438946538a0a14fa326d15923c627fc88c45c1813a027c3fd454d8aea0ff43268448891f1fe440a4445807201e221ac76d0fca14f2208c4c507810e9604e875a872f4514222840281b3151c270839f09aa0e9c2928a8d07e210d421b8645013a4b8c54b409795222a5429684f10b822a2c238854b100248cc1cb815b022a025c54784930a6e13dc68b81070bd214b427884710a96200491987ff0fb61ff43f0854701b24b9c8be8157013a036c53486d125d5036e07482e1020903660838065241e0fb41bd839f074e2a341f98411016210da04bc1070a5a13c454584710a962024923880124b61ffc2e78667033e22bc455854d151201b41be84a1093e0f1c1e080d901b61acc1d283a30b8e123c409809d0e72025c062454d951611c43a1849b020e17a429684f10a961ffc2e787fd0fc213e42a680750ca620dc0ab809d22420f941cf83a7235944862f481ef0b2e167c34c824503b920de29684f12241194e27c84e109c60f94379859b03dd17061cb8a91152a14b42788107115a22c42e0847708ca2a2454685eb106e194c1fb83a7151e2a5c22486f70c8649a43fe87ff23c6173c38986c714d213e496d8cf4906f14e42f5838709ea20dc1f4483b87f610a22e0c15b072e17045478a91152a14b4278854b100248cc29c8107115a22c441d8d17951201b468b91c725d149d608382dd05e64a228e3ca9522fb14b4890c54b0ffa478c9724d179ae2350468b828701f920ee27b8539070e4a3c41bd14900ea01cc8be45c195222a5429684f10a961ff43f08539022a041c2f48743106e02742e08a8900da20ec0288079007a10a41f883f7151a21461d084369077011c0f245c18e86041c2f4852d09e2152c40492470ffe46fc2e784f9238e153454b80650dee031441d837b0b820f9438284df24e920ee3ff85cf224120de3a1852d09e2152c41b8a89091f123c296854b10021ff48f1853b0e5e2a5c37b885125ca055c07280f309921b1c53447d78b8e1f5c40a4837820e17a43ff91bf0b9e1ff48f1852d09e213e48e38a970dee153403a80731076190c972869902ae183c27192750e09153627c920f07da0dec26f9275093d0e5e5488a950a5a056c2a384f1152611ec2a587fd0fc220dc545863d0c2e336c39b86cd072e2a3c27b90fb0a9a3a440a292eb89ca49e41cf91ada56a2a3287dc53715222a5429684f1152611ec2a5880124661ff48f18a8900da4bac6ce454d8a5a13c423d854b100248cc2a68a6901d20b848d6810106f6035c8ad439795222a4c23d8a8b0c2e14b4278854b0ffe46fc083874325de126c5458a8900da0df46ce90fb007a0e5a977c6cd0bda13e4976c6f30d5e1c148d4c6f914ed20de5488a950a5a13c4549847b0a96200491987fd23c6056c29c8837151201b46ce91a9151e4bae97292e9951201b408a84f725ce055c028884500f14b9e07280f3020a0b8453452e5868a0cfc54b8a6924a229da8d4ca91152611ec3a18837151201b46ce853902b6045408387370d9a46a426986eb068a055c0288079007600f421481dd0a3e4b7e122872ca3531b345488a9308f61d0c29c8a950a5a13c42a587ff0b9e041c8d492dea5c70d140ab52df885210ac1fc86390bc616543794837a5be20dc54752e18b2a18e296fca91152a14b42788a9308f64b762a587ff0b9e041c2f68743238e1cda96dc6af07ca0dec24f51c789f21b3437986af238d20e607a8838a5b3195c22652d7a282127a96ac7fd22b204ea969d1e524d14b462e787ff24d14b3e0c281dea59b12842e787ff0a954b2e0768022a59320e416c52c78dee14fa962c6170cfd4b0e2788380a58313e42f6929d07d54afe07280e722a2262295ec7f70b8d4aee2cd8398a5730fdc22452b78df60cbc89652b587e610da959c503086d)))) (q (q (ReplayFast.packedGroup 6 0x48cc06d5375822e04c28d0c5312341025e1d08096a36346c4251537383f209049b8c6ff0e594dbe27685310d6e44843f7c7ef108e47d29b6c61f0e154d169a282a2a6d74dac9b7936d20620874703536f83fa084c1088e0ca6db08141038e20a6d74dac7e98df104163f029b5d36b1bde085c7e3536b840207fc6fb5369819a03da9b3d08d1c5e082c81f528b80124a2a9b2c03f26c716748cc53618016006c0715339a6720402897c0e7225e499a9afc04103dd4d760369112812f01b404b535b89fa49a21efc52f09450f3e1ef83cf09c916b62d785ad09c94d66225824708914d2e23e8428a68f4d1c9a553498d8e4cee99d854aa68f4d1c1429348a6af48dc88a535581d204029a5cf9326963dda9a9c0cf01c512861be84a0a4d749ac8af53518d5244329a7c6a522194d363f788470e194ca62989328a6970a04798534985363c829a3cf6d05123c923d5c7ab10b54d163f887a085470c4415153438eca04028cdc26523361e529a0cda519fa02f4735533f88f6490a99ec32901d620941ab438f871e03848ad533ba4a61ff299cd2331002447299bc4f90bce0f92994c0e90d6e4ca299ac00b00f14cce03580c8a663023401143f5a2ca0fd2997c64307ee4cb60568450a65718442ac478b8c021e2a994c2e123414c9e033810f06661bec3b5876d0f5e48cc992c0ff23ba041413e8304a6470374990c2e102014c7e32687fca63b11fc226531ba21a04d298cc3790a494c5e03780c8a62b2adc29691f314fd4c4e4049307a48e0322974d1f314cd1856982800702b2185439a8ab31572264c2948735158247cc541528f8a52152a30ad307000e4a3c5588abb0c2a2a6c036815925d22642988c6b723e94c3e2718156a60f18549479306a617065c0115307800e05649829307156a263c54c8ab70a5a11ec88b80e700da1ffc4009113237e48cc07f829723ba457a983c00702b244743ff85cf26164c1a986c2f1031a0b4413686e303b94c2e88e87ff0b9e200491980e701ba448407f930980da2a72983d12113294c163988006a6070cbc92ac10f0ffa456492a5301831a139a8f9c10f06661bec8f9465d831a07722f2c0750045176e2ed85e50ae9185600386151562445c3fe91590cb949b603584e68cbb05644c78731156e019c53f4615800e4a3c32e926d157614a488e81590ffe20044ca85cf2466039c06e84a3020203fc35782eb0c2a139a936c007251e197493652ff8a7204d2964d1b9031a4b228fac6f923e949b6298800724da056435b80dd1322039c8d092ad05d60b8403284e714de17b495452fd801614e4410474f813e1d3c21c52fb8276042409a52c1813e04ea30ac06501f618549604067821e019a97cc3f90a7210a2947c4ed09e22ac2936d28f2239197617882f509ce197423d8a6f15622aec35b806b01d2037429892ac8cbb0bd427382f105ba197497c86b70a620b740ac926d130a29bc03580e7222549b629880dd24d94be65398abb01d24a160359284a5ef01ac68d47cd8f9a1df232ecab514da2ac4035852d1a35196632e86590ae94bd62cb8398a5e70ecc2724a7781d629da978c8410e09141e37c8506a5bb0dec21748af915e04ea96cc3fb085d4b469069268a57f491c42652b7874e112220ac50108294a4e30b92b7081d49d64259273a41a490a937c6cb0d59484e290842ca353027c09f517d87424a8287dc52909d211a41be92cc952b4b442514a9382ae2a4605080a700452a3e23f83f725b114f61d0853c884f11fc2134063831e018a546d1f70a952a2e36392c69513178c2ba4a6987ee11424c4c59f03dd22be262843691570cbc08792548f9319143adc43b087213143a7c50302751cfe1d384888c2b0dec25045c180aa077221ac32123710dfe40987f50c91041e1a1815080d3190c38940678666499a003c00700ce2a4c548845308ee11c42328a8915162a341d383f70cae1122033c47b1521001e00384f11521001e54a917d151e001c0338a910a5a152c40092330ffe46fc08385e909ee49d406d875b14d21b4437986af0e5e49bc3844067952a45f4547806d1512001c548852d0a96200491981070bd6019429b91c700d2019a003ca95000e14b4548409781ce027c07f92330869019e29b8097063e04da003c067000e45f45478537152a025c548854b100248cc06d8a6909ee0dfc54485c106f612bc06b80ff01ce4afc4c490fb015a122a2e0c54b100248cc92d87ff237e0f0426291dd23521c221bfca910a6e041c8e385ed24ea06340ee81e300764662033c00722fa2a3c29b86af25e22a2427b921106f62a442a5927510024b7492d9272800f2a54548852d00da2a24978917d152a2a442a58809248e200491987ff237e1f6c3fe9159152601b45448065151e041c2f680071312045408385ed0a6e471c549809700ce01a606b80e10f924a4a033c4f50a6e45240988a8b060e484a003ca8f00da2a2427a806900ce025c45788ab01ce170409d850502160434382873f000e185430b874f0f9a2a2c04d837f070e031c33b8f9aa5e345f454784f5152614dc54a80970d5e487490884ad01c20e34545863d2332185c797829b063e3e42977c11525db03cc19f8150a55b4ab425152eb81e64542974c0e725cf03749569120a5cb496c1e052dd8de61b3439b52db882a4ade2808704a2fb45f454852ab8082) (ReplayFast.packedGroup 6 0x8848ba4fafa2963eba8d0c6b723414e062999380a6e702349b952e789da4b9a1cbc50d072d20ae35b882a833705a40cd53f5865650529f5c20127d54ac629492b0a7e318049f853c7852e4fd234fc27b278d1246248869e901f0b8440743038b360c0aa2fc6f723c14f860299368a2430ffc9f0483b8a7220ea083c0f3020d1f4e276912082e315143e9415f82be05c23c4c0310f114b36274852925991ec618287b10f5e1dc4429945ea75f113c22683af275d15262a48475100651c641886829547124c551546f892614dca36c525072f023c1cb546b80ae0f341d947d987e614cc3ec54698d9a139290ac30d27010d2e90a834b069a3d62a33d0df069e430a8d8c4f109da25423f7c6b72361128e29484e90d6e1fbc251546589ee4ee2a31c5392201518629c842ea8a31c04292510186ea0de421750ffa1fe425433691009a734f1477f827b1d811c5669c94510e2a3ef40db8d4ea8bf043ca2ec33328b714fca2cc4c70279515e0359112a8ab05bc7e3821f27b146a619991a8a8a7387c72282031c15514669c8d671fae069480c533786ea0ddc99b544f89ee513629b84aea89713dc2574e6d813e39b2a24c0f305b1511e74d82891d295116484837d1221510e49e893106fa2562962c47325892a26240911e860712ac1cd430186061414180470f8bb22a22383c70709fa1c3aa20c4fd0a0a4752a1fc46d16bd1946328864f0ae950f60c682d68aa318342ba416182c21542a1dc05500ed50e60b581f90ada008aa1bc52b23e550d6904911ca86732bc10d8cd2a86313742a284cd0e6e1a443794c7d98fa307c6148211182d31f6a188c6f042e31f2a18c213043a32caa17c10f24cd50b62a2942b8bd21cda0bfc59303ae00ec0bf541b865a0c9c4d7541383ea07cc0cd941b03392fee2db819c8ad315a45fd8c6f0376300a5fdc1c1036a2fea2b4ccaf18f206dc60443e387c601ea0cdc5690336008a985c05500a20932649c1f3261530b604f8c2c938f504c4e34c9186662b12634cc69195e31bc0d18c9098d350ac63481b5192550ae0d481a118f105f62c1817ca85301540ce4cb98bee07b25fecbfd1922300c0d28c6e97fb2ff40d081ab17f52ff65fe81b718d132562f98622990b32e46428c6903723252642c1ad0342321265ccc6f1972069c6484a778d8e29daa13c67104c950960c881dca84714b48f95421865a0cac1938998a83f151439b541d8a8a151c1a3541b803215d2a0cc3331465505e1938982a82b0cd419889aaa80b012ca025413865e2c82a08c2ad2319503e2fc81eca81b19c42d285c8a8170134a025409865a2892a03c04d031550162d4818aa807199c9f154018c5e15d29ffc04d27fb169c0c553fb88ca11ec52653f9a4860e0427d84b9086d4a3e274928ea7ef1fdc3c24ccf80a202ba15ac2b5199e32bc0dc8c78a7eb0a3c1498ffa856b0ad465c81bd18dd0ad60da81c319090ace15a84c705654fce27c807c805300a488553f18b32089c31f51758b0a4fbc8ba8622a7df00bc88553ed87ae46529f5c08703d93bae9f58eeb05323f729f5c28305023ad29f3d3e71df63fac14390aca7d30a4c13e8fcea7cf4f9c77882931fc54f9e13d827d1d794f969f2829304fa3f929f2cfef050e42ba9f1c5fb0c6d4f86051913ea7bf0f742c8803d07354f76277845d0a954e9627793a4a7b713bc1c051f7897213142a591f702794f3629b812ea1a747b493450d19c423f4c11090888bc7178c3794ff7807a16441ee83989f5f434c83c867721a13eae7d78f670cee3eaa69dc831100534e669d81b9035a071469c4d3b9a7606fc0d38d469a774f3469d4dfd9bfa3fdc7288213210d37f69ed8e29042237f29edc21d042e3f5a7e3d3db1f8e38341048df69f8f083c7e353db9ca63fe4103905aa7b34f64105821d1f954f6670b82051bfd00ce0198037005e371a958c4e925614f5e9238808a7ab37541028dd0a7a73fd4727821321093f1e1108fc6951b02cc0608a8d02754f461008e30a0eb418c83a82ff205d4f3e7e6900d04063f6a700ce01201a086c7ed53cd83663ed29e5cf7b04f63c9a9e4d3c9279641bc0fe8fe4a797080c1048fcea793411481682151f854f169e293c71fce0a5c75953c7852a0a4c77a53c5a1623bac14f8fdca78716640b253a782b24e9a9e0c4fb0a954efe295854aa77b02a40518022a77700fc02184aea77314dc908531fa63e49a29dbc53702614e96296854a8ec71d8c1e3523fa71e4e9488d811502a60384078923ea76b0e9c22083eca767122c8a48488a763210c9d8815707de14841d7844aa7631384078844b275f0ffc01153ad889e1134270852102ad452627a9148a75717fc20153a99a460eec7af41378a6e038409b53a7822a04ca3e5d1430f9504769c7815502a603c408e53a58a6e0454097412d825a144409b53a38df21c229aec47726b94e862af8272a4fb045493e539f8fee1df29cecf571eb60bf47a1539b89a613841f55399a3ee490a9cbc6c705a5473e18891cea72b1adc40e4a958a522a529c9c285056d4e463e6837081ab046c06a538f81da446a9c6c21304423b9a9c5c44109114e2622b83f30871468606e91a0a59703c4965538780da03f29c2c2811ddd4e0e0b98022a703185c37c870aa6ff02b40a9537d80ca0f9a994c0dd26514dee08b84030a494de608b8270a6ef)) (q (ReplayFast.packedGroup 6 0x14b48af55e98b3610ba226c3f70899579e37c95e58a5a558caf1d13d0e1555ae1fb956b08a1560637c86192b0157860cc824aabbf120c34c531d87ee4c724f9c54313e529a6321839f14d155fe1fb847d2afd4a9e23b806d254d1f2604f87c8a9970294a6555d38a72574aaeeca1d00ce2962ae9c521085d1d3eae9874eabb717241b895d98f8e20523a7c4650e9d1d6e04f875aabaf20e416c55d582e608d2ae9c4c508754bee97d80feaba31864ae7c25b0d05573629c8635046a167c21755cb85f640daae4c6632b8d01be03783c4ab8f0fdc23e92b6ab8b4dcc12555c380da03229e0c76f22b21f9c3fe93c1086d4ac606e92b0915f0fcc04f88aeaaff14e4abf55c18fc21ff4921553381ba2d220b8c3f702e14f76a998428a5cb117497293dcab6b11d4ada55bf88c62d6aadec521025d56ee02083e6ab732c641978adcab6f06340ed55b588ba2ddaad9c59703dd56c603281e28607010418155af84423d92ad6d12f249613fca5255ab84821a62a04c325281156a625792bb2439569e96887c0ab4b00fc8bc55a3a3d64472ad0c16d02d20b6aa10c32d2841567e69d8680ab3b5244503559b86963e22accc03f29ad565e1d084550781565602d819cab27165c2ca92108fd31fa43b9813aab23165c31c558f865e4752ac6c5650c71562eac5847508ba2cfaac5cb2308c62ca25d1cba308ea11745e84ba39746118c5cb55898c0244a2ac3c521026556163079453041e086c817558389a655baabbc31b2aed5606189870a8fdf14c43f7557f870e10a2684c05d1a11475629691d4a94f14b4a5352938a664a4aa4dc32901d64602129d49b14c2094c55f5543aa861ffaa7ac61729e955f63e18358aaf7043c8d45579a45e0d72abac3932ae955de30c8706aaeb21149dd8044aae7039416c517d88aa45f2ab8d2032a7155be0c686d906820b62ab6c309169d55ae26a8524aad347acab1556783b23e82972d2e5100154b61c7952d29215596319842caac714b493455618caa54e2aafc6632a714db630f8099082a4db2280c5330e161404207555d888e1392aadc25f06b9556622b92b499230cd4648555787e6551aaaac6db2501554e12e8a5aaaa3165c1ca536d8a660c649b6554f8a6647f2aa6c18d03bd552e3058402aa93098c1ae516b813a45aaaa3c45b086d551615e84e48b030ddc2c05543a37e1c1a12cc259062a0d7296dc7db237e4b6aaa0c5970b1a0f92a9fc263175954f61318a60aa771ef41ad55398db20d04396548b831a522a25fc541097d527630b8704897f0fcc04f845b293a04ec25f87458e8a1daaa9bc8390db2543a3f7c0dd0fdd54d637b86f9164154be287952ea45b0d5c8b487bb0a0a48b2a99c52102694d0e08c85248f434d0c3d05531aa622c6c1968b50aa630c941998b86aa5f148c09a552d9072543aa95d0c905323fc2775ceeb1fd2429c1438ef6aa53146422855278b720672a7cc55b29f151462b8856d06f25142a92c4510d1e112aa91c287216d548616c82d10daa09da4c4c0431311547e01f835eaa3b46e403c551b822e09d2a8cc0fb1a6d545e01f94d8aa2b15742af8700aa27033c13b45c18b8201cc0f255118c36096c04c8e2aaa1f0eac551550d909e1492a85c60103f154260b3816b0459541e1408ff088330c7431e4413882613ec20c5505aa0a0ccc1978b0aaa0b2d4419a8aceaa0709848395501a0e60a0c8315471a8e22122957c3d5255d53fe2cb85ff0c6d53f618e863d1f6153ee3008636a9f3159431b54f7807e038aa7ac61f158153ce26884d305a953c63518700a9df063c0ef54ed813e10daa75c05100ed53a637c86f71449539e0c694e585a20b640778276a9c7039c96053e5a7ca3bf475f827b1de54bc637c850725e1538637c86f716a113362668524a9bf45bc50054dd8b2a165c25a54db8abe15ac31b45078a82141a9dfc457277d53662cc9198a9af16741af54d58a6e52b650394aca9a70ebc22854d18a6e1492a67c543074e2a8aa66c08d04a1532e05580228b8317040f254c99762019c59554c780da2b1aa62d13d23e951ce2409472a9870ea42de54bd8df252f2a60c62d0ae910c626884308b83170403c54bf86720db2649c2511926093aa5ec31326d952ee07493568e7f0fac39f83e8a97304ec04e8450a6bf165c9af5249901211c492452d788d20df496b854aa96f113422883a7091952d62ca9371a7c64dc431b54b18a4a4514a5854b386f612d2a58c663080552be03a8044a95b465425a54ab88e24efaa54c2ef25514bee07380d725f5529e92594a5a46a486aa51c0e723b15086194832515a945d6a109175137152861869162a93f097412b84e6a93b0fcc04f813b115a10daa4dc25f04b2139aa4cc30922c5525e18a825706b9525608783252301105627e8414a92709dc16d549181be0384011548f8c2e1c1aa46c40d2121522e32a834104a152260c6883903e60922a43c119026552160fc855d2331520e1bb849509c94dee00d849926f54f3e9e79483042a07f48305483a14a082481f54819c5e12746de547f8756018aa3ec50f0a4604ba1ffc11907fe0252a3dcdcd1b7208546de5479a106423424e8edca2eb0c948ba547790a61ebc1824507821e141a434c86710d2008aa3ac883110a008aa39c657229d505630b861f1325128629784a0a2eb0c8c19389a8a297) (q (ReplayFast.packedGroup 6 0x14a43ff91bf262125be5f5911d0ffa456409d809d013e44dc5ef48e589e2039c087957f095a1abc47291170ffa1ffc8ac91bf0276027c4b78be091cb2fd4447c52d298a558a301d1f30df60ccca2e852d0ffa22b498f911710b21c5c32195c717b910d6a768069086a223c30180e709e20e043fe9159100248cc3ff85cf11ca03fc5f694ed00d210d444780e709e20e0440092330ffe46fcb2548e580da53243e98ba4911f11ec23b8bae8c0714e444783f70a86043c07384f107021ff48ac813b013a50bc190880124661ffc8df849311ca0494090960d0a4a53c43018609049d2396a178321115613c407388e5020a03fc16e80d72c1a1ae453c8b110da25394175818d14c929e6357896f8a5a47d2472c10f01ce04ec03680b7016253241888e20911f13c41c087fd22b2596221ad45d0ffa4f6c8f9852d222e2eb2034d4ed00d210d45aa911708f61ffc2e7888f16961f4c5ab488f900248cc3fe87e122b213c407384f90a7255fc1c391491686035c09288b12c0e03fc1cf8a2500ca1fb62f683ea8fa31a9435e4435886a04e40ad8539225a1fb4229847b12de23ec47c8ad1168e0fdc89b95c705e21b4488e86430ffa58f419080a5048a0b643e888388fdb44b427880e7086a04e40ad83810ffa45648f187ed226e571c04e86430276141438986bf06d21ff48ac80e7226e02740a0832108fa0e9cae384f109f214e497d960500ca0f9c1f68375071617b4504888f05e2029412295d68fdb0da489684f107021ff4b2f880124661f848ac80e70a7229e43e48b3b0fda019403588e494f313c459f809f2c0e4bec51080652c3910d609c815b2afe452425680d7086a25be23d8465167d10d689684f101ce0e043fe880122b21f84b2f923301fe019403584350f922396b0e8a1a886b288437194a880d353b453c92c3100248cc21a806916962cb407384f112dd14f60358a1680d313c4073843529da29e4961880124661ffc2e7965b00da03fca99843529da29e496187ff0b9e596c03684f101ce200491991bf0a5a01a4183888b22bd01a637b80e709e253b453c92c3100248cc21a87ff0b9e596c03685390272056c3fe864d25921b4417891590a7a23941fb88031062496c8f192fb013a01a41e285bf2a3a039c278806d01fe29e406e94c6aa3b0ce432e94a9237200ec03c4069873e130c0348450a98f01b429c8b472bba09842e183c72caa1a0a964c0e7159a531c9738ad291cb13c40738a79258620049198b3b12de2c8a21ad4ed14f24b0c40092330ffe46fc09c815b0a722394481890116aa2cb407384f100da4a9c07f80db1116477416e82eb16ae035c56a9577144a14b4a2586d1150e1c241c9831d288210d441048e594f24b0c3fe864d0272056c29c80e72a3a2394b214a7988f611dc59448e58da20bc41fb854309e2039c400923324b613dc249853906ca0da4472806d01fe035cb06944b0d720dd41bd839329ca0f040b4839f09ca03d441048e58ffe46fc29c8b2911ca23a4595852d0dee583c53c96610c1e10bc11a823107261a740f992c8acc314b4278880124661ffc8df87050e16586c14e924aac8713c440092330ffe46fca63888b23ba57ac569551d81ce13dc245958b2cbe0bc4368853d1646590c19c807f108a547229ec7e122b21f2429e8b28acbf1f848ac8ad10f922b2ab2ec2eb2451596e59287d31655596640092330ffe46fc08780e709e204ec04f8b9f17c201b4b25c52d111647d2a76c1390e6a056aa2ec10f23c6456437d945c915b027c232964b070213fc27d84b9027e22b4a7647e9897a1fa2b2bc4ff24851fa604f87e9087159561bd860f2be11d3e04f84652c96490c19087fd0e5a45643f086430e9d594e18b8358952b13a41478291152955f6abe8808aca318cc21745dd8bba1bcab27d3df007a0e6c2cd86f2898304fc0a0850509814f6e23b93daac9b0b9c1ae564b88ca490c95987fcac931a5c348842aac8f18cc241842c972f13bc2748b96ac8b0ba41708ae2ac8711dc0368d98ac8313dc272563f8692056a929d2530f7158f68ac91e30e2e1c642829458ac771a94b1cc59d0d7958de19687b90f8220948f1920d2c6b4d6c26056338dee0c5c8e8c2df23a158c617986f28a93170c2a4562f84620e74116560f8636583ab16c21b1bed58ae906933eac53008400880e2ac4f033ca7b5625a46e445a51ac06d1469588e2c9873cac4348d407f4bed81ba2fb2b0fc5950d7958762f694a8ac371c14148870aac331bdc385488b91160412b0bcdb3017a39fab0ac499092e09d2b09c03b26c556fe2f482f6ab6b4834ab152a98bd24aa299ec4f105c64cf2933c75d246645644009266a9a70fdca694b61ab7e56d45b055bf88ea56fab04c06b2c11584623d92f6a63f48343b89267a43613fc933512d89e2039c19a86c7263e510427f912cac1f1864385527789f249dab06c4f72441582e2f383e8a94f13c4a535273a4e62162b04c2e502094bee073880124661ff48ac92faac0f027cb02c4f101ce200491987fd22b201ac97d52b38fc2456404f8141027e1314959560381ce0502b00c4f12ac557fe36c83412b4255c28f5d1eb070157f627082d8abf70b7416a55f987f6025298cc495263157de296870aabeb11ec1c055f388ee11ec5b055f1885e10ac1fb848aabdf43dc82f8203211957b61878b1eabd7) (ReplayFast.packedGroup 6 0x1e46ce56a784ba0322ad1c46110a154ee3218716a97b131c96348af88b622ba586c50b09c92c1e1be95969603303c34e4aebab462b86184966e95a30ba44d2c0dd225d233e58688cf15a12346919953a919f2bac570830d0df2233c46894bd134a0454583852d10562c0429b84f72d525a9c8fa86af24222804278804101ae037cab18801101248cc3e1810106ae5aae072832115255aa657582e915c15a9e42596a5a41a5802b51c7590f8152f657592c915c12c3e8fa88411096456490691b7097a558a57ac10f23a92bae5758731161d2bae5838a71134a2c3429691f315a129c65868a7115d62c0490f8b0695d714dc9d34a71960e2c342968ad10df20c74538830702b20cf488d80e509e249a43ff88010b9e46fc91987d30e1252f458086af11162bd42568aeaa4f313e493c4aeb80da2baa9bfc53926fd5a8627c83ecad3f14e4ac3842ead3b05b40b482d0a9db15f4a7651b3a366062ab4dc58d0c6d5a662a185392ad55a5e1a280ad0e5a147c291845109c2055ab4ad42b0de557160c6948b0caa571292cd25924d15a4e42786010f6a07e2b48c489095a122ab47c27b21795a361848317136d5a2e2fb80870136465c0f65689892e09da083c115020d5a1e7ac827f1ead5a167b48f5705123c7ab41cdd70162348a8bdd17b01355a06b408f1e9f83083c7e0558d8ab65632b40cf43040e375ab3fc3d100ae0ecaa95c16902d60932a58c5450e3e52c277bc4f70735202e77b880b2a5559f614d8fdcacf70a1485852c5a58a09fc14a8fdea58b3fa414490a6a543191423386f7258a20b43f091e32542130c38956798c3e185c559567789e20b4ab3ad5b5109559ce3ef870cace30cf40ac836c8f631bec08783330f6151de134947724a1584e0c6865d2c26078a968c4bb25a159be1938356acdb0bccab7566385d20d72b1bc52d09e2569cb31555b85ce556a1a9c31706a5194e3dc96370ed2478c25d8652acb70cfcb2d51eb85d213c48f58356ab370334071530fa61e1cb2972c4ef07424b928ffc8452b510d2eacd834b23fd1006200860d0a4602522a8c495092e146428d8550acd759ac74f8f93052e3de2b35d66b1d3a0a44755566b851e0a747c34a3580d628d231dc1fb0c7559a6143828b1e6142d67a58f8905f20bfc7a44f4b85f20bf47a54ffb8b623f9e45a819d00be139277acfe7216a59a414d82811de93f9eb358fe71ff60a2c7ef4fe785060a747f3566b9d663adc1428ec0acd342d477682891e0942d614f8299050e42d29ecc0b51bad3f1e7e393d9044608346f756678cda3252b32c7850f22062c00181eca75b0d1433180ad2759598e1719182a6ab0b8c9aa49f589e627d29bfc31d274d053e19e937e8237046c0a7565f9d3a45cc7b5565b81e602b43a1c11502ad12863a184a0acb303743a187d2acaf0ae41385655ac861cfc246564b87520faab21c4f9091958b61fe8450aa3b002ca8e561d8c8a570aa8ec08d2c5d031e9eb80c6a69f4d3ca8e41e983d246748c6560f873a08c48bc528f9096483494756078f5e0c02b02c6a504e5559629c83f708fe55923e3c57d02c20dc43e38780abf757ec11e822cabf700fc1ce823d04613fe6232937c843f087c7fc5507a8da4c3a1e2c4bd098a0f12a66d4cd03f103e627984c501f20f12a08c1a92821432630481f8a16343247f390b5051a42c2864d5071ff609ec864550784f2541a98cc547022a4c62aeec7fd10121eb43e1830506ae099cafd55d7898e494aae1c7e123c610e275dc2e9234137e6a2586bc9b7300ec0c0403583724fba019c0331d7636e401a8df89d7700b40188ebaab233f447f681ad1f71547678f8f2303863cb275aceb505163fc2868c11502a5087e10f90d10422084c72950d1843e38ac10e90d0843f087c11082151c413fe67fc951d1be2088c868551d843258b27fccfd91bfe085c7fc534fa69e06e40da8f80a69f3d8c0de8f58a23f3cc474a849d1e51406e2dc92f293ef1a8ca8a86bc8eb711f488f471b8926125c35e46b388ee570a27dc6d90e5910e621d843909861aca0a0c4650eb61ff4b2b84fa827f050409f84c5098e140c282843d13ee1c6a761c29905360a04761901b269e4042a7fc00d001608940fc856b04ed459e2069166a9db0eec1b854c7844e5362a62d5f316be11e45c14ef79dee3bfc14d8eb4a3070c8c8c154b984c6482499f54a9862e0cb444644c1865a1302a4cc0e509c252e2a3fd1372b8e091412382d886a70b7c1a954218a5a2dcc94787ff237e4c445bc5413a44a55c22f0c5e10bae4892260d1e322b213029e0cb210c8a2c723adc7e122b21d6a3f4c25d262d13ee921838109f61fa29bec52d24854c6e1968465115b4acc3fe88aca61b01a409c873102b50e4635d84f707214a96952942ea5f701cca3f52c985d252628bad42122e90e5e2908396a55b107ca7f44a189d6128290ac169282547de8ae931aa3530ce498651678062459a3e5c1370f952fae27692ac97c314cc90a4bdfab2210a25d2c06d26492d0e175945694f301fc6ce496f8666043c04f8465235247dc9e048e5870e0e3c8a484f51076035c06f858126fa03fa301c4c30e3510d61fc860c80d353b403484350c06043c07388e512de445c3fe91590276027404f913717c253b403484350c06043c07388e512de445c3fe91590276027c04e913717aa))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc29c91b112c2255449d911d08ae0fcc3fe934926761f8446a84c3067e10dc0798d1691db0bcc954445d874211749328105078215f417687d691470a8c4b647e9822a0c8419188d901e64e840ab84f9013a24c43f488a311370bcc39c47a18df6191438b42a3a5920a8c3d0887d0df20dd4278852d2ac61ffc8df91fd0d5e51943f7887890d30044010801f0032226c434963710f9226e1868325021e458c8ea82e3119921de964887c8f430a8c964888485471b3434f801100321e84151896111aa4c8427c80790e5e24bc232881980da122c6ce42a3ad6e0a8a3d0c2a32d6e0c8c17182a312c20c248f742a385461b34397895512a625448d8830d2c6e558c464880926421f0c37787392ab6226a3cdc269064642a2151c5450d9a13dca4180e5264221dc06b837506920de424a811528ca14dc29286af0dea0a8cb22896111aa206427887a085470a8c46684f105d248dcab142a3861a0b8c19182a304d21e6c3cf87ad108e231e8eb830490ef0dd4a2647ef89da0c5c3f7469f91da25244a3869f121a251427895630ffa478ca2f88c710121f0c3ff85cf0fa652a44a1887709ee4e82499c2e915d523b64a288ed0d9a1a7c48684f1126621dc4a386f9061a58dc463932109ee1fbc4a149338d3e4b24486482b8dee20aa492d3c51a7209f41438ff08d3f4facb14869e9133075c6dc469fa982231c2b0857127d61af44a28943128e1adc17883750022037477f8f0f05d6226467a892506fa24cc34f8ec123320cec18e92ff10ee04248da469fa982231c17893eb1286251c35b85610ae21af406e8eff004209dc34f54c1a7d6250c9948946a92b13a499cc0dd01d20b8499c53eb91da25144a384f70e622524a11887714e6231c9d0c6d12643151c0799482a613146c28a84e4a4cb13bc9325307864a2d523c7c631298107c619b878f03e14a3e8e49216a2571a94b02916f29ca0084895524f8bee4faa917c3212ced2b86296928f26212b0e06b83f581d24c821d1c3a107460fd255fc0b319c92aee1d0837d07e6565c9278436956b48349be4aadaac612ec9634aa5a2e658145004a9da7420d7a542c4f106ae1ee43de87c123c648cc9069635020129ce92888550f4e265619886c723f122de07488b683d3169c0f448e586b6234691789f4916f01b427982e30f572344082458187da0fa41c585808dd320fc4228076894301b425041a3834641ea129cabb116e001c47284e705da2b8412986e9132a039ca4a8a848dd3239445b800715c2094c55f87ab14e6139c17686e909e203cc08a847b06860e040ab880900d6027498348e5950a22dc00387ab14e60bcc39c92c9132922de5428a9d0f5629cc19d8995021e039c27888b723e6517403386fb066614ac294875d0ffa1dac5528ab507021ebc22988e526124c923d5cabb054e1eac55696e315852ab6b2693048f57593400387ab0d8e2a763988ac28f5713c43d58abf08f62a723d5d64d000e13c43998ac30f562a761c087fd0f4647e454247ab85c203a427892a708e2119454e8aa5155a571c3218a850e321eac8fc564dac9a0c8c542564d95c22afc5428309259f11ec8f5526d80ca1cfa8fcc0e904d247e292ec25d2c992b863978ac315760ba43748a73225a265419586c715c2119455692070cae02b454e931d08d22a92570c0e909e20e048f587fd10021e8c91982b705064d52374cac3157613c437489952cb62ab4232838110121f0c5708a848dd32aec19686e88f530cac32687a8a417517492e47a98f72482a374c4f12b5a037455a853701ce499c08280652dfa13dcb7c86e90f52139c4fa8a9d245317b40f247a989e2039c93392288dd313c4ad680e724ce0414032931f0f522094374926d05ea0bcc0038a7306ae0a0c96782b2adfb035c06e8ab52df713dc5004439a7963dba09fc6450872027c09f473981e61b4439c44a185d21282948c2e9252148f6279923caa8f0274aa356f9a7764d8a80dc16902ce07720f5c1eb20355bde7dc8287203927ee7b589fb1ef15bd61708f6aade71b4c13954ed805653b2b78c019004203dca4153458d6e03743e982e126895bbe81081b9202540461749658a01f403c80a82fd20215bb628e8132add700e407156e980fe1c52b73c0e913e9128606e84a0adcb13c4b04c0e92c115b8e539833115095b860ac833d247d5b7e23892f6a3f70c8c8fd4ad189da2b423d2c2690f495b7606b9354a46b48d49aa46858b1a1a1431c56db81f634b2b6cc2ab23195b5e14b8f30adab07ec8a356d38c1e5aeab68c1fb007645e2b67c05300ed46ce2d3804d23655b362d391b2ad97544c8ae812ead931b2c13a4f1dad923c7410e8f48ad93082c1038f24a7ef07eca8b812c8b974fdc2e556c78b3a07ec27b91990a6e4eeab62c5990e7a53526ead6c51baa07f46e856c58426080478e56c383fe3752aecd5d90b995b062b5863e894b1cf49b186bd1bf212949dd56bd876a01e2b5dd6bd2d755afe7b482971eb15af6b5e821b041e3d0ab5ecf5304023d92b5dcdd71bce080c6ea56b995220fbab5bc6f9061a5ad627687ee95a30c940878ad0ac7b0cb4b1e44398ee6216c3b787e7013e191421c43838b160e0c3e6c7cd02bd5ace25d8104ad63111409756afa5961392209c0990c3e104a8d1c70b23461c5aab4c30d2ad20d623efc7df0e155ab61bd83c0ad53) (ReplayFast.packedGroup 6 0xe5a68dc2292b11024e049954a872314d41c84c93aa56324a3e4c4670f91345e278935699fb13c4a5d45c180121702648c5432ad530b627895ac803b007497e4b078a624c42575c4f124952a161968c90870b00dc1c24a7184c6526c1ad84ff2c561f024cac19905b11e2629c853703dd1d262be840d0f1219dc3a4862882bf162c9c8815e92df161488540d381a645ba4acc215043637424a4c5352ae9240e48189491faa06b48014949834e068484a4903a052405c0dc8fba91f73fbc10d8df4837b42bc15790cc83630abc7b541af835e06c489881c30382353a0d8c1af1a92404c0e29020835f06bc0d881ab035a35fa0d8c1af1abe06cc83d41af835206c40d78d66834706f40d19591035206c47eb41bd91f65bbc0da81bd203123ee7dc8fb503863ef20d1c1a1034e068a477c5470a4a13640a848298c0220a2475c56b0aba1af20b2c16522f2157400581f891d342ec789827d21ad22b66e08dcf04fe36fa454cfab115219b43388fa891533d943348f62912310b4245838b085d180e143860290ef0a1c14f829320c6581483f486d84ca46f48c64739844a4d9238ec6632d2d1a7e0fc96d289df0d1433180ad2d2e1c749874495a71e09c47b7413f892a514207dc467027d025e04b80fb11ed0e96277917d0fc221da04bc09701f61a7c1d287391122119443688ad065a1cd447047398912006400f80af0d3e119407d85610ada18dc47588ff10da23ec04f86171d210e9604b83a501f623fa1d2c0fb06ea00441bb8019074a122439c88e909f20f9c1f285ed00ed0e9639a869f01f60e92322c4f907d50e9647588e1074a1ff440091e324b648cc32288ef09d222a445e93a109f223a40368b069153517c448c72f120519161ba84f70a6e4e84a2588bd09e25b720a0c2e901f9025e07d869f003e0064232809711f61ce447488a9100248cc44880af10da027c0a0864511c2056c1318e6a912313c427c837506ee4e8445e96e5112217b41f5806501b522a69be88fe8e731a7c1da848b076a1194008801900da5aa204bc0fb0d3e004424a801912b223a429c809711c201e403687390a8e045439994508e7303ec34f801f003202bc436809f261a33f204bc73911522564474825712920e943fe87e122b20e8423288b1012e045443643a59ff223fa04bc4ef08ca025c4368801101248cc923923d26aa1acc07283a5117925261ba894892b3120c99b46458c8a1cc4481494981ae251406e88ee928f170c92649458a6a512a4a1c06b2d4d24f682b903704223f22492c263121b0c241ae48d989ea4ee2460c3271509225604e9150903303cc3a1476f86821b64ae247398a720dd41bc965081f71dbc397869f01f61dbc48688d9123a14b423292430ffa456444a87390022006446084f900f2206448348c18a5a490c400923309e223041ba837700ca01b43f689069183036c460473985e655bc39c80e510e2043c96048958d3e11949218809248e004400c8077112a01ac68d88c11b3a1cbc48c848b04c213e406493a1013e21c2486c7310edd23663b780fb0e622452464c33b14e1231627492d690bf01b449747a19f123d2c7b7436f813e1bec1b7476f8d3e03ec46286fb0ada15c43b7870110be24543d08527263221f404f957b0e6a25741b7c46706dd1e8607d89150f420cec53988cc8f4303ec48a869f10fa55ec3b9885b0f41217e1ba84650a5a47cc92186470ffe46fc42f8ae123ea21e4357946490bf4c6429b81150a8e2b8442f833b12211dbe4b080210ae209dc34f80fb118a0dd42b6801f0032247438084f11192149c27f852b0a524c6449d8955015e140c034944b0666027c6168e6d01ae1dbc89782791cdd232627884650022008400f8019248625bc3fe94750f460cec4ca88d4918b25944b684650ada15c4296870124861ff43ff91590b9e1f4c4ac853726322224461c10f29c5228e49293c504fe0a2475a48778ffa4efa434c53312c11e86199873523e61e844ae485f8e22125446a94510a5a4c4429b88c890bb51547e347e9a1621fa4b3e92c48fd342c414892c48edf0de424a86c18246470a323d27324a1180e1498f6a8a070044010801f003251d225fc6af25e1117608786f90a6610ee07384be86df1dcc42d876f0fce1914199860308750a8e19387a081f70a8c34f88a301f6140c193836f021e475443b436f8fd20bb416e86f9061a21a4193836f10ba21f443284f12ac60b4c8d287fd1002131c36286c10d5e478c92d923319ea1c5c3d088730c8e220422e818d0bd256c23f4c327061a1be4a50835723a621f43e084bb2b69140e964888881f715c4151856d11461c04186869f2632149c29b85392362140c4b28959127a58dcab1845711b220249d0924709f21fa4498944323de43ec07d92e48a071a7c15185710ada228c38093190a6e14e418686f906ea0c9c2818951126e474446693a109f224ac1be833f25de04a486e4503864e15c42b68701263214dc8d885390a4e0c3437c834906de558cb1b82d30ffa1ffc40088090d7e131c26186c50d821f848f191bf24b648cc3e187170f420d5c1ac864705ba140c42f88c524ee115c1f988c3086e02dc22e450390121f0c1ab82ed01e620243e1835705ba1ff43f08115067e1ce4aee8157112e140caa348a38d3e0a8c2b685712592228c37d8327110a1c0408a93190a4e)) (q (ReplayFast.packedGroup 6 0x3f1e8398e3f0436431a7ddd505134626cc19889ea9c3709a4b7a4a058a5e2812659c4571205194632b80970ca132869b38ca11cae080482f4ca1842e07fc70d4c999cf6021470f4c29993230a476d4c99aa0230a6614828f04fa4192614cedd04f23b6260dcc1b1966307c1058c98983730a46508217183530a610081ff1851385e7dd93e91c2e08047e34e17a7d2416c10b8e16a7d3086410d82031c1932ae6558eb0a78f09bc16d51798ace1b6ca494fc1a0c63f7410a90ae9f735b4c7c14dff952204724accdff12b23cbc1098de69bff3c7cad78dd6840f37fc1034fab84023b64774827f1db53b5e01d81cd22f13b3610d902c9d973b2c766905105164102765cecb1dae09f48234ecb852e09fc7654e079daa3b2410d8dba9be337c4100820f1dcd37c66de82031b99334e39e855f2a25331e91194ff233132be7dc8faa84135be49084207840e08241108fc0841337c41048e0699573abc1018ebe9913322460b8cab042a331c13d8cd2995732bc13d8caa991350cc9e38c6f9912086c63753c784f6088466353c58da20b629dfd3bf278a3b6c1439062a78b0a4c13d8ed8a77f3f449f48eb0a72f09fc6394cad843632b29a4cff1269123ee47d8fd09fdf086c7f752238aba157c91181f8a723073c8c5535784123b9a9a4c0d30a493abe76a8ec9042a3aba989c0c3016e585a932cfa91f3a0edc7d14f938b3e10849f1497780da25da7b6c47b2626445a063c47b018e445a74fc47b0d051a8637e86a10e5927ee4fd8e9f247235349a44e9fa4ca27ee4fd8e9f1eda4d5c14682911e4256647bb4e9f84f609fc13c827d1f263c94acc8e9e93f73de47b589fb05060a1474e95991f0d4d5e7b58f6d051e3a6a523ca4714c6185c5325349a6923de479282931d3d4d269a48f2305323a729a4c28d051e3a5291cd23926920a6c1488f22a6933e1c1468f30a67711ec2388a42a66f3cac7bf827b1ee1499685a966b22de0034a6b50b5807e544c2af835e8f431e8485a926505f63d1283dc51f0e5611427f6c53509ee48427ebcfed037607047eb4feda0f606dc7f652758a5a2f842379274a5ab0cc49cb44b3873212ca81dc4f722ad3f6688a80e725a9081e6ff8fd92076081c7154aad86b21ee43e091e3241a2ab23cdc2df0f354c8633b817ca623597c79182891f0d44a6894950ca5fb049488d52f389ae541a978d46d02ad4b9697292f120e209ec7ed52f1852a09fc7e752e5a0fe3f441449062a5af41ac83c827f21351da608783250ed20d5a968c0f3067e2a4a8d6c4f324b648cc8d683c0992b19a464a52c7855a0aac83352c59ec234bc05e8de29ea75b4c6f38f53040e3cba954c53513e54a9e29a928285830b04272527789f20f9a939c59904561cf2932d0b51ed949360b4816b049544beacc912ea46f185c5c14195832a0b628ead5e30a95328e1708ca28eb70e1c3ad42ef85de19728e1c2ef29cd46f6087958ea36b033497951b188f6233a1bfc5790be60dfc2e3517d8aea0664a7251318de62264405512f8d3a16746fc50dd807e0602866c18d05e65392858c25d2a792f7e5ef863ca1531eb43dc4ff189325a22736ca8b10b61f0cb294ca98c2e51c45f04ca783d60b62652d459258d328e13490a699371bec193835723a64b443e04c2f9cda30ba64bc5830cda17cc206862287ab1464249850b1312464c1ea842c98d706846354c8f835a4ffa3a5c5a50af6070c3a541a983525b62641c5f9281e19c42d287910f6e1922635c1ad190531360e19426986b00c40438c19a2f61d025ffd18919710e766268c6b17fe22646268c6b17fe00ec64b8519092e124c24c850b194a3fc46518c19209e32a4854901303a630d41ce849d194e10bc2068a3f035a0a2c6478c9b057609d2854cc4d18d6413c26584d70de5413e24b84932c7140a601d81d300ed3fc62498c4d18d6464c5ff83d713123fc428c850b085a08ac8a34bff9832413c5ff4ff1992e31346358c191fe240a405e8bfea09f02f464b50318b3a1bca814c03b2043124c24c80e2a03300f4ad950178afe069c2d385c8993f0ed403f4c9d8d1a4e2a626cc9d053e30d414d8c4d193d404e24984992dd500ae1dd802a993b32746544ff18a3a142c09a4c9d9fe21b9c64e4ff98a321354243952509193fc61468293193e30d4626c1251899133626584cc9f9714e42164da79b4e02e47094fc783fe394a7dec1fb04061cf46dd4fbb9f763ef4703820d1c413ef6111820f20613eee715903b041642227dcd58528a608048274fabab0a41f26ffcdff0426086c1008fca9bff37bc6ff81fd1c2d37be10182151bdd321e109821b190d3d2e8ca959924213c3e14a968e9e0b165438d4b9388ee11ec5c94eff89265342502c4eb1409130626087fc9d6b11cc23d8b908887150c26a84430a49202e4058eb5278e3adc14a8f048fd31fa496290b08fd359ec3f44ec1abe2123275ac80b278e0a341488ec09cdf0ed497a4e6d8be6452a6eac5f9010e50148ce81ec9b9f52047124dc1870214b4af14db99baa5a026a7c2f304e51f1e04e8742891f15e42d28589091e1722329c32d0ca500ae01587c682bf13cc9534037806e057a6a4c22502c9231629596de870700dc1c14035842600d22c5c52b1189007600f801c870b162c1c2478b844e1e2a434c52b10d11a162fd86849a730ae413943978a32) (q (ReplayFast.packedGroup 6 0x70c6bb568985c2233aaecc3b50731465e0439197013546ce0d691b2a9db1674328407b80a201ea885d5d929d9405e2bf85a7202e204c40a817b0eee062c000910a858f0b1c2724b9388e22e4a8bdc5a70b921fdcb324371806245ec1b854d983f6536231ec1fb0c7951c631b969b28e15a0e2f9864aad030ed4243529189da4a42b3ec83713bd59ee024915f23d252a2b3cc03b29d554f6a9e8b8304c228b2b2fc6f70df62d3ab29c06b2ca552b6a568b5106462c2a4bbc06b12ed234607482e311a20d5ab29c06d146d594606e84ed07bd4c1e29996189717594cb28930717155936b268b71064a2ce2b29c9c313de0c9c4da5651865a0ccc58e564d865a0ccc58a4745821e1d12814c0512051465e8cb940ea46f48dc5b5563d8cee58d62bc96cca6af26dc92889a69ab3157c6ac4eaf8c121c02655cf551ed208046f541fd99563abc0fe9356ac575b4c753441180da13cc92d923308213c961098f24895312a48e455e38dee5ad2aefc21b1bb53fbe1098feea30f07ec8c355dd8abe5b024cac6db1329573eae786190c362dbaae7cb890c3e2db28c3c21f26d6564c8c355c582de0a82a13c1f3284e093aae0d1cf16a14b761f892dc944f01b40358a268de335043788d9ea7834f0458b55b591362972208c41124794cae35a932a8a9b12042a694ce832b1b6c0ca55b39072533a978c54725e156c66b080b11cf956be31995deab5b08046ee55a7a5ea08d2247c669091d4ebe18b8252a6e73f1c9d74c958af232526f7c21b1bdd4d0628596eca65b08f49b9482986ee4cb21d1c229105100d62bf8034803b004c00e43978a260e5a1b9c37307451e9619787a4934b13b44d2474984361d22252c59d09492afe9a09683016e2afaacbc5b926cd153626f86d50a99564606b91feab1f0d04938558b89e60402ac4c2e92a91561636c871caafb10fc272445587e61152abdc5a50fad4cb62b08571265955e6912872c977f0ddc1bc8bbe89675834259483f907e01e20c9c0f503260b5a793cf991e4e0a247b7557585d22baa94bc2e314e30ca4538485185d252e2306c60d086a143494b921c8bbb13dc35d85dc8217039c085445588aa2142ab5c3412a725a748535453a8a659e4129505f8656417a374c4930dd1554e366871caa971f84aab554784ba2972082c06b05da0412a9ec2632aa554ae89390a6aa1b27d459351eda3da44529c4c4572b824e22a83c6d109ee0bccb4a4ca78da213dc24982f319ea329aa82c2e92477474c1ab84c7097648eaa80c4932b26472aa7fc04307d1408e2258096837b06f481154e782d205ac12454e386461902a68d1c90c712aee27584551575530611e90e0a4170cb490554bb8d9e1b2c3c754ad86560c9c567532d8ca20de49968096a937179c54454938bce13e45444af185c62bc2a40c89b136d51de056844ca80318d4a00547585c655e49aa54718b2e0fa2a2cc07503bd512636c8343289105561a28155271e025c6ff4155868a1c7405684e302a951561a28250a4070d1412751c1a382558a853c663012e480a80fd0a7203e0abc85f5257936e0c8c4d350a985be42a24a3d23d08f203e23ead58b169a562c593958b08be2cf2320c2e324ae4d52038c94700e219043ea43fd87fa1832a29d6790c362fa293dc2eb24f5508ea5b8488a7270dac71f533f913601fa416c82d2b9d4c0e3379086a4bf0d9484052599136294a8eac52d0df20c448ea50a986460c2413490a906a9492e98195f4a41351743fe95f5097a12ec8ec51e1864e4746186888ca15342a4182516787a2122a362c6c5267d4586287851f08512f462328bd0a06346248b34bc18b2640c25dfc451012d2ad655a884a977b18bc0fa823097771b343964b69815a093a598c36b1eb52bc619584f106ae45848e849d389e24784171905f01d2215442c9233241a04140618380821b2ef40868bc116622efc4e9833b15e20cc43638b6917752efe598810d17822eeca118bbe947f0ccc08786fb147d458627e95a696d359dc5df410d821a1cc45b44bbd96d204360868bbe947f0c44a3b46c584c655f2086c317021a2efa2acc263241104365dd810d178215644e9852d0e5e2ef4a5c82e305da28fc5784559977613c42ac91590ffa558c5df4559a3e22cc2086d161177d042e17491688093039c19686f729521ac435a82e90f721eec3de91d322d24564b1e91bf246612ec362810b021a580cb0c888b249617cc02480270ab1476e18b888ca2c32cc41939160947f226c51f5161861a2eec446c4f12ac620243e1888ca0bf478417191609e970974176806b06b2474c3de84c70976497a429c235045a564ca7d47a78dee1b1c075833523b6214c42a91bf0f4e1c14385961b2725251e2798071128d1f369dd8f4b29ae52b21c2c7cd070920362b785631019416e17482e114153b16b7b8ec49e1f3b6c83f828b20c524f62789258840b24f4787820520b53c3e82f8ff49be7514c6f982151e1d514e13d827f1c01514614f9070a88730cc639828b191537ce6f98fcf04363f92a13cbfb0491381e6f88e06a80b4da401c95270e29134626784d10b794ffe286851101294fae81c8e290416421a712d0831c4a082c81a53e98402085c82c53678ca2092a82fc93d03fe3f5282dd05703fa42127e3c37706f2112404b4e459f8e416c70f82191c89416e111821720f9) (ReplayFast.packedGroup 6 0xb0ca2b483783364dfc41b84f11f6a1cc496a9730906f14b49bf96111189066e1b5819a86c726dc5a7912d16ad066e1788837119e27bc1b1819a93df27b45f78b53065e499cb72419b85e2233c39891df033627ba8efc9e7169a28fc5f849ef919e14b446291bd14e627ba462c8c5166920de41b836305e20b74398819b23be2bdc5848ad3162250dc4d351dfa3be29de4f48b4f14ee2fca8efc0e92ea520de1b1831d03360bd417882dd23be1cc437788370a6e48449ba869d268d3ed62969610906f20dc9428fb501ce268a942d2852a3e4dbc4d0551f81ce5d4a41bc53101d2584441b8a73280b4ca45a2419b863a20d408b85230a42145c09682f10a724dd4a43934105ea477ca8495cd0dc21bbc376951f0d5a5bc411a940103360024a02419b81c6066c25696e8aeab2bdc59b8a7317995d4e278806b24fe445ab84c6af25254a165048acd1332039c9425375a2e64dd413849d788e2275a54ed70915391e9637d86c70f4906fe2908511085106e60df81b91a3a07147965751ac2a02bc13580152d915d3e2108234906f2f9c35b88369f6b468457f4ec39d863ed2ba6d737119d5d2e58888c51799515e2959456a94b5294575545788e2515a4f7c9ef2c2226a20dcc1bf037206dc698574984c22cc2ba3cff3050e42ca3d3c6170f4d5d166948d370e0634caba1c4f101ce49fc90d562189e2039cb10921aae833c8413e8f22ae7f2654a09573d843642124ebc47b13ad567eacf9268a62f098498b573b852a3a52b5cd4cb1925520e2328b76a5031bb438a40818a8e520c54896b902ae14740404dff867a37fa84cc66921311b3e3679280ae730dac0f2573780d609847b6573580ca3db2b76c47708214aa624992a8ab4f4654ad35579918a2cdaa59c0d7296515fe0c8823b2af1069e0d3857ea02f069c80b51978402465a4e9c32b13a537be10d8dee86ff16941bf53b1a0464ec2776c28d1dd9325e10d8c96a5e70734b7648298ae620a2024c317009118362ae860c80e313cc0384c93977e324a7dec54725e537be7de8dee86ff19a41bf51c38672470a9c4c52b271147ee18491fa952302b404b8a90ae674daca85821eae6323145e5572f87ae01fab96d1ad1001194e1968652a5a74b4c928572b88ca250ab94c46516cd516e12386988ca71ee4329915923c613fc27e945a897b0c1425e827f26d959d624b90a6a38314b48e0536d8a5a59d49d1529b89ee4a6c7f6513da22a44f488a84710ffe1f6c9b6481988ee11c45ac437386862062044c08906e55ade4da96b713c15c9e427823d08a1127e299849eace714ccb39840ea4d71afc8e944eb8df648ea24fc37d09d61adc935849ead631fac3e94e79a5922ca24cdd175133514c62988e78a9cf5174a51876b0eba12ec3d793248e331c5c38c86f70df61b1c56943ff83e60ffa99ac115266a0064b585335822a5ac499a8009002e0144b7c42e595b20b94514517f88ce45fa551c3cd1545509ea73942700455c966f38d33017a3d92b91c2e115c9367e72e8d9f017a426ab90d6e717195c7e11b823921a1300665a8c01017e3072b34d6691eee0a7c790571d817a030c72c41bf9a463d8c0df8f1e9a573d746ef80bd1a5550664ba941914291e9e29987a6adcf2c7c5398ae2938f29cc56e499b9336271c57253f59a4e3d6405e8dda950b54d4b5a499b950a266a6ffd38f1bfd0dbe1b7806693374fd44cd55778dce34da8f4c2e92dcd14063ed91bf0a01096612c91e92aed5c6e196967aae33185c9835717815a4342b3dd67b09fe042ab8ac467256522560fd831e8a9b28ec44d8aec8587039444a42c185860b021c6c38d0a993f7e0608d5e9cf314cc0864ce1817603046704da9817e36a26d3c06d1479362e6d380b1017e39e2163cfdf1b150b1616282c6ae27116c2388b74ac5f0044b1750c38526430ab88d59b09c9439606882709b1743a46c583bb21c95c2e03f94eb09f200f41f257079c0a3944678802b1c9939f6b8597071cf95c3e01d835eae1b080472753dd8a724f7208dc0ed0235408e1bb837920455c2eb858dae9cfb39f405a9084ae17388405d8e4ea66b004c99a5709801a09c2b83c0c101663a22b82cc7b1962084c613570380d63582312c62502595b766e18e4d093a395aa76d4ed1ac2388405f9084ad9b370c13e8e32a18b3c746ee462980725b72312c135022a056a0e3d0c5210e41cc0e38d608aab18942aa8628ab635b34ad857018b4e000c0c5510b8776442ab7ac3b5091920f6029883ca9af00eca6b56d9809658d22a9c50f0aa5467e287919ea427144490953ef8916534c24650e78a7227ca75ac29521dd325623c8eb48ea31d4464a4fdf9fbe439c1de8d88a73f021c1b84fdf876e0ee46c64eb79dda3f7c13e8eb69ddb09ec1498eeca25705b4895457f8b4e15fc2e3939f27dd59062499640a8a7514c08655b1ab623882a76d6f52db10cd60b394ec86630cc419a89b4adff2e14b7ecadf26522deab57c5472d5d5be69659150adef4b2c0ab56f5818602f472756ef85b61b5432856ed807650eab71c83905ad5b7e021842e84d702bcb4b826a8f4b03ac3d253f3a5164fcab6ed28b00ed5b6667880c1008d5b36b608cf101663412b60c0b7017a36bab54c0e700da222ab53c11701c55a5e02c80aead2b01b451d568f8292056a862d68f1b1a0704862568f838a)))) (q (q (ReplayFast.packedGroup 6 0xcc41b683390e621cd4330843b06721b443b2876300d6294c9b78a1e813f13e40cd831d06620db419c87310e6a198421d86d1013e14dc8e3838f10a60d7c3b2d27123861a94607443bad3a1b440738bf112ca2f1c299847316a21be4087936f062210ec5f3938117b614dc27b8841109645643b2813b013a0ffc3a28bab091a01b491e95911b391d161c795b28cc30c745de853903360cc419c8735297e1cc4368836d06761d143e487e707220e4c42a866110ae53948e18719047658ba42bc39109ee1b4435c960d0de6047c2f792a90d5649c242ac0970cca159c38c43938a7221542a18393027f0dd409f811f289d0e4e1c8969d0da21c6435c94652c1a0e4c06f96b890ab0e4427b86d1012e1c642b386b928ca5834379839301be17bc649818d237202bc0f9824a8fcf1d8c0368b2726de2e823b1c6f701ce1d8c08780670666539a3e4cbbd0da21dc404b809f07221e9e25686b90e31027e1b7809f0ed91dc636883f72b8e51fc89b847d048a0904077842905a208b48b78b0086df2f8c9b78b4c813f027c233836f2c3a5ac45a2476d967a4dbc5e74763a5ce2d123a2c31d177a066c19c87350e621b440738bf112ca2d449b78be709ee0e4438c86b928ca583425686f306f6035c5d585bf09e601b423c876324791c66b4e917c882b497c7ad436d86620c740cd836d082a1c4438c87350e8a14ac88a847123e61ff4400915924660ce436884f101ce2d0c511927123861a9460794c9091a01b4b5491dd21dd1d165e49209166d1c66198831d03364c34a5f441581ce0db4198831d03361b443988b57021e52fc39a8069179a3f6404e8bcd0a562fd423d833912d625b418e819b168629940c691c305b2536caea948886db0cc436887310a5a0c740cd94bf0e6a01a4073921b0ffe173c1b691f30e322cd43e98471168e2d0c27b8a21082a470a38cc52d23e61bdc0cd847b0a5a486c3ff85cf01ce1b443e996611686185c50c810d238613dc20ac6b927721bcc5008041152d0db6296819b063a0cc439894bf0e6a01a490d8801246613c407386d106da2d545e5888f08e21abcb548b43175e303c531436d8da211ec1b686170a5a486c40092330ffe173c3ed84f101ce1b443e98b432cc247545a58a250a0a10548e18fd9151a02c435c94db111642921b6c52d2436200491984f101ce2ce45a191d5111e291c35796a9181e2e521b1c08f1dfd0cc63a2873506620d8c3988b09134e2c44467920915a50d8e39a833106c61cc458586f71346233c1b68af3159e5174420913a86db268c0738b0b1f762b3c07d810f294650bca2e8afb09761dac3b9875d0f5e216c38c86432b8e2e94574436386620d8c39a84f12ac61ffc8df88010a5a233c23d836d13324dbc18891f513425c64357853709ee267c2569211244226741bd80d708210db646784f12ac61ff43f091590dee48243e48acb117a22ec46787ff0b9e0c740cd87d32cc22b3430786170a6e2b2498692a7025a08c41b6948708fa524411f877086c70cc439889a90e6a13c418e819b119e445c23d87fd22b22b54a17832106da01a43b68af886631d14198873114ee1d141b14771847a4fba1b1c73506621cc43b887a706c62a923d3c3310e621e9a3b8c3310e623eec8ef87a71516215442b885924661f9c3b889e5154b29cc4d949e58d8e03a48ec87c9280a2cf4170957f2a191e9eae089ea86c7477c51f87a716650cc63a2833106c61cc439a89f113da445c3fe91e326ad0cc61b189e50e6a1d1437b86c701d213c4296967725a6558c19887ff10020b8499491bf24664d7408089b1135a035c29b84f7229248744d786af293927961b18731063a066c3a289b926520c444f28ca309ee2a9289dc3112e310d8e89d87310e6a0d8a89dc7310a5a03ac896921b237a1ffc17093290fb646fc0af94a716962cb406b853709ee4874a2591490d5e0dec59c84710e6a4a4c5aa436389e204e4896836324962fd2573c47108ee2b9a3a2c31d033659c22a0c5410e8a50ba7dac7e922e6202a506c4f1111d0fbe50684e1075e0fba506d13b08a21484b7b46cf89f21b3a0e4c06b05d649ec8398299039127be18882eb20e5269618882eb2a05260e23c9316918b29cc57448378a5614a4086454b81ba24f219ecb4f161229cc5f942c3a6de2bfa0cdc735063a0b7417882f503360b0c9bf833d1422288c539873114c90cf60ac8115067a152c4678a0f141a13c499d876d8c2e47522a5c8c50a5a13c499d854b0e621ff48f19251148e475219eca09143e28640748cfd2342035c9db8a1c8587066c18e82f505e20b741618a5d1422288c4c080e9021e0cbc91388ab134a035c3b6915914ae48cc3fe89f5222a28ec8a48a4485870bd417882c3141e25f48e78a1e85870bc417a84f10a5a0b74ab187fd22b20b0c19e897101ce043cba18311027602dc598433d89e214b496991bd0e62260a161ca0912e644b43988a2483370cf4178819b169e2c24539873117e5066e0cd833d26fe056417882dd106e2bdc161974c906f0bc40cd937f067a20dc53987312e9520deabc8ad2867b066c41b833d05e2231446588cd26de5b8457f48c58e6229cc9a2896512c65b845f3433d906e066c9bf8b4d166609840ac873116a24a8419e9717167920de0cd937f02b20bc418e82dd106e233c46283112e91231656497370587) (q (ReplayFast.packedGroup 6 0x202492387c30f9e05c427b80070a6e1c44a32921d06ea010406b80df05ce541c1ac42e7877e13c4ab187fd23c6517c4009233022a22941748317111a5aac08042d3800e0efc27887cf02e21c4437d832709ee094c9d7852d05a6470464d86bf0d5e0b741738880914f229c53988a486b3139c0798007077e0bb4a4f835b0642596c3a18a7d013a11941ac499185d203749c3498fa75e0d724bcc4e90a5249a4400923325211f3e1df911d0ffe173c3e982528ee74ba41df475d81ba43ea30ad38f15224342261d60909cd0efe30a83bf000e2a0419184c314dd18561df800715020c2426182e914de0d5c07482690f721ef43d1923323f20acc4fa84bb030a2a6c32080db2c1213e406b80dd00ca139c0b885ed0a6e082450386e703c1130e1df80070c2a130c4c843bf877e29bc540873114e62af21dfc33b13220efc3988abc8cd71abc8f344c38676001c54082e904a60c3437c8349063e19ac55e832723a60d5c26387bb0f7a46fc9198b0702e213dc91d80d714021abcaa789f509862a82335c30d26de05c439784f70a6e1b442a3866b20e60bcc27386e92e0519ae1318ab88c2b4b2454044c3a2922a6a1dfc3bf02e2130caf1825289870efc1a4861505e20c1ca5f43bf877e094c1888a80877f13dc07383bf000e0cb4174916906ae13fc28287bb247646fc06b8a010d5e479c12943bf95020ccc12986f709ee14dc10486d101ce019c3d8945d29461dcc13387cf0eba210425d84c310b61c5c4bc86af0d72457c383853315420efc4a280d702020bac8e184e6877f0dec39a8ab9070e19ac33483bf153525e617884f714021fa4092836108711da6296830d0ed10c1627f84fd06091f96a5482528b031f942c0492588ca13c4ae192a2917b01b49ed84772e5905c60b88ab090cb11941c08809248e226c1ac417194fe21944c78171000e0cec53688bd14e62ada45ed30502e313c4432898f02e20c84191832714da2adc079965b0e862aa404e8465110a0e04404924706b21dbc174892515650d66273949f266505c627883590f721f048f1920d222a445c9ed838124d204345598a9908ca13f455481712b8e54ec55b4359861221944c7835706b20b8ca4f889b14d922163dc87c10fc248349fc48818de650ac273486584a64c549828a7f064a2bd4129485590aa19e242bc3cd07b61392030c061058919d633a9095213a19ac84f467590ae19d433790a290af426484b4679a1fe19cc33c910890ab19c433d91048fcf1f9c05980bb1c811f9e74380c11b591f36b9d8e9c8f9307fc6dd849d1c211ebe10b820b1d92127481a478787f210b23b5c2891e45031e12d80c68ecb082c81947639bae37741088dd08e8b3d640e28d268413451c10445e59e3a4f5486245498c3215222edcab52bd51706278852d2c425d0c1478297238110ee286958687272d44585934517cd0db63e9810c8663003401080cf2dc50c767758eed051e09e475941c98bb607942e085e483374eec11a40fb972610ea04fc73506620cec07d809f13d21b44442831d033627b488b88010f0e48cc19c81c90f5e0cc419d809f01f61b440cd8339031a0b6407780e509a649c44f484f1063a0db44e7806d247a45bc44591dd01ae44c46c9436d863a2ef4368819b067206349388c0f224a44aa0e4c47b0da22604035826105d6072493d8d5f20f214a406b807f07ae513c4f140fb8e6a027c19880fb07260cec4f3887d0da20c740cd87af06da25f21c9c3310676027c07d89e70da20c740cd8731067252fc5de836d12fa063493882d901de26cc8e1916f26de157c2b38c0f13be1d8c1c9436d84c227bc4d940fb8e8a13c42968331063a066c934880124661e1c19c86d1013e0cec07d85711102275c0e491c310c903ee3a283310da2027c19d831d03361ebc1b689b512fe275c175831100d603ec6668d770a6e13dc374436d86621b443a287af03360c74278852d24d21ffc8df8731013e0cec4eb836d0eca1dac24687a68f5f066c18e83392d3a49c48e191b904de536c118823503e64e0a3d3c19f00d629e23b2c4f10a5a49a440092330f0e1ffc8df83390da207243b2876b92f244ec4b941c984c207245a181852ae51d16278852d24d21ffc2e78731013e1dac198833b11021d143b8c7d313c11dae29c84f10a5a0cc493487ff237e173c398809f06761dac1ba888922021bdc30787d30e0a21e43578fec8ed7027c398847b0a7213c4198831d03361b4419d8745243e26c444791d50d5e183c11a89a512f6303c8c995f08e8b0cc418e8bbd033652fc19c86d106760e443a287190726159c3b1c85710a91d161c8831d177a066c19c86d10f4d0db6278833b13ae276c30b91d5137103ee4da8ae113c1027e04f836d01f62ea4279806d0e622fcc5a7866181ce4c9a07dc09f06da0cc4073819b0e6a2fbc3988bf30da2257c4b08661178a2d3c08786fb06665174a51806701f61d743f584bb0ed62f643d78745264a2f94035965114ba1abc607466183360c7419c873517de1cc45f98539169e1dc419980fb17b110ee64a8ba708da2f0a09fd65314f1027e330819b06620ce439a873106da10ec04f819b063a0ce439a86d10fce14dc27b88530f9a465493891c30d4a519204fc19b063a0cc419c969d297e1cc4368809f0a861d8c29b813f0e8b533c077838f0e8a532c1ff47638336) (ReplayFast.packedGroup 6 0x57d440092330042007c1ba872b123a2554a2782e901ae2bac67e850327422352395c86909e257d440188311012491c3ff91bf08f6008400f83750c2e11d448882631d3e19fc2df8643177e0274064926d0f9d11d61ba94650d5e1c1438386f908ea23822b9c09706ea0de429c934a804313e427b801f0042245448889070a52201c3ff85cf0ae31f4c48e402189f2008449684f712a6257429488070ffe173c3e98966804313e427b801f012e0ddc131877302b61f3c2b8892b08f6447440188310042518c307932f0cfd008600880210ae6590c54890228ae313e400f877302b6004400c807909a601b423c85712c861bbc6cc45718ae60044010853926322a4404b83790ada15c41bb84510e861cac38047cf812e0de41bb892712a201b423c91171eda200c04e883108a2408c321848d0cfe183ca31477384c6004400c84f900f213dc3b99241124d1dce37284f72c52004400c84f900f20dd4377877305d23a723b9c773093a5b6c7be4773aa323e1a3b7c6f720bd1846183911710121f0cac445e3848208c2283d65b02b5139e00f80110ada158431c9199063e087a00fc09f0022008400f801909ce50e404f8007002215848cc820689cf027c2b685610c7e0b4c31c447586120c5c47f421f843e001a118ce170462001a1dfcfcf1fb60a2c758433b906e490a182c34713363d72169c09704a711fc32b8fc684673d24ad68f5a82e308cc42e800681131514a9b4069864609a41ab87b90f821eb4906830524d1001e3b78007077e0b4c129852d00d213c4ab187fd0ffe20042e791bf24b61f4c0b8853709ee082439888b9150e1dcc37c91f505ba0bac170961b0d5e1ac435a829509ce29d450094650e6a1b4419d8cf5024a2b04a7a85e3132e2a7c94a8c471ba21844283847501124a6a3b9c253077e13c4ab187ff0b9e1f4c0b88801246646fc2968069150e47d43578a0101ae529c080899701d20cec53a476fa39a0b4a335c1230e75130e17995b686b314b458742d386b2001c398806905a60d640038a8704a601a419d899701ce043c1df84f12ac61ff48ac813b013a230c55786f90986220454f44c3877e01a489b8aa708e251cca7a91d486b3130c1ac83bf09e2094c174865393f2558a261c4c301ce0d641df84f1104a499c33582d286b30b4c329832506b2200440492330f8619ae0348a87077e13c4073810509ce1dbc54182e9275e5522329c4c3077e13c4329866b132657d440487c304a60c34ac4466b80d21cbc4cb465386420efc16980f30e86027427880690ca6596c4328aae8ca70efc16984f10ca6094cab1830d10121f0c3b9866b06b91dce3b7949e8ca70b4c32987731136527a3b9c321077e03cc3a1809d0ee6596c5558465110a24323b9c3bf09e257d440487c31219194e33582d289870b4c0348a87130e194c261866b85ba0bb498094488ca701a4543949f04c61dbc54144c386b220243e1898e86b30efc278835885df14dc4198a0085a70efc27882d30f8248341ac42d385de0b4c00384c3077e094cb1b82e3275e55243978a828987299c17782d3000e0efc129852d061a0efc3978851119d0bbe169806914ea01a400382e3077e03a41778aa71a2e035c312853709850bbe034800705c60efc074815f153e13c41299563100248cc9aa80d722924ca40b842d380d20bbc39882d289870efc27884c285a70efc27882d309874ce40b84411900248cc173c0e926450b4e0348a8705a614dc27b937504124d1c3738e1a85a701a416982e705df1cc453a42e7877e4c341df806905ce44543fe915911561cc454342e7877e29ec8de825285a705640348731132d01a603482d305ce0efa034c7cf02e214dc27b80690d5e487406b841104120b4c1df82f104a614b4a53962105d60194adb84e680d30b4c1df806905cf0bbc27382eb00d60b9cba142ef84a6104417a82d3077e44b43e781710a6e13dc10486f70b820194036922914d501a61df84f108221f3c0b8853709ee0824169806905e2094c37b85c1238201ac18384e724721b8c177441185a60efc00386530fc90e16329832d06ad0b4e16983bf0986262c03693db0ffe20048df92330822094c06b852d0dee03f41c2961b05d2505439a800688230efc27887cf02e213dc335438585a626341df84f10986262c03693db100248cc06d898508ee01a43e781710a6e124c208927b06f60e147f6944b09ee1b449b280e11a3a312441f44c3877e13c416987cf02e21dcc4c684c309591dce16987cf02e213d41df84f10a5644543ff8801237e48cc33580d724f6139c365898519ea1abc12991f5130d1b2e1708cfc8cd70b4c3e781710a6e0efc90e84c38d5e19ac129406984a60efc169806909e21f3c0b885372ac6200491984f70412130c3b986af243a484406b812506f649ec3f496ed09ce262c67a8c0f0d9647da261c2d300d20efc2789563100248cc0ad82f105ea130c4c24773877e0b4c03484f10cd7223c4c3406984a619ac0038069077e14b437b912d0b8201ac27391a90ee501a61df87110cd601a43e781710a6e13dc90e94650082082400386f7077e1704032806b09ce2a5cb9c488180da1702335c2d32c7d0d66ab1825285cf14b412942d385a60cec3e78171114e053e0ac8115029e025cb7042d385a6094c00383bf09e214b4ab187ff237e19ac1df84f12ac6))) (q (ReplayFast.packedGroup 6 0xd5600f80d7034a0d540ae8029024a048c275840725da478439788d689d7007c06b81a5005258dc203401f834a0d54183802909d6156437b852d060e05ac0b384f124d247043ff86af237e5864307801f045f08bc00345598a5a13c493487ff0b9e1f4c4ab837726da24022a0c4f105d2434a275c72f02b9068618381a0834b23f401492c9034a220a1aac54111fa0d54964888286ab150447e835501ae0574184855911a61b4428180f32b4225ac174832109d515663978a7312d51506014835501ae101c18b816702da13c49b686af06ea4d1a203c31705d213c4ab18801101248cc3e1810126aa0d5c07288bb0642101a1bcc0d705d2529a1aac16702da0c7416942a1ad4a1f020d0c2e9054105760d08317005214b40ae885111f10a861ab931f0f81068647e815d805206840ae81a5861213c4174806911a6140c079833f12d6568437d832724d505760d08029061a14b4278963705d2558c64d880902ba1f0c281966304c6233a0d0d2c90052220cb46887f05d213c4b1b95630ca6219c40483212d3a1f0c179955b10c505764b4830909e201a446b80f30da2568419092ce82071564afa4029834211fc01482630e5e256a014c1a108fe150443d88f312be140c465832304d21be41bc82e910c20574854835509fe1ee43dd87bd0f461eb43ce91bf24660acc1808b0723fa1c2c4a686af0d621ad42fb853709ee487439780d701d247e44ad82a109761b24ac08103102206943be80288a834b2447945038db205a40b6834301e60b6a169c16702da0b4a260c3c9076511fe0fe891285a70b4c77544758612482a203c6d12b410de618b895e86ef1abcb7d41a183fa06840b5816706ee001c11788f312c6244c307895f06f224d4319873686f30c5c983884123c6494446592ef259221ea1bbc1a102d6059c6dc401f82d6059c0b6801e834306841bac12506e906864b1895f0dee07f4489831703421b9cb5a96fb12990c763738ef485a7059c0b68253863a3ada0d0c1fd1226257c18b81a111960ba4b4e88f322c60cfc43d41a183fa059c0b4816d05a60c841ba83071226258c16f895f28be216c3e1835511e609a47ee901d0342094a1bac16b02ce54249b5800685a707f40b689130f3623ca129c16702d22274129873683fb07f41b0809f02d605a4169880d04950b4e04f800702d6059c10342538bd207720fec09f000e15bc0b581670ac6217439a8638828302744a14097802205ac9984085a78608c2010c40d0219007e0fe93c905164f3a00cc09f000e0da44ac401180420b4c0428021126e0064008872f12c900660428960802321a4042801f004213044958011003201e448a806d08da367437b83750d2a20a443e815b065a34b45fc8d33080e150447b4085804220a401084c1003e0214483847700da05042968011003201e404b837502b621c46968d2f2c4211fc06b944f28890216278814104a6558c0428809248e0084260801f1052025c1bc83772a4a0274008801900f20dd40ad887300da11dc16989fd018a34b443a8695081a34ca129c141003e094c29680210982025c1bc8377126224840368477274a1ff44049159248e549404e86b310522224ba1834f2c05094e397802082830504010872f12d90506010809704a605041ba847509ee140c49d93a1289e235406b86ca88eb11d4278883724d220049198021098215844918991021915860a080210ac220a443c45618022006401084c100f2007c1ba856100da0df4696882902b51586010892f0983025c1ba949288eb0504010801f105221c20a0c01f123a0216278832d263e510442c87170c863f1c5df8453013a13041c04021803e0dd40108085123225742b6856104ba227c23a8939222a200491985710bda1cfc032857312a603740a0457386ea513c06b81408ae32574008801900f212344fe892c88eb021400f891912ba15b42b99463125a183c4b3806d26fa1ffc8df84752022254a2b6c47108ee24e42b9892c8ac302144ae801f1232259c9be84e790120ba418b9200810b1cac276856108f657d43ff88030b9e20c42b6860f09ce021433f85730c862efc04e8f6d0fa6217a273c5610e5613b4afa87ff0b9e007c273456d8ac21cac27695f50ffe173c00f9463010a139e1318570810b158439584ed2bea2024923852908f6139c0fd856d0eb2190cacf85790f9e032c064809d010a408c24683b5104a0dc43f24825881a1f9606e92cc8f9f158423d872b09da14a43ac86432b3e16fc2b6802106ea0194036873f1246185c49747598ada158401083751f8e2efc246809d1eda5cdc032873f0bda225c30b88a08adb158439584ed2bea200c418847b06ea3a7c33f85bf0c863f1c5df9655013a5cd22b0c01f06ea245413187cf0ac2518c3f2893710962124239875910621a0c33f85bf0c863f1c5df916b2ca9158600f891504c6209446688f70ada158419188b7125615cc31b4825803e245401093a110fa4b2447b47e5803e2454a31893712c22f8447b47cf8c1e518c49b861712c11cae00f83750e5624544a8896128ca14dc35782e9062e55243dd91bf0e0e523c3079101126d1cae00f84f12bea1ffc40091bf24661caca3185730c1e1f9448882630f9d1f9600f8375128a035c23a891d10be050223ac52d08e91cae00f872b121224ec3b9c52d05d20c5ca5c472b89e2) (q (ReplayFast.packedGroup 6 0xd141b7849506ae13dc09287b90f7628043d691bf0d5e231a470c8cb119e2d348e78bee91af232c4678b4d17de234c46588cf11762fc45a6826911862e0c16f8bef062e0d1485990bf06de58148b986ef1401235642d8a0091a7473c4f348cb969a22ec5f88bef12b60d0446589e701e61d0c1b780a1014e216c466c537068213dca258a010b361b9c35c888691974b245c148c397060c8c5a648bf952221e245dc7110e6d22e684d8ee3053e3f52453c86f0de522963e482831d92082c6de48a1850636ea44fcdd70432379a3e4c7c91c3a07fc70447c9842e082c81647af99421ebca3c96dd04023b3c24e90548f5f1ebc3e48dce913b1a148b78602883310647e18fcd04fe3f1244bc3691ea50226368883905b10046008808885df004417741c98022072238cc0110e31224e00894ca87df00441f7488d80224ef2444c0111bfd221e008973e91070044a09457f802215fa1c6c01107192206008942690fb0044b71487b80225aba43cc0112df121d600896f690e70044a5d487180225002437c011246121ae00892d090d30044549478f80221e3a433c0112409219600892ca90c70044ace45e180221782430c0112ae1217e00895fe90bb0044a96485b8022524241cc01110711c3e008870e8f9700443e5411d8022047242cc011247d196600886589067004441946d780221b5a424c011244920fe00891549043004441048298022450a2bac0110ae9008e0088022904b427484382231c51085610a8e008f37156c2ae81f9002606720b2c1650109087e11a821e8bdf17bc75a8ff48bdf0a34148900886b30bac82d431f876a17ba16bc0110a6e564c2498361003e513c9568737283e0b5cb02916f269203bc37f8721244a16e489542d786c214dca0f831f05ae20a4a8042d78022513c21093e7129245241b0941f0dba1cdc95686b90d5e14dc249801f045250049df82d7104a138441f85b700be4ae48a187d51dfe04bc39087cd0f3606441ac479b96c22d7c5ba845f17050d663cd88cf04be2844507835912e120fe27086e30dba16f438f8eff1053048430148258022124c00f96410b7216d41d891431dfe1c8412542d792921cdc2499289104a16e416b4825802214dc00f80f52286056c09747cd80221394b578145227d1a1634287cd05265b5a3e6cf87053e3c8a301c7cd0c065d023e6ce9b1d3a09ec74a46858f9a3aaa2b1c5950fa1137626e8c7719aa0a2465e44dd89ba4e5c64544dd84f60a5466444a99e0a12a4b0f44a58e6e0d8604f8369094a485c3008361000e36e43428562894b137404f8007094a0da46dc44a5813e35641b480190a725b2c26e800724e6129465583559d960d5430d44dd813e356400c860125c21cc4300809f0a72542c38091530de6135c26e91289023204472482891c61204613d82951c79203600892cb22350d5614b828b06a9186e7d588ac8ac74e4412544198832414413d904688330a54144904085a70d9c17b42a9802215ac00f961f29221f3a048c09110690066169809f000e0da4b69841900320aa4a6a809f02ca0d9c663836124e2158c16942a9813e001c169801902ca0d9c663836124e2186c20c9147222207e415488d926c10aa607d848d25ae086c72c8e41055238da3f2d5df1eb11a7e1458f868407080c34f827d1bde3b2234fcecd1c11080e6f88203041e09f470e441986d20064169809f26ca4d8c8a3859d0016027c00387cf0d3d0b4e04f8019228e1064003836705a616749b2936304da002c3e781f90e7f32bc3f2827d0e7d1f3e2b5944f0d791cae39587cf215e0a2c86d42d386ce0da420c8f8305a60da420c880d052e3a9a406c36929f91f3e395829704fa42f2169c0190832027c0038cd30f9e0b4c3f2827f214a397c10090608fcb41bc71d820120890b4e00c809f2222334c39e836106ce106442781f9011a1f9412894b728463b5c0f08d9b05a602dc96b47e58abe156c09581230fca1c0433284cd0a862f0426b86c08fcb1514331871f0912078466d86c08f9f0d9c1b484191f051d6613e8e3a8e7f37c476a472b9e323bcc13f8efc8ac7027c003861b0ac60b84456821b1db5186e467861b0c322bda38bc48d01f64f9a358c4f7289e2a8cad44573a71a51ea110d4331849085610a8221214a084c10a45718a12145c097456d8d8231bc60b4019883200622b1c09f01ba514a2b0cc7f190214922accebf043651ea275cc6d190e305210ace5f042a38ba203d2e51be63f047f78e49051237d21bccfe3201209fc7f54355a7a2418a169c09f000e10647488db3043639fa0f0c1fd03c2116c2328bc283fb119c239847b176507865eb84711769069600f92fd01aa2a420aec0392b7500a6955842a803f07f400f815d10de00a4278891b05a6078406e890f09ee280435781a485a7007c0fe815d10de00a448d80d703c313c4ab187fd1002478c91981e107ea22fa0f0c16902da1b4428180f3123e0b5cad082dd064252f4080415d803e07f4014891b0a5a059c0b4815d01ae486ca53962110020b74175806524b648cc44981e10b7e17a42f68917128e24120aec91b02ba039c8d0890f09ee280435784f1034b223c46e415d89e2246c0b3816d05ba0b8416988a3117e0c1c357969d064251048e0401f803e0694014835502ba0de48f0886a82bb00a41aa801f034a05741bc872f110d) (ReplayFast.packedGroup 6 0x19ac229822908e211b422d89cb17324eb40568b271756093c19f88c4896f027c25b84bf08e250fa25fc4b7013e19ac4cb8453003e11c45c285e708b62dd48a792b7074e481c052851913822c6c43984f90e5e526c93c96a1170e00f441c8a3f15bd12de04f866b132e1054229860f003e0c1c5b78b6b0a5a20642328b67229e4adc90380ab014a0fc44de8939162a0434af38863096e12fa4cbc991298a265c4ce95c708f62db24cec98d2905265e0a78b6b2b8e26324c9d36f16f5262e23d8477139919ae04f898b0cd6195c39b499188e211cc0a7498b8cd6190c307809f13162644238972908ca0c1c2388bb717722cbc29686f713252646335898b13221a1c0a74993864e468a4c8c5fb0cce53e4332498b8cd6105404f8736930b124c27b894910f519ae00f85450cc6195438f8985214e4f8c4c5866b131d25f64be80eb1459263e23d84670edb1db45ec498d88f6119c5ba466b892e13dc29a866a9317125c2a2860f0a72262c27b866b8d72487433592109317053c4c38bd1029e0c1c49c498788ca2f724c2c33903c125c6b5b89ec925f11ec472c467119b27740758b7490c327540758b6a90a33efc756828b1f6d1f666868d3c8c23398c73a82871d01140614b962a895b1f947c140eba59203aa1a4c6910e6d0686183925c8277288c9ca8a1c82171ee43dd915923c646fc8eb8ca4820347242cb836e81d704ec080810b095a03ac00f830705d206841c2832106922d5c5a98ad3166e14ac88a94a51012035c3e1955b09ee23345118a0101de0bcc8b792708693068417484f1069203ac09c801f060e5804a53880901ae1f0c28086111716233c27b944f14021abc2cd86b923821bd44304611864203ac1a4801f060e556c30b964d1592286446682f309ee03bca6f92708a0358043ff91bf05d2529c06b830706ee1c1a256c10b02020d2409d8307125e20dc428410b82020d2409d80eb0272007c17481a1064218445c588cf16a624bca5380d711ca0e44b0686b910c1040609d8307169e053c07382e91d762d14080810b06ae13fc28287bb0f7a48b48df92330c2e1c2459986af2c1a12b406b958b164d04061a48b4f01ce3aec5a2853709260ba40a780eb159e007c18383212a62151427b897109f6190c3318867167a519490e837b0082035c3608101166612b41fd8b270faa20e40388ca7143d040630b84590fb2140425c875f020125c636c83070dea1bf44728b330a66185c385884d0f86556c8668a1e91cb1bfc37e86d9003e0e4485388830e32066437386ed0b7a583427080df22f104ee3978349027654c4472413b8e5e25c41a488950272007c18381a1065a45d45ab84f101ce0ba44bc9601294e2d2c3fe80d709ee4564a278a010d5e166c35c91c10ca2141409d809d04a2093c0cc81f50ae925c619081a111cb0c1c5a888f111ea59ec5a747a592f22b32075c97125922d3c16f80eb0f4a0ca4183872f029e098c472954902162c9c3dc84ff2e2a48b459e86172b922cca3d2c2df060e26143d283852c662d3a4c2c97116a2473c5f94971860e4cf24b6c59b2c9e1c6c42b496b803e08a4af0878e8783200492d87fd0fc201b4ad183a125ba0f024b4c4f125491f3e3e781f892cf0384249885b10f2017443d4965824a037c5489150929303844a4496387425ab24b0d3132c2e02c4713495f8c0e07e24aec59905e1256e2ce86e70dc6078c01d863090ab166441146838d0634ec1c04679802a21ac13846758cea215433b867892af21bcb2049558b7a15d24a9d0811c96080482949518afa0edc2d295da929b07cc04a494789ee540249dc115106924e688e86b72a8524de29c93a692630174011492f963a25e45a348c38c6a1b020fdc1fb118505960fd8164925b07ec663479b83f61e6a411c1fb10450ffe0fd95dc810b07ec042400787fe001a495c1fb2e65066e0cd8006924f591c0034923ae9e001a04fc09f000d2486ad38006923f07ecb93491d83f65632440c881000d246e0fd8d58923356bc003487390e6001a438c871000d245e0fd94d0922b2ef4003491383f6488a488c1fb2c45243e0fd9692921b07ec90b490983f62f7a483c1fb2a1524060fd928e8f1f1e3c00348ff83f6569247ec1fb231523e60fd96c482ef07ec0bb48f783f6584a479c1fb21912386ab2800691af547400348d3abf6001a465c1fb26c523260fd92e0918f07eca8b48bb83f652120bfc1fb02fd214e90a8006909f07ec9e147b183f64cb239ec1fb26c918fe0fd873c8c7307ec8bb463583f6213a136c1fb04d918ce0fd91ae8c5f18bc003422b8456001a0b9c173000d18c60fd9198845308a40034227844e001a112c225000d07d60fa800683e707cc00341f783ee001a316c62d000d1056319800686df07ec31f41f983f607e211ac235000d0ce631a800682eb05d400343338c62001a0bcc179000d08b6116800685e307ec31c4209a30e214c003414f841222ec0a788c913ce233c1b78bf105e22d340a788cf17de22ec04f800706260ccc3d8841504ce0ce412a927114b50dbe39888ba841322ec0a788c913ce2fbc18380190a722d341b7836706d21cc445d814f119e027c19c8bf106661ec427b82092795053e45d8b4d17de256c9a28be3029e234a461d4cd049522ee45d8bf117062fbc18b88cb119e0b7c4618b4d0df209a446b88e113ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159ca7886f5024a127c2a3860f003e0c1c127809d028a06940228393099e0e7c1d983c91402367419d87fd0ffe20243f091bf0f8657dc25a86d306b90e4e4ab930909f255421b6c229067e127c07983330c5a061409f8547089a183c00f809f022a04a409287430142100c1b6896b0496159c24b818d0a4a1bd442494f1058b02742a383070dde2804162833b073e1ff43ff88090fc246fc3e195f70726068425acb79256a2dba1c9ca452aae293a1b6c2452ddd0616114801f0726061419f80f30576092c25a83330ca2125c355812906d912d60c2833f04520e4c15d824b0492050c05080ad0bf653e43328ff1025252c20c2c393027e1134114809f0309127e32b8b68830b585416e82670a8e0c1cb02827122e609cc8728129001a15aca6d86ab0d524dec39792790cae02b497a8743049a12d41908185106e490c3fe88090f461f0c159835715b22b945718add093e2b5a1c9c547045208ac04f839304e209cc08a8129002a00342b3856b29b61aac9bd8657015a13bca39824d00f206741a481e487270cfc07989950a8e1134115801f1fe2045409481250e864724b2d80a10806149435582770e0215d43c7800d2ade165424494eb1b3a1b4c0ab436d849609240a192f082bb3d846f180b31ce1055e7ea909b052a41e209fc36d02ba183c09f8345067e0e4a09fc4b702ba0db40ab8115015a121c0508547089a08ac25f8ff1027e16dc07992ed25fa04a48e484030a4a1aac13b800d13fe3674369cd9f017a37ec14f8dc88b6f183c1c982730dfa536c36986870e5904fe25b815d02ae02b4243844d04563f5484d829f1dc604fc44d9172897f12dc04f815d06da055c0568487089a08ac30784bf25de0e4c7d3872f029e5bfc1318fd5051241aa25fc4bf096e05741b68157022a02b424395510a8e1134114822b0c1e04a4092814527ce0694022807f03a2092c2fd83970b6e1c7c2b0470d85120a7c77845618a4a1584661828919b916de08a83930e023ef416d44bf896e05741b681572aa208ac3079127072603cc97e81a5267e011225bc15d06da055c08a80a1014e02b4aa885470c1e587c78285950552536c35184030e5e14941c9812925d9055e08a8761022a0db40ae844d045208ac3078393068a13bc25f920302ae0924868848701e243945fd81250e2e12860e8846192c236721c9c09f07262e145d48bc509422f921c9c53107250db627b8229003e14dc0ae836d08c20d142498547022a4724a8084b7024a051c50095a929e2002c77f84030cae09342dc86b90f1d12de99a8abe88c304542a3801f10b2093c0ab8249024a134c2db82ee86db124c2a3809f022a14dc8e4801f045202b405380a110b6100c09794dd1dfe5a3c0a2863709ee124c50086a30666565c3c7415d86da151c226822b013e0454230866b096e14cc27c8547022a19ac25b94db2c3e057419f80f32cb64bf4244889b2a7a22e20aec547022a19aca6d860f04e60e4c1a284ef091205749f382f70d9a4dc42ae954128e2138403a81a50e8505761a2801f024a4bf40aa84e102b919ae29b84f52a0112de5a78b8529b6053c5f284b7161209cc13483230cd60d1419e466b84c6419a25bcb85029e0cfc07992fd2cb6098c24480dd1dc511861b68461096e2f943978b4f013e2e145f98327067a0cfc07992fd01ba3b7c44d9546896f183c04f8533096e1cbc1c944b7813e183c19f84b70caa54e437e896a896f538433584b716f519aea708533060e0ba425b8be70e1621343e1966f168912de29983070d6e4d34b284393860e0e4cb7e96191082478ca2f82c385862b3a230d2070c5a04541b6844d0452007c04f84f5071e118425b80130036025443583f1097e1c345c28adf05c219aa386c229097e1134174833d0cd75384299838f09ea126c1da860f060e19ac35796730e1a0dec423915b0f3e035c09282a50706067c03b8abe8cd714cc29b860f060e48441bd87df081d12fe32a920286db151c307801f013e2dac5e2811516661be41b684930a6e13d41c791c92a02118490384b7003621ac57996330e5e2f1a25bc537022a151c00f8879080621d40928eff068a53c490e44618a8e045429b84f52a02124c8e480ad014e0284201886286db0c1c08685310d6e1c3442587f106d91136114809f0cd612dc25f844d103221845e28b330df223145d981e108c218b45c888cd014e028420188630fde0432431c547022a007c249838f10c63bfc43286a30d9e1e3a466c24f24060cfc5e38a7315e523164308453060e44d49d680ad17222f1c1278327067e23445794819889a12dc075866b08a6027c20a814f08f2119c40c88e52b8e272a40cd47717321db400f84f512920e1c8a4883b024a037c45f444d897e1134307830708f611944628415130e206459f48c588ca183c1838bb710322cba226c4bf096e19ac2298229060e231489a93ad015a093c226833f08ee2b9c5788b94918b12dc075866b118a262cae389d6918b12fc25b80eb0c1e0c1c20a89d9135e206627895e6897f11c4239814f0e5e027c239814f08b612dc3078307097e2f644668bdb0a665864420884d23c61f0ca2f8afb1136068452544bf897e12dc075866b08a6183c00f8307229e4adc1d39207014a14644f489eb0a66586442091e310e613e42f3949b24f25a84a2f803d1072268a25fc4b701d6) (ReplayFast.packedGroup 6 0x5834377801f067218bc36b8545080a1134114822b06da0aec15e83330492240c853849704de1394369844715220ed41c5803682af027c08d84150dde1b9c00f83390c5e1cdc36b8545045208ac254871f214e197c331952b092e4de439d856102ae09147f395f903a2063c02283e9004603440f54561884648aa0abc09f0236105439b8545003e0ce425490a7092e1c7c373952b26f21cec331865f0dde18bc36b8405089a08a4115827121ca14e400a84e50a4a0ecc20e83b5120600de01b8dfb1f92400c8049001010e15ec1b84037806e055c78544a98236027c20a86e72c1a1bbc00f83390c5e1cdc36b8545089a08a411584a9049609343908345027e15842d8862d06da10fc8b3462d8a724de4b2b89f300365d422d8c01f0ac216f4272887121ca49ba2b0c4d5092e16f443844a98236027c20a87370a72007c19c862f0dae12a428d851d0e5a04bc25bc34502b512a608d809f082a1cdc29c86ef0dce007c19c862f0dae151425484e10b7622d4438884903a249bc396937904863244292873b03d610741f444a98236027c20a86ef0dce007c19c862f0e6e1b5c2a284e521ca449c438819105a511869f3960505250e4e3528df8827f077c25b411b827e1a1c08d4157853e43f208dc157072608a4199917302350cce15d82b904950b1614f8ea2823704fc34a813f07260b1439786a502361134115809f09510b160ab8393027e0ccc114801f013e1e3c69c936712d60b120abc393027e0ccc00f815708c21f4435284f70f1e194443986911a9a581429b8199298647fa230c393027e113411586950526033c13b8157045204fc343822b089a1a541498393013e50c4230429385263af480482971fd50a4e1498f13052a3bea149c293053e435a254c99b068e43e4783829f1ff91186985801f019e00e401186ab092e45cc360808f049e0b241264157827e1a441c98267027e0ccc08d844d0456007c0f286950d0e35c443981570fa21a943c78d4d2c0a45bca278199001a530c95d41578456027c379815709ee11843694393827e1a541c944a5933634aa1c9c22b089a12949f386e7072512960928393089a08ac3739336872708ac226836d072604947954393845611342b041a5834a37ec7e48fd52006401c0438c82827f0e4c376809f0e6e12a41c984a5027e1134114822b0e221514373836d0b6231fc6fd8fc91faa400c0438c83200e1c7c36045b1889a04fc25283930dce08ac2b0c36d024a0692254c4a5027e1134115809f0a1a146428985212396165439b836d0a421434289839305ba046c226860f0dc2251c25444b78e2a1b4a254c5210a3e1464286809f26c252c4a9c872d064219aa1c9c4a5027e11341158393266d1296a6d813f045612dcb4d85fd0bfe15843168123094a151436084a909b9158637684b78ac212dc09f811b089a08a4115809f0c1e0c1c39b86cd0e1a092c9b8872d296a0634246815b0b2e1bd4a3e8c0f11b2035c16e866b0f3e16dc92b85310e16212c906833b0b611e7e07595b92dfe1c5e29494a48e1b1cdc2a2860f06420d0438682dd0dce1bbc3358a010a6e048c4a3466b8cd603acb7f833b0ffa4564a208c2d285e5984a99466b8cd616da386c6cd0a8a536c316812b0246251cb0f96430de519ae18391eb0b6116de2db89c48ac312dc09f811b0456027c2b0866a8da725f436980eb146228ac5708a148da726044bd8ae112e519aea6d815b0cd60bdc316466ba8fa54e439b462d91461b9416b961e8ac3158424645b793564dbc4df45b193d2277c9b789b28ac726044bd936f12e5158609184890a8619ac9af86292ca912fe36c82da896f027c39b8663091112d62d585b10495127e24f8fff05163f8224fc29f2a45050e7778eb905123c2209fc13f093e046c114822b013e536c8ae9513279a158c0a18277003651f42b88ff10e6e1b4427d86630d0a0aec377826b049112865278a1b26de292224fc11b013e056a230c1c51fad050e1a08736827f536c139411b827e050c08d94db25de09ca08dc6950d22199c0a1813f089a08ac977960504e245cc9c7811b04863cac24f829f1d8e37240d38f1086db11848048fe305163af2162c19105ed050e04f822b089a04fc0a180ad01424eac2a3836d0e6e18b434a82c51e0a1b9ca7886c127cd127e72e9103034e40aa230c70d21760a1c78942c5889a08ac162436d827e08ac2268143015a0d1439786cd091252d4162cf2b034b3dc41448fa6830b0f4443d4143813e04fc9758143045243441a2873705ee1a1c12681d1157d050e04f822b027e43441a28737089a1a5499b413f889a08a4115809f030a0db409f812102861224277873682870e4c0a183450e6d050e3b082f70942092209fc0ad01424eac115844d030a0db42448393028605140a4813f0a8e08a404f8129024a06942b08f050a4906960d280a129b6151c307851b0dea17f48e587010b2e165402282c52962092a162c0ad03a20b1417b4393824a4f9a1b6c36d030a113411581250d2a4f9a1b6c44d013e0db41c9814905ee127c0e8869508c1127e1c9814904521a1c126439386da0ccc0c285470452007c04f811502520bdc1c9849f03221e3c373926e893f092c1249367092e51b21c9c36d013e08a40c28333003e21cc316813f089a08ac1c9868704950e4e17b82dd03a2063c343872f0e02)) (q (ReplayFast.packedGroup 6 0x229a014c539005112ce27b84b28663006c1984841ac1e08b2173c4ed05cd206604f941c90231aac75740a5925a0892003c0a5000d081e103822e845b4dac11642bf857e4d423f3c829026505b60b686a50ae9117e0d6917a80e3117c038476b864e1bec17480dd061248ea3b1c3172e351d66262954a8b03002c007800d0b011cfe02387199fbe33ba386c231118e4daa380c41508551a8e31c884f08550de63f38e1f1cf602d483c415d80a2025a05dc15d017636940608e6a817702ec9ec410b84de011c408837880930c5c024810b29510de61bc8d00846b05cc11a42d784de36741bc870d1a0109be16b826e8bab111409a44ad895a1d8c10b8f24895b1d8c7ad821d1e3d0e4e046816b012e20e49e340d98baa0362154c907044d080e72d82191c4d05de39e859d119605dcb6a803b04061c6c1c996c72c721a8c3ac8701095a34645fb82a910811c060cf8ee70e020ffc33385e9080a1c62256c73d04065b1cb1d96390ad612b416e881911921dac39f4819ad8e58e4b1d8203095a1cf440c840510e520660bb85e90cce1d64101819f2daa1cf440c8f0d22163c5240cc1770bd2199c3ac96c72c721a8c1c9859d0e36067cb6a873d1032442c61f8dc704020aa476848198eb25b1cb1c86a30726167438d873d1032310c1544759ad8e58e42b5963b040612b40bb96d50e7a09f44308863108e23243ac48478e7a05dcb6a82032d8e58ecb1c84ad04fa2184431884710e70ffc3acc0bd0eb1211e0bb84ad0bd25b54b63963b04fa21840cf884690c7067c83790690e020ffc33385e9080a442c8364861ad8e58ec465803b1aba0e4c2ce871b0406232c01d963b2c7235cc6028ced0d4608046a982a99a360aa4292484784fa1014333884720da442c83448478cce101405e8e39221638d2420cd0f0402338a40cced30402372a38ccee51a22442c7704393adaa1c641c948118e1a4c4c02343938a1a167439e96d50726080c25682dd119600ec0bb873f12b608e4408827d1dce346405b8e64902335cc83780b71d051d663ac8dcc84071dac10147df95ca03ac4d447d185c20ba4b2297232bc62b72101c60f095a1cf42ce826d040512b625688948f9f513cb1c44ad86ce22541b484ac8ed7232c00596d50e7a16743e744ad8ed612b23cfcc23195a3342154d6d51196002c004859d05511daeb6a87198e7a1c0439a88948e1b4c4c67047018c7a1aa648d89452c3d0aa629c82a906dd19ae13e8f568c5b074cb684069861201a213dc62d052a09ec665462d991a09fc63a45b18fd2228c092862d0b6218b43f488a3024a3cc2316c7e91146049414a827b1eed16c613f8f20896b1fa4451812502ad12a67c68de3043a3caa24fc1f5049511366248c5704f63152211c0f321c91066355870085870b0c5844411942a28c42518a2a80fb0ed403e43bf90921cb21bcc0bb016a33aa16bc0b912c109beb0b80c31b5108ae1df822b1db20a24774422b850e51420a1c49f028508a6b3494471d5506960ad868482af3e1c3b58f6a82431aa4a89411b8822490a01bc031183100be08d802f0242108401b81570072069407186e71fd9069601b8123005e055c809811b024210742118415013e005406687370dde44e41e8844482af055c01b844d0456027c13781a5024a0b5caa6822885af00dc0ab802f02361054115801f013e0bdc8b981df032221c437391270e6d06960ab811b02421084017822b003e027c0d282f703be3fb40c886b910e106960d2815702360484210862f0672105400f886f1fda13dc35c8871033216f4b2583ad091509be01b822b02ae04940dc41a5824200dc08d8339082a027c0d2873684534bbc36941a5883a007c2a290a70cbe212424b86c082af1bb40174121805e1bb408d8415013e1cdc00f811b06721c4401b8125024200bc226822904561b9ca9581a4824300dc017811b0c5e105422682290456027c29c812502463fc46a6951322e6159c35582bb06664bbc4f986650dda151437782f312061cec90886d2805f00dc08d8415089a08ac04f8125005e4cdc6a68120805f046c20a809f0e6e046c01b8123024a18bc19c8229003e151436b802f1e0a1b942b086fd10921c8438f961f049e092c38c80df10b2016c07b85b8805f027c08d841504560ce43178037005e007c36b85450246049406b844d024254ac89384dd0de621c42b084cf09a616f4390888703220d64988402f8dc6046c20a80370672101422682290456007c04f812108324b9439b952b224e21c425a815706f22044017919721aa09ec85c41578e6e151426e81230e421582090c123024a544c35587371fe215142b08fa71efe0a547954037823618bc19c8415089a08ac04f87370a8a00dc37686e311460a4c7f88121003e1b5c37e87210e3209ca01bc01f02360ce4317809f082a1cdc36b8545089a08ac01b81571e0a1b9416b961f0fa21a8c9f38121824215820abc5390e6e151445182930de63fc420e84d302ae1c841a093790a49055e4518ff10a8a055c35585250243045c090889c82af007c4438272806f007c08d83390c5e027c20a87370dae1134114822b0dce1bbcb068157068200dc211841d0952092cb3a826e89530aec0cc912710e109be1a08545003e092c38f865f0cc654ac29282bd09ca0454b3f813e806f027c08d841502ae0bcc39b83410dce) (q (ReplayFast.packedGroup 6 0x51842428b8f11d30b74474829704fe3bc24afc593122218c41aa800b12bd00de70f8c9920fe3b6c83b907d081a00da498c0d510ea24c443d4a1b8a5213a408d4a1990ca21a24fcc9f9052e09f483849f99dd209fc76c456d8ada38f413e8e488adb0a5c1458e3089d713ac2b649ef8a321c6c78295e893d708e455f49e790720b6a038cb7300e22d724f2c01f0d721aec4ab83b10ae90a061408fff050a3f82140c29b050242da4eec9dd1a7e35141428d3c93bb27746ba829b1add277614082891b25276e4ed829104fe41920b8c16702d605c24edd063050a41ca4ecc1cd2851275e4308e26937f0c44278936d2ac61abc40096fb24662b0a4d8c2f322ad269e096948710b526063e98b7a91fb0c1c58595e315fd174e00f85d31689191e061852d0c8e0c1c9be87ff237e57ac05e8981067e03cc97e89a7113601ac47e49a7860e0c9c64d82971b8926068f08adc805b151c07986d1067e1cd43a180a725de141c4ca83b32c820b6411c824505aa4bf439788ed0cce00bc1038ff10d3a58ec4d38487080a00b45138981146a1dac29e402d9362275c0168d5f052e35aa016c02d137e360c8cb8d5493af343c68c817d1a2926fe01682971b42465c6ad49b199de338c14b8cfa934b23b439a89a5135f056c4bb8d9d018233924d2c73511da30044d789a501e6056c4d449af980632dc05f8c1e934b1cd447689a71352596c19f89a49353348c4bbca2701d625da4d2c7351349269e39a85072d1e26964d28895005d269636889a105b209140f586eb0d31268637686ef2aba1a621e0c453090e14e44cf832714be294451e83c114c9267e50f8a23142e286c1e0d37d09e20f024c5c03b29fd26060358da692b7224c9b94927822a21aa3f6c3150fd9176e5168a310bb623f635786b72df628aa47cc07f144e36722a5c5290a9522d65bd95e31709176e51985db1461229e06e927a914b0b741ac80f32789228658c8b1f26522b123f6c31b2bd9094e1298eea8f3f1e7c3f68c39053231ca3f6c283050230ca015d0831ac2421c01590148faf1f245b1831116251f2618b8309165508763e49705042e0874636453d80da14f23cfccbf18f60a1c61d47338b4e1f5a346c51d107a20a22e9c85b2df5132e19092fc87ab0c1ca82407185d601c21cec39d092626242e996d50a32142c01783d5124e089404f869d0086167c0b3851d092e126426b84cb0d7a1bcc67a81cb0e6e5854071812f02b618b6a9583450495174e1ce80430926262428e849901c64bfa1f3c5f70cee117a1d1c3a304ba09845be43a39456098c52a439d896a0e8c01d839d11965364316879f0e661a34608829718550e7625a83b5092e12643f6904f005e08941ce827707ce186c2e988738b0610349cf47ed8a16147425a81348747132c26a83eb074617b447e47338f3e311414b8cde8d1b183c10d879f186e0a5c65d461b982230ac1458c208ba7311466f828b19890f9e66c8c3d051633021d1c167099613541f583e70b26142c28e84b5026a00bc11285d3013e0e8c24b84890bae154432c87368ba71a342e98550896b126424994f684f70e746098c6318ba103413d43a38746146426a850b099610bca6c884f00761fb21ffc39d07fe309c0ff8c1c87ff082c1008cb08747147428c850b085e00bc97f803f0a3a408497f427b982631746328c35186109b630d836704da186c04f860106de244c2cc863507fe0e8c00c84b509ba228c13d87330d811f264ad97048c37186c1368601013e0ffc1b785990b2a21cc40547af8926027c48787338e663aba30dc09f0c360dac256461b84da180445a809e84db2684116861b013e1cf413688a70f921ebc450809f114e186c4d0822d0e7a09b410b88a4914f1ebc4d0822d0c36027c39e826d025a3834821899f06d609f482447af934208b430d809f0e7a09b409687af114e262c0ff8dc304fa4e4a453c7af134208b430d809f0e7a09b44528e2084db09b404f47af9342027c116861b0e7a082c1008b3104da30a2204c0310d2a1a4434387af114e085c4a8905908124172453c031206e40e4204903c8f5f00c4105820112a2422c20490868c37027c4d0870d1342027c650822d11f226243d7810d0132021604f808505ea229c14882971b850d561aa8ecb0c362604100907104fa41fa4c0c355130239224d0c7350031267e76782011db925267128201042e41523b2c9490ec9262e3e48e3293030d54456827d1c7925ee4bd8e18910f38544438e5092f738b40ff8e5492d7254c4a48e2292c331e463b852492b730741088c1490c3421410e8fd48813102443045b19bd637441448dd882af16c40ab4951a0ae5c3484246db8db657f42de4949842e07fc7074939912e08b2439d5130fd108ce4398232912f225c1b3892d8e6a0d8244bc09f112e05c2477d11b09c2045429c83f725721c7c477411da71e223408e420f841e38fa472d1b11611236630082f091a320f403b48cd807e04b2462c8f30a4922e60968835007220a245ac59906dd229e7058e1f03fe38fa443c1ff1c5121ce43982172d8521ce7a1820b1bad18fe31f855f22190216042822c90c73fc4272445788ae4a3231dc4f1246a58020cac1950cba05d42ba453f8c0218ea282c0e7065a0d6c8c087b90f7a14148f192332d6614fa0d6c1ad2c792186337895081135a740444847803e) (ReplayFast.packedGroup 6 0x9c88d81290566225401786cd01a20204396930909f2122c33a8287963a2e249b78b7c8103151c39b8115112a00bc089911b0252009c159843d05261b3400f871f0a4a133424c8ff1050e1224245889101010a1e2a387370e3e149424b8cc3085a310426e828704fa1b9cb1c896085271b3428c851f09ca1cb4a3686e50dde13e4af8848b23260a4a159c09d0e6e1b341cf84d505661cb429284430c860fc4177843d933a26340a742ef859613c41c087fd0fc210f458b942116f10ace2678895005e027439b86cd01a20c1c37a851f0e3e265c16584f105421abc37982b32d6a37045be8617021a154c21f84b709150ace5c48b7f14365cdc57182f314610a8627891a723822dfa089c737112a00bc08a86cd0a8e007c06884930a6e13dcb20834525fa2804a2781130dce1aec396851f10920eb42dd86cf27661b6c21681e1232a1182089c4f70b6a0bba013c737060e0a840a7802705d255245f284ed01ba1ef491993550586229cada4027829e2254174802f060e009c16181070252552401382c3013a0c1c3dd87bf0b9e46fc3ab87d3168a4e04086811112864962088c45308ce4a0c3b6402785d20c1c0749329168a253c4a586f9064609a48c187b90f761ef43d187ad237e48cc15982b7025612ec36186c909fe044408980db0c821c24385802700964caa150c30709d6140415096628a030ba4b3194350f8220145f444eb89d6140444d90b089d713c4ab1914109d5140613182e916a601a446744eb85d21f4c1d182631136233c0348b4689bb4bc40f08c4119860a2c66e44b789120f24a304435960e26ca203c0eb060e268c8d287de87fb08e4421406989e201a2173cbe705ce2c2a1e7cb19138e2e021a4cf6b0d3e3a72167cc670512315214ac295059e42f41438f18859f0a7c1448ef2852b403475f828b1fc90886215946d0d3106962808fb0830750640758181a82e25ca0a8c30722e104ae18491aa81a31b8c0684123911a21e2068c6ed01a2060c893854502a20b3c00f8123076a175c2f685e10aea0604503812a83030a5406890dd005e1374117860b0d8104ae14a802f01a2228c395822505923b2c2b68873144d048e06881a5024a055c0d2812b024a048c0c1872f01a2449c2a28151052a00bc00f8225007e12d40c0870f0dfe45144af83fd086a2e3c7bf41a582a20a5401780d111461cacb7d822523263b2c2b68a3f144d060e0a8822101a21cdc34b85e70bd201fc0c188a3115a15b405e873e830701fc09293f482a308840a881830e6e1b7c258418381a2449c1108151059e175c2f6801f11060d620a8c29501a20d24112802f003e0f3c2a2912702a212d401f81810dd61b7c0c1870f0bb21bfc30683fd251646d40714151879e0a540688349005e1cbcb7d919302a20694246415182a223a21e7c0d104420d2439b86970bd2060401f89f90ada03044744349914604940ab42cf859e04942c7859301a21bb40ab42cf8b1e164c06886ed11450a5644a822181a2027c1b38605044218141b38369013e03440bb89110e5615b410d89f91eb10886371840681a31b8c068809f06ce181416780a5042b18d47f882150692544c35586c109d60a5411043498ae623ec14b85591d610b3e068860506d25aec04f41a58a723b020a8c42b01f503467f881a50dda1bac2a286e302a203442d68349059e0f3c34280cf226654e21e7c01f0b262124a9c437980ba0f3c21f83b2859f0d240d2872f0dda1b8c9bc91730d0a226454e812f0bda14e41674349834a05441a482730d5612dc3134349834a15147f8815101a21bac37686df003e0d2437e87210bc2539428381ea869306940a8953885972c6c4c98b8481a3034487282cb226613ea0a8c895005e069436f86eb0a8a1c9c38f83490dda22540d287270e3e05441bc86e30d090de67f8802f0a8a45cc0958207148e090411d808900722afa0a8c1a50e3e1c9c7f886ed0dbe15143718151019e45cc092812b216a00fc36091b901c620fca3283fb152d054644a81a50e3e1c9c01786df0dd61b8cb7d82c906f20544223c5392b7a10ba0a8c899034a1bac36f872f112a00bc393871f06f20544167c48d01f64b120a8c899034a1bac36f8895005e1c9c38f86e32df60b242a28151014a3fc42f68a9d030200240058447079e0b3c64e8248888f49dc1d380af05ad0de62a2834982a2056a164c5830d3905467f88115084613940a887430252111ca3683cf229a10aa0d2c1a50e6e1a2c1bc85d1068e0b2412685e70d2e22541a48679045d17460d28349040e069439b868b049617442f4824f2b2a179c34b83790cf322644d241a586f21cdc2f486970bce069403f8125135e26a20d2c379014a1b8c37681a48ae70a7c2b94379822a19e436f86ed08461bac2a38ff10b5a139439b86970bd2179c1d9965b06b202b41bc4679803e002433c47d98fb234346ba829f1a25127e19f849e897f0d0c25f48779fa221dc76d4a479a8608ba51fc087206232e2519c1e125890b2e16590e48c4f1cb427d96f28b0717b48c940318062160c2068626944f433c77c828b2155257e00f85ed0e1e10d41fe8484915b27e4787456d8ada22b2302c3670d220d8225fc0f3097d16ae223874283071b8c16e895f0b261a2c0c185ab0dc6059c04f942d0e6e1c7c89385750cb2181451384b50d81289e01796fb2326)))) (q (q (ReplayFast.packedGroup 6 0x286401e81df0fb208e405bc0b7017a06120a5c5470846353cb0a82710e8613942b383fd015a51ac0ef403382de0344019814a82df08a4211911a8067034400f8115005e081c0f98033008b077c022823910e900ce01980d1005e168419e820703ea07cc0e8816f0d3210ac1209755108609c4238836c82df067c01786670a8e007c068868f009a094409582711432051405680a7052a08aca2c84e5090e0ecc20285a30aaa206c40f874702f61de43cc896f04ca21448c6832b06462d5a0a5c02f040e07cc08a8547003e050c13384232c2a09c440884950e8604a411c8221009a077a047c02d0dce1bbc37080270e5e00bc10381f503e6067c16e8667003e0344190823f047a08dc34c81df08a601940268271011e00240129459007a00e4a2785a1052a08ac0a5828b0b460eb4243840502de061415085551036207c0bd8779280e25bc6f642a1860e0a4c9be88090f860d5c2a583ce85270c1cb7f82c306ae58cc3de923305cd0a2e00f8307076615d4470926f0dea072414582930d6e0f3c8f682c30ba629cc5f34293860e0cf48f6972085170c1c145833d23da0a82145c3070a621c24425884d241a1fc43e1911506ae26020e4c10d2cb25d520c2cda31b6a0a2c6d5416f816605bc4b7914b0ef617cc3bf8e931cce1d04747416f9cc239cc1458e76829704ac2a384e50b7a051c2ba947d24dd04ae26a849712a9023e017820703e6067c2a3801f117e008c432812525f620f414a822b28863fe430d8405016630ba026c015001a12640c28078805b009c0688115009a03cc3688895005e023c19f876105aa0b6411c822f2c764bcc016408f912a00bc0474113ae262daa047c4f722ae1ae436885dd01e604542a3801f25da0cfc3b08995014e1944092808f0d3103b61838a84809b01340768113171a2b940959329170104ae02680ed02262b945c38b8d137e2c82089c0d1009a03b400f8307023a13dc09584f102265b9c0a591c0825703b456f8a731635047618388b5023a2b8ca4a8b7e823b0c1caf183ce81db03b4026802701a204740958b1117e605460348b5682570344183816f161603a4a5694e116a21fbc5f384f702a21ee43dd87a30f5a46fc891812b0d7e13fc8b6416f860e14b427896010a821ffc40088090642173c8df92330f861f4cb31816f2c6e18ec06d80d7003e0c1c5a5944f2df6166c35786b9034202f472186510e0e0dfc723416f803e0c1c5828ad510b24e8c0928376823b0c1c0b786f72d6a072429684f115e2326c8e086af023a2b320e4c6f7060e58cc47e84f7159e52b41ab91d307aa1eec3de86bf098e035c8df92330de627d4a2786af15d2553c1c38af282df0cf41838af102de2c0c4998ad282df0c1c57884f702de0c9c569416fa3d647b4232847715ee2bf43ad8aec823b1bdc18384f72df61bcc27186bf0996474a076c04d01a203b41749645023a5c8a0a5c6af0de64ee4b7d84e30082259208ec6f7060e1f4417084f715be13c48e086af0de65bec27186bf245e4bf2076c33f01d9044ea9a86fb163d044617582cb1456037420840ed81da1b4407982d90e8608e407dc895005e08ba076c89501e61b4416c92fd05aa009c97980ed0d3a513cb1d802d896200b2076c6d101e60b6497988ec811f5904a27843f098101363978027804e1cdc3668547003e03441838115112a00bc047812906e6013422980ed09a6039426c84e1028e0a4c29280fb13e610ac1fd843d10ea26141c582e90faa044c08891a109da0374a7188e482232e8c08840fb88a6078407d93b107ca00f48e24113829e04542a3852513e60fec21e8987130a3aec5e840ed8e6e009c08a92e2809b013439b8027011e049444a811501a20d143a1842301da0d14366871d005e007c3738113045e0db40f98489091621d41c594ae8227007c0ba81cb044a18b2076c4d3068a210c366871d005e007c37980ed02e6089443282492bf2073424482d681db08bc9f381dd03e607d411d848b0d420722026c737004e0dcc04781250252225408a86cd01a20d6416983450e86134c07884230de60d1442186cd0e3a00bc440804d261e1a8428f912f112212249f3404d805e2fec124822510ee4f947628611009a06b40598e42811f1cdc013834521a100a62789624804f009c0a68145003e0344014851f112a00bc04780ed0916123408e927d00825182076c14d01da051400f81132736052c08e848928fa0e1c071414b808251f2089c02f0a3e007c1eb94610912047401c947c811f1cdc0148895005e1c7c287802701da051427084d30d9a007c068808f266a5c2c1f2807528fa154c07188b3238e1bcc42481d10b79023e0138113028a4b12014c113004e05340a580f3028a138426c87370d9a151c00f80d10e5a225421180290a8e1104245938b0a7249f4292808f0836203401c86448053185439b86cd0e5a09040178029072e1b040b782b386da1b9c9f3416f81a205bc4c58173007635041ac82d30a7a42b486582ff2095044e013814d028a138426987370d9a0a4c3968113112a0aca089c453003e0344477811d01f6044c9da42b3805e114c0a58145003e078429c8029085a023c432429388a61cdc28f871f112a1124017855303c1044e03a970a804f1cdc013834525f9009e39b8345004d020608687d316dd009e39b86cd0e3a151c08a87370226) (ReplayFast.packedGroup 6 0x27a2027c9e326fa277a01bc0eb2a3e0b2a012c69d289e011444a802f01aa0094b1d86f309f210c412282eb006e097c2db804f01ce01c2012c045112a0894017869d29e60b545e086f306be535c012939b05d63ebc2428405028641f486c81c51b01050e0a1968b209a19dc81741439c3e19dc72140d5844a00bc34e835902b6035209fc15b115104a6062872f112a00bc013897d01121a7408e944f0ac61b4c075845308de10ac514411b8e5e0312076c72f02390226062872f0111034e301868501a64f32044c11b112a00bc11781f3018a009c06880ed269e180c342889d023a581400688a9068208ec044411d92fe03ac517411b818a009c06886e705a61b84377872f02b65bec022854528fa08a4aaf8ff1057a0aec272892f0da6240c931813e818b225406240ed804e056a062c02701a2056c062869d0236047416986e10dde03b40dc807f007a01dcb678197190a215c6258c6b18a103b634e815b005e060c0768537045e04a411e80bb2e5e2afa094cd2b18b61ba208ec69d0d0a4d3c0ab80ed094e455c8b9411b818a1a74013815b005e1cdc00f80d1060e1b9c2cd934f12fa060c07686b90956194434c845323d6176a062c02702b6034406286e70dca1b7408d8f81023a4d3ca6b8744823b056c62b818301da3dec29b83470dd24fd208dc02f003e0d64175818301da513c35c80e12b32544c117843903e608dc43e40c5804e056c068946501da031437784f900fe25dc4d48d27038634c2062c0d1018a0b748ab8358818b0344013946501da056c017811b269e3d6411280c482371cdca3280d1004e03b40ad82d30dc2046c11281f3037218a403f857104522a247f882bd199e5554272967f0175046e39b9465004e03b40ad802f0cce046c12e822f023a2afc094853911c2111c96c928b015d04a601385b701da0b2c03588372e8504760178629007615c413d88d0823700bc7b28f431ebe05f46eb411191a206e2076c56301d628ac088804e81ab3d64062cf811f06376c7a393211ef9023eb438f68809f037407587170595013643182da808b0a1c0758970806713c461689c3136a194c4f6402d9f4e0b147954027912a0454016802700660b4c373872f0dde4bb42838129024a48740278045145603b45184045804e00b4019811505a64bb4283804f0dde1b9c0928129243a1d8405380a1013a0cfc07986e1005e0b742a3801f01a20114435804d04720664122822f0d3205e4229855109ca07ac03582cb073e246419d854b0ffa2dccaa5810c809f1bbc373811505a64bb40928129243a1d8405380a1013a0cfc07986e10e5e00bc2a3801f01a2023c05b804510d60134122869908a6013a05bca6514b24dbc512408f8dde1b9c08a82d325da0494094921d0ec2027419f80f30dc21cbc017854701a2023c16d8ff109ca0e7c0628453009e02dc25040c59fe21a64120864f045e106434e8220816f3fc413381150ec2028404e92ed02520cfc017854701a20c1c229868f0496127c0f388110a4a0fc4201843712321f8c4cf83c12c0d023e3b0809d01e600bc16e8547003e0c1c15d82390332091406a822f0d3221ac0bc84530aa213940f5839f1232013c250808f06ae0c9c50e8a231056287a047c7b9110a1f84aab8a40809f0684b518942809b0b6c8bc8ff104ee13942b586ab0766149420184830b01011616987610e5e151c068800d09320354a7582bb2502352434e835f0666545434782208067009c01682dd003e00cc0e98225039605cc022872f0dce013c548804d0d1e092c190809b011e0a4c19e408f804e114c397808f079e13a40768529023a046c588409b81be5bea026c027006600b40e982250396013c01780d10d32516c026408f860e114c347824b064247aa027c24d0d1e042a026c03302ea009c00f86510d36125c32786570d1e190c01682250396011437386ef0dc21cbc0b981d3033e00bc08a82dd0a8e034418382490c2a02740a280a1025204944d084e5126248741da839f083214941f8804d067a013c04781511621023e4928af115f9013e5c6892516f101363338307009e0134a9a96b5079d0136112802f060e0134232808f0136030467b8ce919f2339c2bc85f708bd026ea1a8d6b1aa2351c6b48d67128224fc35a85f70e65023e06180bf1c5638a4b6c8e02809b0274183804726fa367c3fe88090d6e1f843e1843706ba2f543238b3a808b0bcc0164033805a0bcc019802d0dce1bbc0688027005e081c0f986e1011e0614500872f05ba0114026804fadfe52b41494045805e081c0f98185022a007c0ef80450472052c11580b70fb10136068802f040e07cc0c282dd003e07440278843009a56aa027c06502de2804017820703e6067c08a801f01a209c450c81430012009401e8075009e0944347842b06da11c40e4404f805e168411582950a7628040fa86670a8e007c183809d028a02b412086990256114c24384e526fa1014a30839f07661ff4400880907e2168c3f09247086e03145cb828b10a2013c3c087850e9a1edc04d8003035a5a0c805404f8316463402782af056231c4264428b92de16148a5877d0bea17cc3fb91c10b8e0a7c78b403381a200b4013802f040e07cc37086ef011e00cc0c2c01f024a5c7c4b3938f2dd6077a019c6e70dde1b84397802f040e07cc08a801f01a200cc0a580d50456)) (q (ReplayFast.packedGroup 6 0x27c4ac817701120294b69802c804f1ae4b7d4021804e056c010402f81ba2d72010c895004100b60d28fb8804b00eca6c4021810600b40108025033e03440178225008a01e406996bf01b20a5c7c08f830af619dc6ed8f470bee021c0be8cb91efa1e443a38623080a102c9fa93ed1efd03667d68fb10cee0362069cea51d323a9c7508db71d2e3a7433b80d281b33da47d88f551f0e37ac7cc80d3810e0d3c8cd8cb880f3020c0228021044a00940b980d101a6036414b8f591bb63e047a3808701d601e40608f7e81d71c443938c831f0903660168083008a0084112802502e603447528e991b6e3a5c04380c11d4601e4388872719063aa203cc025004e1cdc1a388ed0d1e1b44258930b00f1034e0168083008a0084112802502e605d4017802701a23da47d68fb11eaa37ac33b808701a61cdc1a386d109625bec1cd817d1f3d034e388872719063eca044c34901123aac13e8f76811309fc14b8e9a808b020c0168021004a009c06886e50dba011439b80892c0a0d1c4cd8ea11ef609f47b740898cce15c40ba871b0d5e08940b9802f033e007c476818d00ca20f441493cd025e58ec2938789011249c4a1e887d01de03949ff945b13fe114c1da85cd0fee1e6413280eb05d2444cb3e4045804200b4013802528fa05d40178083033e034439780452b1e1a94ab54045ac0a02240228ea51f0209f47b940899d3219ac7ac4045ac0a0114b4486771eea09f475340458e22007c7c1837f0cee3e14433804481071b9c0108895044a00940b98175005e074c0e5802d01a25c9404483b50106034c9d4867701da036479e40ed8cee03647a68de11a5a493c8ce816081b30eec672817d1a41034e7b18f511bca3e6c0439031249d0226010802503a603440448f631bca02f4698408980422254112802503a6072c2bc80891a4634841f38d1e811315e401080250396022479a80bd1ba50226012819f02c2169c2e5408389660e6a016c021004a034401f802d26a645cc6a68121006713dcb18402d804212d493980d7004a009c00f80d1005a1ce404486e703c6020c2a2958f01a61b9436e883d006622a439388670cc609249b080ae8067053cb4488cf006606c479c40d38e5e020e01686e70112008439c873d24e600940cf802701a21cdc33386dd01063ce47c08f831e8e169c2bc85f7257a5992041c73d0cce1b9c39c86af24e6020c4cd834701a5020e33381e30b3a1cf401f819f003e064ca1e833110fa1384071808309561ae419a80d90aea11142f883b501de173407688131eca2ffc7a140ef9ea23ea46f2817d1f3503b62e6881302f646240f68f451e66169c0d440d3833e49c47cb8f5d1e763dbcb2285a70556101c4364089804a00840e6808904862afa044c0250322063401081cd005a1674013801f011221242524089804200b4012818d039a009c36e8d2b157e4b7c4cd402d8042009404481cd13d60094010808924e65aec0ba80250042072c013801f031a064401680ed01a6266ca958849177503b6012818d004207340e58027068e4fd4397968881a73dbc7cc827f1ef5022644a8088811f023c069821b0fca376413f8dea81a73dd47d8827f1f05022606b8025004205d41129273005a022401380d10e5e0354069868f13360d1c1828ddf01823e5206ac2f32309034e01082250496009c1a340c58a8655f2044c027003e1cdc0a7952b04960c841a09689006500b600f80d10cce22a4a9587368043009401380d1112a00bc010802d0dce0bcc0449173018a08bc2d896851e4e266c39780451152090411d80d301a90226012802d05e61bbc37386e10042225401780d1011208ba06acf2d1e5e3c6c73485790cee46ca069c0d505123eb47d880d31e8103567b98f751e6e034e33b81a68113124c00f91730112077c069883d00e1034e1678c488113063c038c1f310b500b60108895005e0094013801f01a207740f28055007200b43728d4d045e113432e93e100e2124c2dc804e80e3034401288950042009c0f28039005a00bc117865d1a9a07740628439047602244cd404f8d721aec42d81f70ae900b60ab917320764d4a010c89501f651f40688025009e01c4010802f004e1b8437382f32df64de4062812f0a72034c4cd872f0e5a198c0f084890059034e750829f1f31031601380d1068e1c9c044c72f11520112010c04f112a00bc797802501a203ec6e88071011209c4b02827326f25bec006855f025e1e2429c911f00423ca2044c2f3004901c600f81dd01a61a1444e823711d61a94b0280ef0329013e30186e7045100de3738f68804b009c0628037004a1cbc0224025804a007c44a802f00e208bc0f9885b009e03142a2808900a6014403f80552a1e1c941284089806e00940138125018a03440dc80ec80e31a74acc9464809f00940708493006e009c09280c50a8a007c06886550e46047427b886728ca1a740884037804a22540178027024a03142a2801f01a2199c45487230cc600dc24984f701c2219cb48892f11a24b1201bc0c5112a00bc0138025024a03444548663006e24bc17586d2806f009c02786d3009e009c01b404f804a031444a802f004e049406888a90cc624ba012c0c5004e0344044869d02522254017811b0d9a513c022813f0e4e198c01282dd125e00de01b83070b6e556c3dd87c1237e4834027911d086a) (q (ReplayFast.packedGroup 6 0x64a334369803237f21b3c0190f950d9600c8c0c86c300644104357803238121aac019184d0d2600c8e508677006472b4335803243ba199c01921c50cc600c8e4c861f0064860430780323622182c01921050c0e00c8f8a85ff006474442f5803243b2177c01921150b9e00c8d9085b3006487942d5803237da169c0191fe50b3e00c8d3e859700647f442c5803238ca161c01919610ac600c8cd6855f006486f42ab803242ca154c0191f110a8600c8f02853f0064605429980323162099c019026504d600c8134825b006409642978032361a14ac01921d10a4e00c8d8c85170064843427d8032423213dc019202909ce00c8fd284db006484242678032409212fc0191c9d094e00c8cf0849300646ee423380323fd2118c0191a9508be00c8f5a84570064694420f80323de20fbc0191c4107b600c8d6082cb00646d741598032355a069c0191a09027e00c8e84811f00648394085803238fa041c0191aed01e6111821900f2387414182851b7a1cf471740798432088c319863f1c5e0a746de402d80320a3c13c8c29042e36fa006c019013e034c03c816505ea023c0ac81ed001a020c01680850e6207da006c179001900b600c809f04da231c016417986360c3c5a740d381a6006404f80792daa05e418d800d04da020ca6c88c700164f74483869506aa246c3e7400d80320034075407982f2027c03c820d0041034e04f80d3011e083c986873504da2cdca888b52841f023c0bc8019013e0c3c986826d01d6003401040ef845e024600c8091120d034e00c801f045608c40698159119a2222069c019013e26dc18780eb02f2003600680ef0c62232c2af891301a6544c10782971c0d08c6010822b803209b429c822b274e26da115c09f061e08c4136862b013e05e40f680830d0e1a54106822b0d4508c6136809f046214e448d89ed02f2020c1068599118e5b5412d8df9115908c600c893704d908be00c93f70bc908b600c895d0f1617f42ff8c1b07fe1492115c01929da07340fd420f8032083c8244229839e18e2112d11501324922110c0d91ad1080e110801904065cf472742038446080a110c0eb212e085c72d421f8032394410d8824842b0064719821b20c903be00688cb0032391407789db04fe086c719400d8032002c006803f046239140fc856b04ee30a410d96cc841b0064129813f0fd107de9388fba83db0d9404741eb87f64d0a0c0d419281206020e4c0191f19071600c822c838700649a341b9803208ca0d8c1192bf106b600c81ad2e8e3c020d6c1ad1d720a0c7f041ad85324e1202fc3b109ca017c2de41ab803206ac7f5828f1fe906ae00c8299218506a600c893a834f0064ae992fe834b1bdcaf240eb803203ac87a85e3003206920cbc019046103ae00c908901d643ac0608e5281d7006484480eb1b1e02f472940eb803208c400c90890042394c0d3902701d640a40cb41a78032394c84480b304723a2a075c0191ca64224075819781663a2a075c0190042069c0d4817b0f264224863803b032e190c028823d21c20d3c13280eb03ae0f8a0d4c019211216a486381972822502c870823d1d15069e00c8021007642240bf90f10b4a069c0e981cd218e409c0d48e8b035643dc3a5881302f65044a6041ab804200ec46541a98032008464787850fee1d2c46590f6834f5b4401041978032065c0d2ce8b211202cc7294197803206946c79089032e08c20d2c021033e59e20d0c3b50605065e00c81ab0472409a077c01901de43da0cac019032a4f4a09fc0190e7a08b4300859506de14e4464821d18fa1cbc09f41958032275c10882171bf5061600f85748257135c095418380323e3a0bec0190fd105e61b5808e803b006400e41779b0a41fc05e8e48823b00e408e416f9b0235ec2068cee82af074cb87415181e6446a0a5d0852606422a0a1c7ab2bae0d6a09fc1f929e218d43da41318da25512097c12d2d4e04ca094c59511b1049600c880a823b13dc9f9411b86f21392088c5ab09c903ee31a88c481df423410d8e5681db085c67c40d98432088c67540d381b2034a075d08921e219c487a40d3abde034c85240d9abde08640ff906081a7083481f40d1a06e082c71340a5910e4fa49f5408f813e00641198019013e0224256826d0a7204cc08c82a8811302247c88f65042e379a044c0890446227a044cf5b04363772042c9530eca25aa041c09f00f209b404180192daa231c427819f0112246c042802d805a4bfa042c09f0032328404284091291022603c809f29b2003413b40838e7a1a94b1c96d5128901e604f801900f208b410f86010e6a232203cc939004209b404f801900f223cc3559513003901e603c809f004200b413685390032033c098836b101501e604f8021005a01e41368539003204cc0ac821d18fa04d44f9856126c24a2c07180af00720b5a03cc02104da24e47f6809f005a180413685350926006420f842118fa149435587af12110116b24890c805b148c28b851d0a22243a010c21f0033008404f836700f20d840418897005a0064067916f04290066010808306ce0da40ab802d0042020c44b836700f20d8400c809f0a7218d44f7842f191212ac02280888107008404f836700f20d841b480828113230c04f408382ee5aec052808e80f31cd401040458e6227da016c02106ce24b4010836706d2) (ReplayFast.packedGroup 6 0x11ec1c89297158d009e01380491762056e08887730601009e0138353135a056c013835306020e1415e811124ea27241b685232abd056e006835302b5009e1c2830102220eb4226832102220e14180960110121f0c40092330ffe173c36c83170fa655d4aad8b2501ae285c01390cc889b0c040888385062e0e1429686c506010eb6192810f061a1be43b4854f22b21eb425e91b687230c944b4438586a6273c18092c916550d4e180866706865614245811504c609b41a9830906010a8e12095cb04d909a623182a303cf4794961404986020e1408880490f922bc41c881e715da097413441e786021f240888af105d21c4437b852d0fde326c56381e716490e4618089ad23c2273a1c2c30105d21f241c28110871b0bb4035850486d7139cb0043538222596c3b0889b04fe027429e846501924f5c961434382221194b2d827e80930c04024811106860d4c37d8327155a2bc47a5854c86a70d0c180804902222cac5789601158e20243e1889b06ba0bb450b43438f920c02024c301009226b4193811109e20d0a024c3530602239c4718b2b01ce0cb4174804909fe46021a9c47506010d0eab489ce860300345b1800d02220c0429b921f16b90c06006811109e2558c400923306022b5c1fa80d708990c06006844d001a044418084f12ac61ffc2e787d316ba241406f80e1124d0d06438919e860300344dd811116260c045b291f30a5a2d8a180c72f001a04445b1852d13762c4c08795f326fa1ff48ac87e111562b5c36c830104fe1d3c457852316b24c341b64301aabe198c28f8523293259b4006815b11f20db42464269913628ea0f3c00d09e21bdc18b91c1034a1abc30794652a0e166a088cb271752003408889cb16be0c3419285a31756056ca5082a905c60d045744111801a168c5d58b5f0e5e053c131800d0b462eac5af8ba902222ba4397814f04d20c8c16f830d0df20d4c85487b90f7613fc3d6879d237e47d43858301160e4e04357860f03ce2e845c8960d01ae57141034111801a2d7c5d4830d0b462eac2a2892901e60d0c36c82e926de2e84249872f09ee59040a781112a9213ec3dd91bf27022e441c88849075a09fc1c6836a8b4700345af83270b56272c53985a315d116ae00692c916bd168e0068b5f11360cfc03f965306120a5a024c6f7065a01221ccc29b1fa90e362328467029d0dae1c686f90732122c1b5933f0c410dae006873706e60d0c00f826d06d61fbc17986e70dde28d41e08a01014e216a1ccc257091609b21c6c89b00fe14f42458620857b272c15e8317001a09fc4e684630916056c0e442bd8e5e27448f089ac84ff09fc5cc42b981ae04d213fcb9d164600345ad830d09e20ba48f08103173e1cbc5cd41fb822a151c88c946f06e501be2e1847900dd04a6073846527324b0205bc03b004100bea8982b90ad600bc0fd8687004100bea8985670abe0af406782f30dde1b9c37682dd0da2035c397801f0b42099c23481290046216c01c80410e2a582c05b802f04fe0b1c51b88c1142d04a6006801f00124a2c49393b907320e3442e812902b60a62133c695004104a60948309062e168a119c2950466405c13345a394462d045a78cb3166d04a60068113120604a22d0c415004111a60f981c4805f00345168a31145228ac50a802f08d22b822cdc69d0041164e00680210d3a056c1eb42f7801a04543b082f68b1f00340ad84068b0b077411d81c48b0700340ad4581814207cc89f427f84fe158a2bdc00d0a7211322b9c00d0ae3056c09943638a6e007c9dd94c71052008c1b1824c8adb1a240cb4113801a044c23897288ac70c5cab6455993c647c45a4427f862e0c245a4800d0fae0c5c184827f166d128e00696fe805f00340178b5d16262d8c2518b5e8aab003458c831116fd154629b813486b300341ac45419422283c0068a0b2c0220243e1852d05d20c5c1ae8263119e282464d872f142514ee18686c48a63003417b4529862e0c24a99412994620c4450a400b80160714094802080171cf4b6a89450e7a5b5429488cb001623ac0fc45298d52065a293c01f0026002c9b083608a0f148409a45018a1e148c099427f8b160a7487d420b841640f210ac41d0c6a065a0a5c2190436085413f833a805b1034016829104f21cf485e40198032052a163c019058d13ae00c93dc8113006404444dd8032269a097c019025d04de00c813689af00644ed44cd803225ea052c019014905c600c8170899700643cf44c98032277210ec0190439130600c8860896f00644a8402b803200aa1ffc01907fd12ce00c87e689630064b8344ad803222e2254c0190951129600c84ac846b006411a44a18032175224fc0190e19125600c88cc890f00649fb448580324daa230c019290d117e00c939c889b0064312431d80320c72223c0190bdd10ee00c843a888b0064495419b8032066a221c0191f6910f600c892288730064ba2443580322482218c0191cf9071e00c81c688470064ad8441980325b02208c019203d103600c8e448817006448a420980320822204c0192471101e00c89fa8807006442043fd803247ea102c01904090fc600c87a087cf006480743e380324d021ebc0192d3d0f5600c966a879f006477a43c18032235a1d8c01911a50e5e00c952e86ff006497f434b80320d2a1bcc01918f90db600c883486d7))))) (q (q (q (ReplayFast.packedGroup 6 0xfa401390951ace0ee484940d981b20232155c2111e51088679682111ec503b6185808c81b3088406c80ec85030a0419982d305120aaa0fac1f503890bfe2b6824c85df48cc8d6920f01f90b9e242854d14e60c7216dc1050eaa250a167c2e1250d0b1e08a812d00720d92161c645004d04ee09d8a1e84bf0c8c19785b882c305840754253846e15fa10fc361075a216a10dc1670a7212542594213a1220eec84a416589ee342442d40d382ca094c05a80d282cb02e405f816483f3188417f80b90162097a0fbc51b0a2a148c48b415987d6009a046c15902421a54211808d038a16640dc801f10aa14ec48e88490c622eea046c601011a07e20acc423032e056429d823d0846065c120808d11e62eea0d9c23d177505660cb8423047207dc075815902421a5c02581b3043d080616180bd06a9056609081ed04a6086c109820101d60b3c0ac86950f150a5e241802684631c7c29d4161858e0bbc33b82d88097048434a80eb0d1e199c0cb802102c207dc118804b2db20a2a025c04b017a58d41a442318846199c0f6829305ce15e42d385f30462010c16d8435076a503411e88130fee0a5c0bd87f50f324634324832b04c90b6e2f985790cce101416d862284630b9c2bc81ed04620b6e40f82bb902e1d9a0b0c1210d2a03ac3478161004e0aec10dc1ed0436094a15dc69501d6087c1dd82bb017a12f419842bb897a0c120b0c0eb043e15e433383b5097a07dc2d385c9102620540bd87f902c208c60f6830704a6325c17341f7846209ec05e83568243048415d826d017e07da15dc0c3017a097a090c1ed0c420304129411d8e5e2d5a03fc0210b2a1042017c02f05b604b401c862907c6047403f8537238e0aec1af81210dba05f21c2c65908a10d66285813285b700bc09680390a620f8c368811d057723440a8c517070900be1ac853109ba00bc55f823d02a100be1ac8abf0b1e00bc55f8501003e04b426e808d13d634ac298955f0da2060415d89e7092a4a0215dd0b5250100be55f812d005e164c47f83b0805f00bc1ac8abf09ba14c404682390da25a5c16d402f86b22afc280812d22e642d426e82bb04822eec017853a8c831cb416d86388c331a5429d4593847a07121acc359157e163e11e84dc8aaf1f4c2db453f977614ea1acd3f506b205442c744dd880612540e2438f803e2afc449848914650b2e0fa886e84e71b8c09241c18d9a14ea0ddc6910b1a14fa0dbc4d310723fea0dac1b7036a07b40dd8272836b07040da82ce836f020c16581b7011d0c0e0e48303076e060a19bc26d05160edc18242c78cda19a414541f187d20b1c0134187866e1ecc3c1918d030e155c00181f080230e3c230801109b9104601094fb038901ce039802687671b9cb7d43a794064b0a1c8c3a7004d0ade1068414850749e401341bd8c320e420d7c0e90ffa20043d19233056e0a0c1fa406985c601a20bbc241038901ee2a692cd0bb90136010804d0d3a43740d3404d832e0084470824112321a740d394612b3200fc85a851328ca01ec1af959b0ab6164c0cb823d0472029c32083b302ee14c437786e1009905de0d782d10a8206f42088177050a1c0cb4a8d6c8ca31a64143c241032d0036006828681030034040464f801a1fb21d1c00d0745191e00688a08c830034452463f801a56fa172c00d05c918e6006899a830300340c04633801a48da318c00d2d1d18b600695ce8c5700349e04627801a541a312c00d2a69186e006941e8c2b00344854611801a28b2306c00d15c5182e0068b708c0b00345144603801a26f22fec00d15b117de0068b6a8beb00345b945f1801a2dda2f7c00d162d17960068ada8bc700345ba45e1801a2e022eec00d1631176e0068adc8bb300345bd45d5801a2de22e9c00d171117460068b848b9700345bf45c7801a2dba2ddc00d145d16e600689748b6f003451545b5801a28c22d8c00d142916ae00688de8b47003446d4571801a2b122a7c00d162915360068b1a8a7b003446e453b801a1cda27fc00d171913f600689c089f700344e144ef801a26aa273c00d13890d1e0068346894300345be4485801a2e1a212c00d16410de60068b1e86d3003458e431d801a2b7a106c20d0a22147428b8523097a5b5448781c4841b5b5425e8379090a1a441b48421032a10943978811041a0c74373890700264d841c38027077a128426444bdadaa00821bcc3790042087439d448d89f23bda1cec493073a464a243cc4905320a6c63344758112121c2524463801a5c82226c537140211844b3443988721a5469743ad83e6065a1c8c31901d50e1600685090a8e15c21a9c3e9004d0d0e11c81c486034524013427f87ee4adc01341118c42365417c8d70813f027c0a4820e8093065c0e285990c6d009e13f802706020d4c4e68115165201240888323119e13bc44d834309161e9c51c4111860204440138b2923a22eb21a9c027060239e413fc72f00930444024827f06024b24596427f80922744180804909e204545968bb12c6e558c5778809248e1d84b2d889b013a09fcb958a3c857b095c1b5402782220d4c180802701d20b8c15e89ad022a00a406b855106a60374592435382220c04013832306a60c2436243538602199c1a9953f004e13fc27e90a886a70c0401383230a5a14ea0adc3092cc5009e013815b15d90af618080270222) (ReplayFast.packedGroup 6 0x2fc192802900c20d3c1a6801f0e5e04e456a8ad310561bdc2968257159a13c427b8537034a470430786af03365bec04d80d71522106449e413980c206d409c825d1136287406e813a836b097444d8a228273097427b849300c203cc368872f0a8e0d34190801f0e86095c684889b29d20f0427891c110b60dda030c34d017e04e4131800d0e5e18e403089b7137213c437b81a52382183c35794650c4e166a030c263001a1cbc31c80bf02720d3c1a6832d16ae14b4a53974301ae0194a2796fb11da018434e86e703690c96131800c827300a409c87a5133104e619282f304ba04e2194d41b16710c961908583069504e650e897912e501860738139069e0d3419084f70926007c131815f0b0600341f0834b06ce0a64030804a861f0e4422782df8cae0032154c4150019096629685488287193c046411d8a16147409a402982860c5c05f8029002204720a1c0bf00521cbc0a180bf15e2096408a853716ae0ae431d42a58846048402e843f015d096615380bf0b06096419482a905be0d1c538814e84b302fc0148af10e5e26e20a7c72f0019050e16f8143169202fc27491ef02060cac08e800c828702fc29694b9001a4ca4578872f169502fe0a1872f001a15341928acf05be053c07480bf169e158c8d09549168a1eec3de879d246647a41c3944f28ca035c35782a504b20e0c373830e864b053c50f82f30a9a0ba42b181af841e226c2c1414f829e160c5a781430d9a1534176806b033e15141f185632cb2101c1158b450dde20f409b8076829f04540a186cd0a9a0bb4035825d0a8a053c56780f30e5e0dcc006809d06b61ef43df832524661d5c59e80fd13060e4406b8393161a04d20a7c1150a9a0bb4035825d02861cbc05f853906aa1ef491982b901f9050e2a68b51035e287c12e8b4f02862b3ca568e6c82872d44b2f854d035e287c12e806b05da0ac44d9811501e6050c1908743013a0da40a7832516790da60d78a1f06b71534176825d06ab158c1ae43258f7a1efc919875701fa032406b845b06fe2cca0a1c14306b612ec92942e387d60e441f242b184ba0e320d7cb5111e223d42a681af13661d8c5a741af8a9a2d445a7963311362b3a0a7c32d2cb626ca05fc71100522ccc0148b510052003405f89b308e6098caa984890ac609b205fc26305c604e419487a9116e0d6c3dc91592e2a580c04e858316a22cf4331839108761142031c86500460eac03140a380ca0232014c0e9001a0b8c01480d70146029e2c1812c8147003417180e90052035c08a84f102060c9409a40a189260592034c3930722009a008c32b0d8e0b7c2788af113a606bc9ad400d8a76028400680a3002209740a78069014e226c9fd40a7aaa60042051c14f01421194238801100d20dcc28180a70146554c5da40a3829e004408a800d06fe0ba41b5830917ba50d405480a310b62fa2053c14f06aa0032050c2b1002201a42818373001a053c96187ff0b9e02fc04e8809248e250c07980a1014e216cb368a610fa60e8a158c00d029e0ac41aac36b16a50ac6006814f258620243e1815a817f004408a837f001a00440348373013a053c9618809248e250c3fe87e10db203cc2a380bf2aa612241aa8a611486293418684552ab20ac41cf839309c90d5644d8010817f0034008806906e602740a792c31012491c4a18a210022226c034c14f0022045400688cf00d22d4c31d80bf01ae01941bf9553091204d409083258a6e14a2034c00d119e01a40a742cd859a5b22006c00d0942174c0a784f10a6e0da4ab1888f10021abc91984f72df6484406b837b24f60fd4b7685bb119e0cc4019400d89360032094c3fb0b01043e56184ae80230c942e9814f00220da408791bd119d043e29d832506d204a42f886630022043c0a785d30a5a557c28f84f101ce486c3fe880122b248cca4c966d2cba16ea094c011021e053c19285d30a5a04a2192c32506aa2d4a192c011029e12041908329064a233c2c184f101ce58044009233020a2884179834a8903476c0a7447d8a664b6a026c415009908862ac85ca830708840c144578a2e1a3213dcec304f507de28781f683d714e40f540338da200ca1f6c52b08ad0ed61da848a872b0ed41ca439b876a0e6a013c3ed004d0f961f28026886b11f401343eb8902009a1c3c387004d0e2e1c5802687b30f6401343d187a2009a1e6c3cd004d0f2e1e5802687930f2401343e98bd6009a1f0c5e7004d01d603a802687130e2401343dd8bae009a1e9c3d3004d0f6e1ee8026877b0f8401343bb87b6009a1d8c4f5004d0eae1d5802687530ea4013439389f2009a1afc11506c90d5e36a839284a705a41294355a59200460a789ed0022233c27d9637136902feb0084f101d20b8c93f4011817e009c4f6887f0a76053c2c196010ffe173c3b88537002102fe27d89ed06aa278429b806d09ee053cb00847705d202fa1aac06d09f640444f64349a94612ec33041cb833e083c0e981cb03aa012a199c4d52a510cc62f680268617183c01040bf85de200205cc0b919e602d468340b9817202fc6d840b19d1a39640588d94860b0c147b343078a2e04d2182cd35017a37a20d5c1ab060a3af414682a0860b06ac77d407180e20d82068c4b701a2085c0ff8e1285a7348c96280bf1bad084e1f4802705a60c141098d64860b0edc1de8d6285a7)) (q (ReplayFast.packedGroup 6 0x20241909233248e04144a180e50f8d00a612e82ed08ee4f6c0af83a710120394190924702821d0a005c00b01961772005c04f0016153c05f84f12956200491984710a5600cc2d8806b005215c4368853709ee2d0c93d82eb01ca039c06b82ef09de513c2a383c92c81032e005854f017e13c4a558801246600cc45385b0809f002c2a780bf08e200cc2d8806b1b3a002c2a780bf08e200a42b886d10066327c1c9804f18be318441e8077007204b2027c033193e0e4c005854f017e13c4a5587fd0fc216c401485710da2160c2a3811501e6013c2f78761013a53acb9b9559007a00341cf83e107c9013e64f804f072200e4051c11d09c9013e64f839129d601dc22585191079002e05f80330b6201ac027825506f2002c64f825908ee01ee6b2806f801a1a5406c400b89e2013c1bc9563100620c401980290ae21b441c9806f013a01ec006847b2ba216fc005802f0de60bdc2c1407b80de02741c984f1009e0de4ab18809248e00cc2d8825500d60f8414b820d151e0f941a985ef0756119403b80cb00761302037c39309e2013c1bc95631012491c01985b104aa01acb9b80c9001a11941f0820d05c617ba027c0330b62013c04e9737009a0032027c04f0066327c4fe93db100620c4400925b08ee13c42d8806b005215c403d806f001a238420a85ef12c65182037c66704c2170c03783b514d21a02027c0330b6201ac01485710da2013c00682612e6e445c23d809d1012200c923883100f6028c21a85ef22fe1f1427740a3806616c40068261072614e403580290ae2367421684290c1e0e2c1e6867f00ee112c07a862a80f7148421d87610b05013e1c983e1082a0a5c32887011f960b5c1c585190a262342019c0a3113600cc07c854f0a7214f4027800d017e445c40092330ffa456423d80a305e61b442c184ef08c20db409680e70212035c91e813d066201ec19091b910b503e6027800d017e445c400923308f6028c13180f90b0604b406b814301ce48f413c414386d626da07cc89b0145031e28685068147013c00680bf005206d42b8404f8052013c0518033018e105405f84f1046a05c436880f92ac601843ff85cf0fa6177444d88ed09ee160c22b836c81f3028c01980c70e5e02fc470837902862d5a063c54f017e018459b40a3806603e405180bf0e5e031c2a78b39166e095c18c8aad11360ca2063c0a301f217a417980c7072623dc8ab40c78146083429c80f9017e11dc9ed87fd0ffe45643f091bf018e07ec2128223084e17bc1d088b1113613ba111c0bf0a5a183c327961883f7018405f40c781f2028c05f93db1012491c1bc8b5704ae1acc04e80c70d0e4c740a1cb4126365202063c20d0a7210bc10a842a814714ec00680bf0286028c04e860f01f20dcc2c180888147096c0638f6d0446028a0a1c53b001a096c05f9117100620c423d867f0c8613c434185bf01f20bcc0a191571136563ca9c85831a9a51f20a1c0f905e6560a07cc0bf005215c415e8ad2809f064c2b840338052013c019857115a644f405f4033809e026444d80bf09e214ac23894ab0ffe1f6c07c822504b6095c006837909de17a430f847d08265884357849d0066177207cc143009f013c07c80bf08e207ec13cc2f307260cc48ab86af017e226c0c6858303c6406c039836700c24ac45a441fb8326013a0dac26306d62b4a0c9c0bf0052018456940f9817e03e4030804e81f3013c236806d09e602fca55880101f20df45a4853709ee0ba417740f9809e0ba445e404f817e013c2f4800d0b7e0cc41bc861708da01b427994ab0ffe20048df925b24660f144458192809f0de4027846d00da13cc2d185ab033e02fc88a87fd0ffe20048f185cf237e496c91981b50d5e162c0c985dd0c2e184c30e853709ee0bbc006872f084a1894af5827923ba131c07c87fb092255ea0dac0290ae200cc3e985dc832714cc20287050e0e1bd40c98624809f02fc014857105e61b441c986f306f2013c03a80650d5e10142788471222a1ffc40091bf246606d439784250c4a57ac95891dd0b82177407284c709de14dcb3b85470d620c84b208d4d232106d6014857105e61b441c99115100248cc3ff91bf08e21bcc1bc804f00ca14cc3578405001a14ec30b87050e0e1bd40c9c4f1005215c495891dd0bba039c0fd84ee809f02fc01485710da20bcc1c986f30d5e14f420284712562177429b86bb0d7206d407088b31a9a05641a9819309b60e441d4919106ce013c42d8829106612243c781850c6210020dac0290ae21b4417983930de644543ff91bf0fb611c4357944f06f64a4c087c8ed001900a6153810f005206d408a80bf09e20de4ab187fd1002478c91996e50b6217a416784250c4a1b1c3898643064a0194036832b0a9e1b2c32380d70aa10cae14b8699056e0d4a192c029017e13c41bc956326ee2002167c72f021d06d6087872f005213bc212912d017d043e014800d017e043c1bc407b872617749618801246613c403d80ff103a0dec03286af253a0562087c52d08f64b0c40092330ffe46fc3ed84f1054e191c16783f50a6e13dc087806d01ae0dec1c396fb2e12153a0a1c0650285069634e944d2b324ee207ac3890db2151407a83ab2612139424b885e80c3476c030836a833720f4272807d079904ee00683e105c504e609681150b05026e333853a80c3) (q (ReplayFast.packedGroup 6 0x98c251881d141a172a0e7c24105a241d41f392c7039e0a8c84741cf88ce11ec57d41c182ce07020e4c03907a20ef40b3801b093207060e0887a83271d0c002803903ba53aa0a1c6dd028500160c9800502c61d0c0da81c9038a02b40bb82390a7e14ec37e9513038d07263a180ad02c600fcb138743000a064c0da800d00160c440e484031136263c2aa81b90ba1072611c81c780160c44006853b131e15542e884bf0373286c30641b58612002a0c9c00502c6035c397818b8016061e18883090aaa17442318a95103a152c357806d00d60f841c989b1020505861988158805700ac00640bd8a760e4c89c402b932211ec18485f6800b00ac14f808d02c61d0c08a8547024207b4056811b030e0a4c37086ef000a13940068489076a058433b840b07521994075871f0ac100ae0b18743022a08040908547015a046c0c386e10dde139400283b5079200aa002d361003e1a5400281970042067c11c803f2c4e279c298402b824212240b08405048a12c405e802a82371bac36f85ad0235061e09081c7000a12240b0853b0e3e09042b0819682c30484006818702c21b3430c40058d2a00140254187811a007c24483b5072614ec5dd93090dfa0f241d48340830700fc0e2417f801a264423d893482eb0dd45484163822a037c070801f10d1057e0ba802082871b840be414186120c44231404780da011a098c83d05ad028605082d6811f159c2ad808f0d7a14d4909842b095604d2047c42b0262159c047801f0aca1c3a098c0212daa023c0b985650ab6123442381d3013f065c06582410215017e020855b0b7a017c1d4885b0735023e2cd842a810b023c04f80b3010903d62c1812e81cb0a2c850828520d9030e34780f481734da427240b58932146428e894d004502c611f820680c3167c1cd403799d202d467f4031808204ba001c0b90161000601880c301b2000401b800300c23d9479a86670d2e5b647b1406181b2199c05e8de71ba61a5c0a0403180061a54061400380c20c1401b800300020034098878b01ca02f40188248826300bc0008061060a00340a18c5118a6000c454813101862afc19886df2dea342410d403180c20c1401b8003005e000407280bd0062075437193f5052237aa0a1c0bd0cda379a072c1b901b203920a0d6d91bc904c601780370dd61bbc0f140e59e863cd46ea8dd680c300dc001802f01862afc00f80e50b321a244118173044e091c69581430726091c030408b8d123e4a030c0610016022c14c82fb189d022e22081310116006c0a0408b9fe21a2413b80230d56022c2b093e282633fc400a805d00b209c4098952082872afc34480f588820ed2072c287157d00de55f8245157e00bc00181cf0002030c18280e504721a540068031045e3d0c55f8243028500c605e86711bc9001611c819680072afc0e28239005e000c78f81db045e0a6c01b4003805e076c00080bd0492374414d86e71bd5000601780010006076c07a8d1c80072afc0178343000300040af8ce51a4608ac10b8001044e3484043816302e6030c06c81d5039e4fd468f835100060c142d485f9281e1e343c1818b231a00141538d25006234b40bf869b0d4a45942c38d3682ff08ac886828f1a1500c621092ae80071a4c55f8441048e17ec9228d2b0e220bec1568186800334cc0cb8d2301862afc00082410d2e0c14336800c800334cc0cb8d230456339410b817302ea030c22980d91a6215e433b800d0d1e27ac1828d1f03c616a4018849b237608ac10b8317091e16243a4881b1a5a05ecaec93fd080a00040018750806317cc33b800d0456085c0bf848f0b120e6c40d8d2d02f65c04018417f8dce10e20afcd311a4608ac67282170186089c6908abf0d2a00343388305048e050e05d8d2a82834e3c05740f584560a6cabb40c381de03d406182d2827b134c27083e4823b009c1a981df07622622082c46d08ee17da077c0351e56072414d828d1f4e1b9c7bf40bb85f6002a044c3ab107a009a01acf61011200bc06c80351e9e07240778de301764b140438247048a075c0e98f951e7e3e847bf82fb055a07a2077cfa51ec2022401780351e9e07246f192c5010e075c0e9940f1f423dfc8c483510f26313201ac0351ec202ec962802f01120904077403589523cac6f181c901b23d8405d92c50b2600bc0bb82391f2a00d47d28f3f069a1dd43bb85a902f61e54a0882651efe19c4ab34035839200d47d0828d03b23dfa077c22703ae032a044c4a5020a03bc017808903721e2c1f4820d004a0d4a084c3e900190416044811d094903be01780ef021204f46dc89590c0218f41b785df020904f604480ef023b4fc40dc4109839212a410c81ff1f464fc47a740ef81de072410b8de281df129407796d502120864181817f011904269328f9d02fe0ee469941058b2e060c18183b70555040e18483110b6903e617e800a81eb339469180c11a5d039e41e807c81cb27ac0cb40d9833e00ba065c675017f1a64006406187e2002a019c509060d00a61f0800c801702fc014803300d601840054029806600a400580bf00c3018451140298016097417680cb0a0a02fc0c980610a961b444db8b490a8e00a402780f32c8211941c88b40819702fc00580cb001a1cbc0308b56819713c400582ed08f6040cba9804f01ce5a32027c4f104ba0bb496183a71002) (ReplayFast.packedGroup 6 0x57643c4869d02ce01140098015010e00042c180bd00c501160cb80051312167c021878902ce01c201ac0051312167c02195d90f121a740b38073043d00162bd80470b3e010c94584a7008a0014210801506ca00040b38457032e059c1654005808e01149458387000a003423c8034808b047c023928b070e129c00280130b3e010c3c4839d02ce04e42c1886502c60524060841b076a14941d794d3008a1392060c0472516129c255859f0d3a0e740b380c107f221bc09840c19f9618bc08581d702ae211a04fcfcb02a61492022c6a701810016023857b25160e1c2cf8043073610540cb8047002a0684002815d008a02f42c14045882a065c0ae8000800b129c20a869d032e238402380150086167c0b3800506ca2afc1658456800b129c0cb80130b3e010c3c4839d02ce047c002805700a604e42c184e5008a01a41fc886e80d3139429287290251001602181670b06108c4328005068a002c3138140808f167c021878902ce0d84034839b10b6011c20a83ac808f010c034809f2d7a003423c8046817b051409e409f82ce010c2cf878906c201a41cd885b08420eb2047c3450a7501a6021859f0f12059c1b08829073a0e1cacd808f00d2106c1e480bc80d3010c2cf878902ce0d841c3959b011e027c317811b0a4e01a20a9c6a710e101a6021859f0f12059c1b0821b070e566c085813d015e0b24034413d8292001208dc59f073a059c1dd83cd023504e62a38582823721bc30d84e4813f010c2cf878902ce0d841c3959b0d3a0e747e5851307f2027c1e6886f0776139204fc331013d023e1c396270b3e010c3c4869d02ce105414b83e9032e032c7e5808f0aa6181c289886f0d5a1234373823b12da078a047c08f085a0fe40c240c387d60032060d1450b6615d2059c3dd0ae9022e37983cb09c9021e09c813481070f0c25c83c6809b357c02687191afa30246038cef27ea02cc681811b028a160a026cd5f009a35f40608cee809b35fc6af813d009a1a54006878b04b619c46aa8d8319de022c05980871af6340c2be8441018612242028370809b04f46bf81531abe067c6c08677001a1a3c6c1804d0b4a36042bc8677010608642e28161102901366c08d5f0cee00343478d830be616940cf8579009a5a04219864b104e3604041821902c31fe4b33869d02dd01360068d5f0106360410c8d5f009a33bc0598d0282a735fc6c081531abe19dc006868f1b0615e433b80830432099415d879682a7357c041834d1af233bc0cb80b3047a340a09ecd7f0042357c09e813f8d2a003209eccef0166340c33881771b0503e681b826d01f241aa094c6a71d5d03c622b836481cb00e422b4093815a024a04bc093015a00b6049802d09c2136408a8153024e033c04b84e309a605ac2a38021007e21ec9d883ef1a861a3c11840cf812600b427080ad019e1a1c34a844e819f024caa9853a812f024c016801f2242060c43240938126011401680cd09c6138426c84d3022a151c00f81c5007e21ec04b80cf028a0d92067c1c5032e16649ff91ca812f024c0e28197007e007c01680f309c6138426c84d3022a151c04b81450f9a147c00586950d0e10c49878140812f071401f802d019a0d7a049c045005a03c407980cd0126051404b82c7007e27ac010802f0c02077c0ed863f2d35024e08a8153024e05ac0228093005a03c427184e109b2134c2a380cf00725af443d81f301ca00840dd863d02021a5409e40e5807200b4078807709c6134c0e981d70e7a1bca067c2d72d02122434a86970042056401f96d50b0221ea022c02d09c6138426c84d3022a151c067815306ea0114020887b03d606c43048129041a14ec38f945501ca008447f859f04a503962cb82f0808b033c29c802d01e6138c27084d909a6151c07281eb03624b6441d86090d2a18641da871f0252515409f804505e21bcc0ac81d10f35039608a80cf02a60dd429c802d01e6138c27084d909a6219401f80390042151c16b8695083a158430c83b50e3e03940ac8ffb28a9052e17d8d8a81cb10a41da8160819f00b40a281a8805b1d0c88d8127000a00e4a75802d03a6071401081930d2a02b40678415056e18d421440cf800a00e43a194eb11361d0c0028051005a00e4a7581d3038a025c06786e703260a0433381d10296067cb5e818b0226070413d80e50b4e1734409817b231a0ff400541c181820d3419d82d505120b120c5c0050e8600b40c98051007253ac0e9872f00421a5433381d102965af40b180d7032a062c1194193801a1d0c002803929d600b40e881d302960144b5e81630a8e071404b8499019e0e4c37084e5079a0f441c882410a7e002c8b081e100f2064c13181c6832741ac17c908e80f3006414a867105e900b60a580790059052e3a1800500a200e4b5e833129d501e63a18005007253ac0e68342805b1d0c05681c102c6064cb1380050e8600e4a7581c90d2a073c0af859d00f200b40754079881a0b440a5807909ae09f20e7d11b000a1d0c01c81930382072434a819700a25af414b8093022a049c2a384b50a4a18241de81cf09ca059c43741c9800a1d0c01c81c8839f070400287430072064c02896bd07a207263288687298e092a0e0c1630326589c16880050e8600e402896bd01ae0034b75801b093207241c981c109be0e4400586f30d5e14ecb1c86a1039e)))) (q (q (ReplayFast.packedGroup 6 0x18601f801d0a7201e401683b507ee10bc09680392d7a0ebc02884510cc6186201fc0010a72007403c802d076a0fdc2178583022a0dfc04b81490c321c843939698805b00b400e8079082a160c1eb402d803a01e420a81a7004200fc005801f07ae51841fc85130a724b6404b886502920d14016842301ae061c42d89e51fd900b620a8021007e007c64f96bd02be015c03e401d8a720074016820d042a10ba016c0a1003a008429c802d026a00fc29d83b507ee554c217811b00c1028629c802d026a0db4048c2970a76160c1a28096805b007401081970a72148408c96df1175007630c86cd0a8a1a5429c80a1038a08742228091121e1ec400e85830e4200b2050c00d04b6246c48e801f0b3208b43c58883022a546c005858308bd027e96489e880bf017c188830912d2174204ac41500c5024e10584cc811f06543c580d08117142c28c842880c7018c215407d92ae4a2a034c4bd0855017eb46831109cd01763489649041a018a02cc5390c5e1e1a025c83d2d7900ce04b8032808b160c077403d9b3a052c0fc4033811e0252011c079006a008c0188033007a02d438a403380f200c40118131006a123402580330a8a0ad4642801f00aa1b9c29d85a103de11a446a403380f200c4098803503ea00cc022801f0255011603c803503ea0114098801f10dd0116022802300f2012c098848d033e066a022c0350062008c01981a3009601e4098848d033e07d427084e300a616f42988185058207141ab8250806701e40258131004600d402c8567033207140cf848d00660154a9381690089016603c81310046067c246804b006a07d40b4886f00b201542ba819d092e1394234883880b3138426a819a809701e40188023006a027c38a404590a6033402e4033806a126442981c4806300c403c8131006a07d400f80330926125c1cd80b2806700d40118079026200c4022804b0dc62ff40fa801f10de07140f9803307365bec0b282d6806701e409880310066007c01a81f5004601141ee83e1070e14ec0a9813c809701e409880230062011401a81f5003e21bc246819f07b64f7c24980e70dda31a2022c035038a067c03c823905ae015403e83da806700c403c8131091a008c01a81f51fee07bcaec849307ba00cc0b4886f0aea1ae43768169033e00d42b4808b08d206da019c03100f204c40f78ff7004600d45fe86df0dc6007cb7d8469014100c60118079006a00f402080b5250209ca011c03503ea01e409880310046493412581f300b2032c02f812b0016094429d8415008a00cc1c984f707290116020935f0f120114034815d009500ce01a81f510de002c0198d0900ba00f4060405f90de04ac2a2813d1776134402f839680d313dc08181dd03be1b9c02888d480bb1e241b0405980b201e41ed812100160cc40814059806a008403480310046002c12581f304a201e40988059072a4f7c1cd8093082a010426f85af001a0c7c1cb872d08f2130c08886392e3a423a02cc079026200c40118251049607cc03480a7006a49340fa8537017a01740198397140204d42908059015e112427084df0b5e05b432081ac80b301644f2405d8926216c02c805d027221bc27240bd86ce014400040a7899e0f6404984a7014d024e1ca839b2572002405740698062008c0058251006a07d4049811506fe01e409880350aa207bc01e8021024218dc03481df020501a601a86910041008e0188079006a07d4011846902a601a40a28493026200f4aec83b1079a007c05e40698a6e124c08a803508d2151c03c81a9038a007c1bf81470292008416b885b094e107c02b8068804700c40118153806a07d40a28035038a05ac03c8131007a4f7c1cd81ef019604ac1dd8415019600f4098886f0a76115c2a287210e75008e0a2803d0a6e00d423481f5003e0114011805700a601e4098801f0236145c4ab414580f200d40e28141847a0b5a018c03500f202d40a28030816b00f404fc1c504720b5a018c14102d201e409880350f12071411c803106c2015416b4031806a071411c802100f204c43c4846902d2054c0c8818f10b6008c41480b507364d7c01880cd083e000c09c83cd0776027c2724153806a071411c80792876000a0a2c23703890506190814100f200d408a809706fe00840e28135047214dc80c82d6828305040cc81910a82097c0054141864205a403c8131006a07d409e8181031a18e209ec6d7077d04c62cb85910195021e4f580868037151c00d813d08861b8409884e4827b1264b0a80e3099504c608a959b0269006e2a3850b0a761b3443d84e50036566c13a83ce8253128c0dc85ca823b17ecb16411b8a6e15ca060c1df0206012a05ec86f10f502561cb853e810f077c0174079806a10f40108597082200d41334071812e160a018c0310259018e01a8020808f0fcc185840e803301e400c867b0ce60b62021c8470d72061201ac043000a1a7454b8035000a4fc40b380430b3e1e244c495d90d3a0e74023804500c601c41c7807306cd018e9f1824d049e063c0c688291032472a023c035000a4fc40b380430b3e1e244c480452bb21a740318139008e20a41b08023010e025428f86950762042c0e6868706c5021e0ba8582808f063c02382ff00e32a442c1406386ce01cc0004047875601cc0c7811c808b005406f8360806b00d4002859f0086) (q (ReplayFast.packedGroup 6 0x4ee4500804101be249c2c180ef08ea01e2021c06d005b327c6ce401981860c3a006c1b500320034174802d0766083a016c00d003214dc2c181150269006600c802d005f160c017402d801a006429b81b5022a04cc04b814900ee108a00cc00d0a6e006417481b50059006617483150032525c12b80650f7a08bc919858301fa045415c402d809e04e42c18537113600b401a946528961b9c0428096805b00b427b801f08d207d4034942508861aec0214069805a13dc24986e70dc2235441e94ee809f059410786e705e65bec8b981c280234b24005400d8002003403484f1106e49a43fe91590022088400580010022053c03484f1106e49a43fe9159001a1dac8f889f08023000403484f1106e49a44009233001a0044086808b114e2912008c01100d20034238804f0106226c52b408380d211c4027814f001a022c0418a648117226c008c14f00d200440068b031622020e499800a80d3053c0068be509da00445848bf300022f140348a5d00d6097415889e9022a596c3b08bd9013a116c06482db0eb21d4a034c89b013e002a008c00d054e00440a7833c8023000400684f1106e49a44009233029e4d540088bec801b00340349637001501a60a7800d054e4ca4034400d862e020c045814f012600345f389df0dee226c529808f1e95024e9b7800a811758043ff85cf0fa60dac12e91db062e0ba40a7808b011f0c9c005408b94b20bcc0d74083862e020c57f814f2bc62c2a041d6010ffe173c3e9814f160a4784005404b80025af4b40804b00a20cca03bcc9f0726151c04b803900ee5b3c00a805725160694b2082cd02850206249853709ee519442286dd009501ce1c980730756025403c802680e314dc08a8097026901a65f28aff2c662f9a031c03503550176000852d0a56171a011c2df004501560f281dd00aa5af202cc14f05cd00fe0008e6e807b0c6c046403780020202018c7ff0fb61ff43f093892ab2190c1cf80bf07ca183c1bd83ec80330c54046400d929e252c3b18be6800b0e4c09d4003800203440ca93f1040500060068003004a0064011803f0002160c29c843b0851000e006809b0d9a00c401f8019000a000402e865f0cc6160c29c857b001610ec1b68fcb0852147419c8035008205dc246806300b2000c04380bb007a362c01b40638082006401a803f000a016ca35883d0b0a0bcc05c405d8032000401191610e59003600c8001001900fe00c805d004600d40d4803f004a0aa4058405d8032000421582a901360d1406784ea80b7327c1dd88d0807f01c42bd40258e4e026a00cc0250032055c0028001007e016c18d833680b7007c000801902ae001401f8213004a0e4c1f28057063613ac2568017086100fe00c800104ae016c0b3816b02e211fc102803f08ee119413f861480b7009400c8157000a000402d831b03e1016e03180010032055c41d805d00a202bc08a805b00c6000400c81571076017402880af022a151c29c8a91093203ec24f84ea80bb000401284310626002a02dc03906fd0096012805b04ae1744232847700ba175202dc5390032055c000805b085213ac21d858302b205e42184063800200640ab853924310176000801900b9016e0008019004a11dc02d805d85be09fa02dc02508ee1194000801902ae001410980650baa0ba4a4b854b0f7a2f4c91992610601009602e805b00c6000471380010032055c002821309820094215406384ae17441a2800b067e13fc30681e724a10176000804480b7006404b8157000213aa00cc25b000a0004034808f00b6071405281450cde024c00c405b800201a429c86010c6a039a02cc0d303f1005e0ac8582800b005c02e80630b1a00140a98111026200040e2824d04524be200bc05d0062018c002815307fe005a018c5450135005e031805d0b1a00140b181530262183c29c800b0b7e000405e81eb022a005c13f8479011d005e057805100b6092c076808d06420c4c27385d508ce4acc416400580c6163429c800100b2007c4378031038a00140df883b0116458421484eb06da27cc28986eb002e042c0ac826a8063020c0008539028210a4018824105ad020e0008539028210a41bd80630c1e01742df806507b611e4041925b105e19f4321802282830174031858d003e000402c85190a26147c1fd80c702821bac00bc03910de012c00b83d310b65c420a0c00105ae0504120816c80c700040318069800201a20a9c58d02a505660a48096812b0cc41d58158801b0254006408f8cce023a02ec05d001900ce33380328037199c00d41758cce5bd20b7c667091105b6333853e8057199c01541698cce05fa0b2c1cb001901fe333807e82c7199c0fb41618cce1042024c6670091057621c800c82af083400641538cce23620a5c667128d05163338854827b199c31e41318cce208a095c6670c650486333862c8237199c10441118cce2432073c6671211032e33391ca8183199c3c540bd8cce240205ad48b001902ceab0800c814f549400640a18cce4dc2048c66729b501f634b800c80c31a3c006403f8d0e0032016c5e9001900762a29468802f005c437883c801f005c00796bc8003007400f802d005e000403984ac805b15ec048801d803a14e403c802d076a0fdc2178339007e01842c1811506fe025c01c81492d7a005c1d7861907ee41ec1c2849721cd) (ReplayFast.packedGroup 6 0xf403c86f0814303ac0509106802f0144373849328ca5bec08f8085002e03ac883803501430a6c802401181060042034c11f024e01a204fc311001502560488094813716540274099aaa6003204ac08f00f20e4416140938722023a025c08f01dd009602584f1000a0e0440487c300a6056c0054003804a000a019c0330005006e00d800280030004aec4091800205d4001408f800600040b7407f8006000403f408d800600040b0404980020124001408b84d2000a042c0030002052a041c001027a000a040d511000501f6000812b000501ee0018001024101de0018001023501cea47800280e33db4001406f9952000a034c0030002032a033c00300020282030c0010122000a02ec0030002500a02cc0c10005015e0008a9680ab0984001405384c6000a028c6170005013e0008d97000501360008604809700045e2404780022f1a021c0010219010600085fc80630004579402b800217da014c4590005009e2358002804711bc001401988e6000a00ac47b0005004e00085c680230c6c075400f8002000c09e81bc800b000c000800d000a07f4aa98582801b026c001400580060004239847b0bee098c002810d001600ac2768ad101ba1dac4ea9475178e041c57940058002000c23d847303fa05a42fb813706ce004c00a812300222752001c00509e200640018001001a171a001c003000a0034295814f09ce13fc8f9800a8007000400280030d5e003408a800f234e008c2e385cb0c1a14dc15c86ca801f226c0078023800a13c400cc0030d5e223c005400f80020014006805d0b8e16d4238806b25ee183400080f30da2001400685c708e213c402e92690ffa1f842a3965b067e1f142ea809700e202741f985cb157610dc1c9839f014500160068023000a1764000800d0032003c03285f700061abcb2887f30aee203cb2d831c800b000401181150032150c00780030a6e04d445980810009008e0078065001a13f40a7800b0692121200cc001001a17dc2f1801909fa174422e800a8033003408a802300320cfc2ec80970aa1006606e80188047003402c4019800200342fb852f09da178c1f98113001e019400186af07be2fac3f584c501d21f8418e8437013a1f12007c00d0ba200f4001800d00321b9c02682e1001d006600c800d029e11fc036806b0052184403983670b06003444d82e68033003400c400f863a0bac087861080070034001800f0033176404985d0801f0034001847f0ba214dc00c800f00ca01b403583b10c2228049088109007a01e401383ab06ce160c0ac826e8033000c00682e105d60c74308814f0c4d003ea3280012df6038406b800d000617442fb853306f6003c07e875f0fb646fc00c861f0636026494c84168033129c249800d000611fc03c80350032160c204848706ce00a43708088803300d403c84a701be124c006800308fe151c04b8019028e008c26483cd02861392011c001001a0b342728391079a044c0c440198812070c15f844c802f000430f831b020203aa007c0012bb200fc000800d020a0dec00185f70ba246b43ee841300f236740af8c9e8007003402e801900da005c29b8003127a52cc45e40038002005c011800f0032000c036800d020a0b740be818900f2519200bc0010046003c00c801700da003408284f100ba49a4400923324b600c416e812501ae03fc020929f078900c6000806d001a041488988bd01d200c42fe4041800201b491984f1001a5bb407f80fd01d20b94018c37d0bb5008e0008019002e000c01a806d09e2003402e9269100248cc011400f8002006400b800300da13c4006805d24d22004919800f006a008e06d85fd0eba51942ed400f8002003c00b801900da003408284f100ba49a4400923301b6111c2a5893d117a176c06b837b231d003e00c80030002018464f813f016e5af4028968100ae58b405380150a86003c0af80c710de038c27b804a800700040068105004611d4001858300c204fcb4080b7032e5af402980a900ae247c3a14023800201b4006810500f60004006810500da0234108806f1a81005e011889b0002008c0c68017001a00640828583009e03bc018807d027e0bcc31380d5016e0154b1383d48063000400c806d001a04140ae40238002005c00c806d001a04140218c9f2d02596c2c1815d009d005e000801900da003408280b3002e0dcc05a858301b216d464f815c802f140400b83968033053c278800d00ba49a43fe803100460004006811308e2006430585fd015a193430140238062008c278800d00ba49a43ff85cf02521f4c2f085db14e6002a011c001006213c4006805d24d2200491987ff0fb60ec49dc8a0106f6035c1fa860d0bfa104c0118035008e1792018c001001a019c2c1803107624ee423a8023003e044c020403180ce160c06c803109e2003402e92690ffe173c00683930052455c179855680cf000401884f1001a0174934880124661ffc2e787fd0fc20454b2d87610226027400f804111361f4c2db8067098a5972033c0010bea4ad40864031809e0e4c018404f801a13fc278805d24d21ff48ac84e700ce002a018c001001a171c01880c30baa0fcc23884f100ba49a440092330ffa1f8408a8761013a10dc262889b2cba16d2018c001001a171c23884f100ba49a40778583022a596c3b085d5013a00a401840418762))) (q (ReplayFast.packedGroup 5 0x212c3f880130bb2587c35b86f304fa281419880550c21004e00685450a6e0212003c017005600ec000800d09ce1744011801f0016004c06c80ef005a16d4047860d00820bccab7800700ea20e201dc001005600342e88023003e554c9778345271e05540478271012e1254159402b800200342e88023002e160caa98345011e025c015944f0766018a015c001001a160c1a280972aa6023c2e89115100248cc011800b0b9604a406e88a71136040c1504017810601ec32780ea8013148c290800d0012005c018808f0cc606cc228401780120454288800d003e1b34015824105ae005c01d804d08ad005e000800900560904218823b00320454288800d0d9a002c03f808d004216342cb890328ca040c2c286ef0b06005a015c0010012006408a8523001a002c5dd8321047a017c21840098002006408b81150232148428e8511001a007c3668545001601240e281970aba15942b5865b221e020c01f8883005603e402a8047009602bc1358009009b13dc07a404b838a09344ec82d6808f007c4ad935902e600ec08182a48057065c0068049003e15ac2b2855d11061b3408b81150a3a00c4015808f023a02ac07b4043801613dc9b785d8808302441988094807f1664033403d8002523484b4005800a0002018c091012500b6000832f24aa4452015c0910506023a012c0010032067c016401b80a2006427891d480270004013809101dd001600c804a8003000400980250003002c01580050002014c1868583007a00fc00d83230062596c3e2808f054600ca00dc2af0036003201fc00100a60cfc1a280310ede011a01ec00100a60daa015c001062e0ba4008820e8037554c0474001805600540a8800d0d9a0004296801b26f900de37986cd0019000635786b70002010c24984f728ca5bec37980e100ae00f200dc7ff237e47d40054017825a007c099812f01ca125400d40118dc2000400786e700221bbca3280350a6e01da008c6ef0002003c00b80110dda05441f18091011e02541c884e5025a00e4acd401b810e071200bc001062e003c0028011001a1bbc376801f0dce0b740298091011e02541ae839100ca160c3df8757019202741b9853100ea074c00d855f011900460008317000a014c13640018dce1bb401b80010bb2005c03e801105ba02540329658802f1adc0158019013e0cd2000c0370056006437386ed0dde1b8403e801102a2007c249853728ca5bec07080790002022400b8366806f005437081510dce4df427887ff1002173c919803f006e124ca3296fb01c2035c01e83f505e6010201fc01509e201448ea800a800300fc000859f014100f6026805b00d6) (q (ReplayFast.packedGroup 4 0xec0478cb704da32d400d81c5002200d42cc80691dc6513c009401b8006005430080590136006a00bc003002a00ac01d808f002e008200ac015005200ba001c01f00460e4400680030d9a0e4c0208451066610ec0a3801c8083045400c8149029a0d64062401f804602b41c88023012e031c00f8450800f47a4003403f8116001a000c3a5000100f629580008077014c00340398646001a007c00f162100de0078afc8063003c584402980520002013c027000100be0078bd8805b003c52e4023801a0004011858307c6006401680950a860e442c1812d00721b341c9801d11a24f841799157005e059c0b5856f0136081a017c02d0d9a006404a83910b0604b401c8393003a0334078402d81320cc4017402b8002008e04180808033000400c80990089007e331800c8037426c1cc826c802f00d401e8e26802758ec14e909a8023001c000801900a603e2007c00700a6000404f800f003209b2007c0070002114c029800f0b7e01bc005400f800e00040088051013e03ac009804f0bfe0174018808f08a20274048839300a6114c0078095006e019435780c9257e01ca009c00100a2027c075858d0b2a02441c98011006d002600080190089001e000800b000e006c000800d000e004400586f90a66014400486cd0622010c075870b00c2) (ReplayFast.packedGroup 2 0x6001401e8807100248cc003803b00da01c404e80910032002408a8761006e002c000803f0c86003c1a28032800b000c048800900da009401d8027005a00341a2800b1136423c01c80308007004400180048023005c00180150056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36390 : (runProg 6 (evenMask 217) (s36390,get4 s36390 0) p36390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [17, 24] [40] 0 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h87 h88 h90 h93 h112 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z7468,(R u1 Z3 1)⟩,⟨Z1098,(R Z5322 u112 112),Z1098,Z1098⟩,⟨(R u109 Z1936 109),(R Z5982 u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),(R Z6944 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4240,(R Z7652 u88 88),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1312 26),(R (R Z5459 u93 93) u112 112),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2081,Z6328,Z2081,Z2081⟩,⟨(R Z2865 u64 64),Z7118,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4550 u93 93),Z7834,(R (R u12 Z588 12) u16 16)⟩,⟨Z1487,Z5694,Z1487,Z1487⟩,⟨(R u45 Z2309 45),(R Z6736 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7257,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5206 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1754,Z5778,Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z6844,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,(R Z7357 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,Z7526,(R u65 Z32 65)⟩,⟨Z1114,(R Z5369 u93 93),Z1114,Z1114⟩,⟨Z1981,(R Z6058 u70 70),Z1981,Z1981⟩,⟨Z2756,(R (R Z6973 u70 70) u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u87 Z340 87),(R Z4308 u126 126),(R Z7680 u88 88),(R u87 Z340 87)⟩,⟨(R u26 Z1328 26),(R Z5483 u112 112),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2177,Z6416,Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R Z7180 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z700 78),Z4588,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1572,(R Z5716 u93 93),Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z6766 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3241 128),(R Z7296 u16 16),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z990,Z5252,Z990,Z990⟩,⟨(R u43 Z1789 43),(R Z5802 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,Z6881,Z2574,Z2574⟩,⟨Z3569,(R Z7383 u16 16),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,Z7578,(R u65 Z70 65)⟩,⟨(R u87 Z1190 87),(R Z5392 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,Z6210,Z2032,Z2032⟩,⟨(R Z2786 u126 126),(R Z6995 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u8 Z369 8),Z4476,Z7734,(R u8 Z369 8)⟩,⟨Z1392,Z5505,Z1392,Z1392⟩,⟨(R u43 Z2221 43),Z6506,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3011 43),Z7200,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z749 u16 16),Z4651,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1616 87),(R (R Z5736 u93 93) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6787,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3322,(R Z7318 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z1006,(R Z5272 u112 112),Z1006,Z1006⟩,⟨Z1859,Z5827,Z1859,Z1859⟩,⟨Z2644,(R Z6907 u70 70),Z2644,Z2644⟩,⟨Z3618,(R Z7411 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3955 u112 112),Z7628,(R u65 Z130 65)⟩,⟨(R u8 Z1220 8),(R Z5413 u126 126),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2056 8),(R Z6272 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2832 87),Z7038,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4516 u93 93),Z7772,(R u78 Z503 78)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z5668,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u107 Z2239 107),(R Z6713 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7231 u88 88),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4704 u112 112) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 Z1655 128),Z5757,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2509 113),(R Z6820 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3434,(R (R Z7337 u16 16) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z1039,Z5299,Z1039,Z1039⟩,⟨Z1881,(R Z5852 u126 126),Z1881,Z1881⟩,⟨(R u124 Z2668 124),(R (R Z6925 u16 16) u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3680,Z7436,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,Z7477,(R u65 Z19 65)⟩,⟨Z1102,(R Z5352 u93 93),Z1102,Z1102⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R Z6960 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4252,(R Z7656 u88 88),(R u1 Z201 1)⟩,⟨(R u26 Z1316 26),Z5464,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R Z2099 u72 72) u112 112),Z6336,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2869,Z7139,Z2869,Z2869⟩⟩,⟨⟨Z618,Z4560,Z7843,Z618⟩,⟨(R u26 Z1520 26),(R (R Z5700 u112 112) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2313 109),Z6742,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),Z7270,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),Z5212,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1769,(R Z5784 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2531 49),Z6849,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3517,(R Z7362 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z7552,(R u1 Z38 1)⟩,⟨Z1130,Z5374,Z1130,Z1130⟩,⟨(R Z1991 u70 70),(R Z6068 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2760,(R (R Z6977 u70 70) u88 88),Z2760,Z2760⟩⟩,⟨⟨Z344,(R Z4328 u93 93),Z7689,Z344⟩,⟨Z1361,Z5488,Z1361,Z1361⟩,⟨Z2200,Z6442,Z2200,Z2200⟩,⟨(R u113 Z2934 113),(R Z7185 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4602 u112 112),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1578,(R Z5721 u93 93),Z1578,Z1578⟩,⟨(R u45 Z2330 45),(R Z6770 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3250,(R Z7300 u16 16),Z3250,Z3250⟩⟩,⟨⟨Z994,Z5257,Z994,Z994⟩,⟨(R u107 Z1818 107),(R (R Z5809 u112 112) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R (R Z6889 u70 70) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3578,(R Z7388 u16 16),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,Z7588,(R u1 Z89 1)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5397,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2043,(R Z6236 u16 16),Z2043,Z2043⟩,⟨(R Z2809 u23 23),(R Z6999 u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4492,Z7739,(R (R u8 Z378 8) u16 16)⟩,⟨Z1397,(R Z5655 u93 93),Z1397,Z1397⟩,⟨(R u43 Z2225 43),Z6526,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3019 43),(R Z7215 u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨Z1625,(R (R Z5741 u93 93) u126 126),Z1625,Z1625⟩,⟨(R Z2456 u64 64),Z6796,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3339,(R Z7323 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z1010,Z5277,Z1010,Z1010⟩,⟨Z1864,(R Z5833 u126 126),Z1864,Z1864⟩,⟨Z2651,(R Z6911 u70 70),Z2651,Z2651⟩,⟨Z3635,Z7417,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4208,(R Z7636 u88 88),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u26 Z1255 26),Z5444,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2060,Z6296,Z2060,Z2060⟩,⟨Z2841,(R Z7053 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4520 u93 93),Z7782,(R u43 (R u12 Z522 12) 43)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z5675 u112 112),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u43 Z2243 43),(R Z6718 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3093 124),(R Z7236 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 Z1667 128),Z5762,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2513 113),(R Z6825 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R (R Z7341 u16 16) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z1063 u23 23),(R (R Z5305 u112 112) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1886,(R Z5858 u126 126),Z1886,Z1886⟩,⟨(R u124 Z2672 124),(R (R Z6929 u16 16) u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3688,Z7444,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7501 u88 88),(R u65 Z23 65)⟩,⟨Z1106,(R Z5361 u126 126),Z1106,Z1106⟩,⟨Z1965,(R Z6034 u70 70),Z1965,Z1965⟩,⟨Z2736,(R Z6964 u70 70),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z237 65),(R Z4272 u93 93),(R Z7667 u88 88),(R u65 Z237 65)⟩,⟨(R u26 Z1320 26),(R Z5468 u112 112),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6356 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z2877 128),Z7159,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u45 Z637 45),Z4568,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u26 Z1526 26),(R Z5707 u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2317 109),(R Z6752 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,Z7278,Z3211,Z3211⟩⟩,⟨⟨(R u87 Z969 87),(R Z5217 u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1774,(R Z5791 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z6853,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3525,(R Z7366 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R Z7569 u88 88),(R u1 Z42 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5380 u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z1995 u70 70),(R Z6170 u16 16),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2773,(R Z6982 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z354 8),Z4332,Z7695,(R u8 Z354 8)⟩,⟨Z1378,(R Z5494 u112 112),Z1378,Z1378⟩,⟨Z2204,(R Z6458 u88 88),Z2204,Z2204⟩,⟨(R u26 Z2953 26),(R Z7190 u88 88),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u78 Z720 78),Z4620,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1585,(R Z5726 u93 93),Z1585,Z1585⟩,⟨(R u45 Z2335 45),(R Z6774 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7305 u16 16),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z998,(R Z5262 u93 93),Z998,Z998⟩,⟨(R u107 Z1830 107),(R Z5816 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),(R Z6893 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3595,(R Z7393 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,Z7595,(R u65 Z115 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5402,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2048,(R (R Z6246 u16 16) u88 88),Z2048,Z2048⟩,⟨(R u87 Z2820 87),(R Z7004 u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4500,Z7754,(R u65 Z446 65)⟩,⟨Z1407,(R Z5659 u93 93),Z1407,Z1407⟩,⟨(R u107 Z2229 107),Z6554,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7220,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z773,(R Z4676 u112 112),Z773,Z773⟩,⟨Z1636,(R (R Z5746 u93 93) u112 112),Z1636,Z1636⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6806 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3378,(R Z7327 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z1023,Z5284,Z1023,Z1023⟩,⟨Z1870,Z5839,Z1870,Z1870⟩,⟨(R u124 Z2659 124),(R (R Z6917 u16 16) u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3654,(R Z7424 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4216,(R Z7641 u88 88),(R u12 Z161 12)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5450,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u8 Z2064 8),Z6305,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2847,(R Z7062 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4533 u93 93) u112 112),Z7787,(R u107 Z556 107)⟩,⟨(R u124 Z1446 124),Z5681,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6722 u70 70),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u124 Z3098 124),Z7242,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z906,Z5196,Z906,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5767,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z6833,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,(R Z7347 u16 16),Z3465,Z3465⟩⟩,⟨⟨(R Z1068 u23 23),(R Z5312 u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1890,(R Z5865 u112 112),Z1890,Z1890⟩,⟨Z2681,(R (R Z6934 u70 70) u88 88),Z2681,Z2681⟩,⟨Z3713,Z7451,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R Z7507 u88 88),(R u65 Z27 65)⟩,⟨Z1110,(R Z5365 u93 93),Z1110,Z1110⟩,⟨Z1969,(R Z6050 u70 70),Z1969,Z1969⟩,⟨Z2749,(R Z6968 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z263 8),Z4288,(R Z7675 u88 88),(R u8 Z263 8)⟩,⟨(R u26 Z1324 26),Z5475,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6404 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2889 u88 88),(R (R Z7176 u16 16) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4576,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1534,(R Z5711 u93 93),Z1534,Z1534⟩,⟨(R u109 Z2322 109),Z6760,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3236 u64 64),Z7288,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z980 87),(R Z5247 u93 93),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1780,(R Z5797 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3551,(R Z7375 u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R Z7573 u88 88),(R u65 Z63 65)⟩,⟨(R u87 Z1186 87),Z5386,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2020,Z6190,Z2020,Z2020⟩,⟨(R Z2782 u126 126),(R Z6987 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z360 8),Z4365,Z7720,(R u8 Z360 8)⟩,⟨Z1387,(R Z5499 u112 112),Z1387,Z1387⟩,⟨(R u43 Z2212 43),(R Z6476 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2975 124),Z7194,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z724,Z4636,Z724,Z724⟩,⟨(R u87 Z1603 87),(R Z5731 u93 93),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6779,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3317,(R Z7310 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z1002,(R Z5267 u93 93),Z1002,Z1002⟩,⟨Z1850,Z5822,Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z6902 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,Z7401,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,Z7600,(R u65 Z125 65)⟩,⟨Z1216,Z5407,Z1216,Z1216⟩,⟨Z2052,(R Z6260 u16 16),Z2052,Z2052⟩,⟨Z2827,(R Z7010 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u12 Z463 12),Z4512,Z7759,(R u12 Z463 12)⟩,⟨Z1411,Z5664,Z1411,Z1411⟩,⟨(R u107 Z2234 107),Z6646,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),(R Z7227 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z806 78),Z4692,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5753,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6812,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3397,(R (R Z7333 u16 16) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z1035,(R Z5290 u126 126),Z1035,Z1035⟩,⟨Z1877,(R (R Z5845 u112 112) u126 126),Z1877,Z1877⟩,⟨(R u124 Z2663 124),(R (R Z6921 u16 16) u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3671,(R Z7430 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4232,(R Z7646 u88 88),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1308 26),(R Z5455 u93 93),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u8 Z2068 8),Z6312,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2856,Z7101,Z2856,Z2856⟩⟩,⟨⟨(R u12 Z573 12),(R Z4538 u93 93),Z7806,(R u12 Z573 12)⟩,⟨Z1467,Z5686,Z1467,Z1467⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6727 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3115 45),Z7250,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z928,Z5200,Z928,Z928⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5772 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z6840,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3491,(R Z7353 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R Z1093 u93 93),Z5318,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1924 109),(R Z5965 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),(R Z6939 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3735,Z7457,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,Z7474,(R u1 Z8 1)⟩,⟨Z1099,Z5323,Z1099,Z1099⟩,⟨Z1939,(R Z5984 u88 88),Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z194,(R Z4246 u126 126),(R Z7653 u88 88),Z194⟩,⟨(R u26 Z1313 26),(R Z5460 u93 93),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2087,Z6330,Z2087,Z2087⟩,⟨(R Z2866 u64 64),Z7124,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4552 u93 93),Z7835,(R u12 Z589 12)⟩,⟨Z1488,(R Z5696 u126 126),Z1488,Z1488⟩,⟨(R u45 Z2310 45),Z6738,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3176,Z7259,Z3176,Z3176⟩⟩,⟨⟨(R Z934 u90 90),Z5207,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1755,(R Z5779 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6845,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3501,(R Z7358 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,Z7527,(R u65 Z34 65)⟩,⟨Z1115,(R (R Z5371 u93 93) u126 126),Z1115,Z1115⟩,⟨Z1983,(R Z6062 u70 70),Z1983,Z1983⟩,⟨Z2757,(R (R Z6974 u70 70) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z341,Z4312,(R Z7682 u88 88),Z341⟩,⟨(R u26 Z1330 26),Z5484,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2178,Z6422,Z2178,Z2178⟩,⟨(R u113 Z2924 113),(R Z7182 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z703 78),Z4592,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1573,(R Z5718 u93 93),Z1573,Z1573⟩,⟨(R u109 Z2327 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3242 128),(R Z7297 u16 16),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z991,(R Z5253 u112 112),Z991,Z991⟩,⟨(R u43 Z1792 43),Z5803,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2575,(R Z6884 u70 70),Z2575,Z2575⟩,⟨Z3572,(R Z7384 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7579,(R u65 Z71 65)⟩,⟨(R u87 Z1191 87),Z5393,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2035,Z6216,Z2035,Z2035⟩,⟨Z2787,(R Z6996 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z372 8),Z4480,Z7735,(R u8 Z372 8)⟩,⟨Z1393,(R Z5508 u126 126),Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z6510,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3015 43),(R Z7203 u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z752,Z4652,Z752,Z752⟩,⟨Z1617,(R Z5737 u93 93),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3325,(R (R Z7320 u16 16) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1007,Z5273,Z1007,Z1007⟩,⟨Z1860,(R Z5828 u112 112),Z1860,Z1860⟩,⟨Z2647,(R Z6908 u70 70),Z2647,Z2647⟩,⟨Z3619,Z7412,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z4190,(R Z7633 u88 88),Z139⟩,⟨(R u8 Z1221 8),Z5414,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2057,(R Z6278 u16 16),Z2057,Z2057⟩,⟨(R u87 Z2833 87),Z7043,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4517 u93 93),Z7774,(R (R Z509 u76 76) u90 90)⟩,⟨(R u12 Z1419 12),(R Z5670 u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2240 107),(R Z6714 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7232 u88 88),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4706 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 Z1658 128),(R Z5759 u126 126),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2510 113),(R Z6822 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3436,(R (R Z7338 u16 16) u88 88),Z3436,Z3436⟩⟩,⟨⟨(R Z1040 u88 88),(R Z5301 u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1882,(R Z5853 u112 112),Z1882,Z1882⟩,⟨(R u124 Z2669 124),(R (R Z6926 u16 16) u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3682,Z7438,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,Z7480,(R u65 Z20 65)⟩,⟨Z1103,Z5353,Z1103,Z1103⟩,⟨Z1959,Z5994,Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R Z6961 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4254,(R Z7657 u88 88),(R u65 Z231 65)⟩,⟨(R u26 Z1317 26),Z5465,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R Z2100 u72 72) u112 112),Z6342,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u128 Z2871 128),Z7141,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u45 Z631 45),Z4562,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1521,(R Z5701 u112 112),Z1521,Z1521⟩,⟨(R u109 Z2314 109),(R Z6748 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),Z7272,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z5213,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1770,Z5785,Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z6850,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3519,(R Z7363 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,Z7555,(R u1 Z39 1)⟩,⟨Z1139,Z5376,Z1139,Z1139⟩,⟨(R Z1992 u70 70),(R Z6094 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2763,(R (R Z6978 u70 70) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z345 87),Z4329,Z7690,(R u87 Z345 87)⟩,⟨Z1362,Z5490,Z1362,Z1362⟩,⟨Z2201,(R Z6452 u88 88),Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R Z7186 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4604 u112 112),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1579,(R (R Z5723 u93 93) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2331 45),(R Z6771 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3252,(R Z7301 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z995,(R Z5258 u93 93),Z995,Z995⟩,⟨(R u107 Z1819 107),(R Z5810 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R Z6890 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3579,(R Z7389 u16 16),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,Z7591,(R u1 Z91 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5398 u112 112),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2044,(R Z6238 u16 16),Z2044,Z2044⟩,⟨(R Z2810 u23 23),(R Z7001 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4494 u112 112),Z7742,(R (R u8 Z379 8) u16 16)⟩,⟨Z1398,(R Z5656 u93 93),Z1398,Z1398⟩,⟨(R u107 Z2226 107),Z6528,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7216,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z761,(R Z4673 u112 112),Z761,Z761⟩,⟨Z1626,(R Z5742 u93 93),Z1626,Z1626⟩,⟨(R Z2457 u16 16),Z6797,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3372,(R Z7324 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z1017,(R Z5280 u112 112),Z1017,Z1017⟩,⟨Z1866,Z5834,Z1866,Z1866⟩,⟨(R Z2652 u60 60),(R Z6912 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3639,Z7419,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4210 u93 93),(R Z7637 u88 88),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u26 Z1258 26),Z5445,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2061,Z6298,Z2061,Z2061⟩,⟨Z2843,(R (R Z7056 u16 16) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z531 43),(R Z4524 u93 93),Z7783,(R u43 Z531 43)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z5676,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u43 Z2244 43),(R (R Z6719 u70 70) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7238,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4730 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 Z1670 128),(R Z5763 u112 112),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2515 113),(R Z6827 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,(R Z7343 u16 16),Z3462,Z3462⟩⟩,⟨⟨(R Z1064 u23 23),(R Z5306 u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1887,Z5859,Z1887,Z1887⟩,⟨Z2673,(R (R Z6930 u16 16) u70 70),Z2673,Z2673⟩,⟨Z3707,Z7447,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R Z7502 u88 88),(R u65 Z24 65)⟩,⟨Z1107,Z5362,Z1107,Z1107⟩,⟨Z1966,(R (R Z6038 u16 16) u70 70),Z1966,Z1966⟩,⟨Z2742,(R Z6965 u70 70),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z239 65),Z4274,(R Z7668 u88 88),(R u65 Z239 65)⟩,⟨(R u26 Z1321 26),Z5469,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6364,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2878,Z7170,Z2878,Z2878⟩⟩,⟨⟨(R u45 Z638 45),(R Z4570 u112 112),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1528,(R Z5708 u93 93),Z1528,Z1528⟩,⟨(R u109 Z2319 109),Z6753,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3232 u64 64),Z7281,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z970,Z5218,Z970,Z970⟩,⟨Z1775,Z5792,Z1775,Z1775⟩,⟨(R u113 Z2552 113),Z6854,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3545,(R Z7368 u16 16),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R Z7570 u88 88),(R u1 Z43 1)⟩,⟨(R Z1146 u70 70),Z5381,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1996,Z6174,Z1996,Z1996⟩,⟨Z2776,(R Z6983 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z356 8),Z4337,Z7697,(R u8 Z356 8)⟩,⟨Z1381,Z5495,Z1381,Z1381⟩,⟨Z2205,(R Z6460 u88 88),Z2205,Z2205⟩,⟨Z2963,Z7191,Z2963,Z2963⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4624,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1588,(R (R Z5727 u93 93) u112 112),Z1588,Z1588⟩,⟨(R u45 Z2337 45),(R Z6775 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3299 128),(R Z7307 u16 16),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z999,(R (R Z5263 u93 93) u112 112),Z999,Z999⟩,⟨Z1833,(R Z5818 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z6895 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3609,(R Z7395 u16 16),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,Z7597,(R u65 Z116 65)⟩,⟨Z1212,(R Z5403 u112 112),Z1212,Z1212⟩,⟨Z2049,(R (R Z6248 u16 16) u88 88),Z2049,Z2049⟩,⟨Z2821,(R Z7005 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z449 65),(R Z4506 u126 126),Z7755,(R u65 Z449 65)⟩,⟨Z1408,(R (R Z5661 u93 93) u126 126),Z1408,Z1408⟩,⟨(R u107 Z2230 107),Z6556,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),Z7222,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z774,Z4680,Z774,Z774⟩,⟨(R Z1646 u16 16),(R (R Z5748 u93 93) u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2490 49),Z6807,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3392,(R Z7328 u16 16),Z3392,Z3392⟩⟩,⟨⟨Z1029,Z5286,Z1029,Z1029⟩,⟨Z1873,(R Z5841 u126 126),Z1873,Z1873⟩,⟨Z2660,(R (R Z6918 u16 16) u70 70),Z2660,Z2660⟩,⟨Z3656,(R Z7425 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z177,Z4220,(R Z7643 u88 88),Z177⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5452 u126 126),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u8 Z2065 8),Z6306,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2850,Z7071,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4534 u93 93) u112 112),Z7788,(R u107 Z557 107)⟩,⟨(R u124 Z1448 124),(R Z5682 u112 112),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6723 u70 70),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u124 Z3102 124),Z7244,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z921,(R Z5197 u93 93),Z921,Z921⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5768,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2520 113),Z6835,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3467,(R Z7348 u16 16),Z3467,Z3467⟩⟩,⟨⟨(R u87 Z1071 87),Z5315,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1892 45),(R (R Z5868 u112 112) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R Z6935 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3715,Z7453,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R Z7510 u88 88),(R u65 Z28 65)⟩,⟨Z1111,(R Z5366 u93 93),Z1111,Z1111⟩,⟨Z1970,(R Z6052 u70 70),Z1970,Z1970⟩,⟨Z2750,(R Z6969 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z272 u14 14),Z4292,(R Z7676 u88 88),(R Z272 u14 14)⟩,⟨(R u26 Z1325 26),(R Z5476 u112 112),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2155,Z6406,Z2155,Z2155⟩,⟨Z2893,(R Z7177 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z657 109),(R Z4582 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1537 26),(R (R Z5712 u93 93) u112 112),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2323 109),Z6762,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,(R Z7293 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z981 87),Z5248,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1781,Z5798,Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z6870,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3563,(R Z7378 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R Z7574 u88 88),(R u65 Z64 65)⟩,⟨(R u87 Z1187 87),(R Z5388 u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2021,Z6198,Z2021,Z2021⟩,⟨Z2783,(R Z6988 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z363 8),(R Z4470 u93 93),Z7721,(R u8 Z363 8)⟩,⟨Z1388,(R (R Z5501 u112 112) u126 126),Z1388,Z1388⟩,⟨(R u43 Z2213 43),(R Z6486 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2986 124),Z7195,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4644 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1604,(R Z5732 u93 93),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6781 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3318,(R Z7312 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z1003,Z5268,Z1003,Z1003⟩,⟨Z1853,(R Z5823 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z6904 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,Z7405,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,Z7601,(R u65 Z126 65)⟩,⟨(R u8 Z1217 8),(R Z5408 u112 112),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2053 8),(R Z6264 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2828 87),(R Z7023 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u12 Z474 12),(R Z4513 u93 93),Z7764,(R u12 Z474 12)⟩,⟨Z1412,Z5665,Z1412,Z1412⟩,⟨(R u107 Z2235 107),Z6658,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),(R Z7228 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u112 112),(R Z4694 u112 112),(R (R (R Z828 u72 72) u76 76) u112 112),(R (R (R Z828 u72 72) u76 76) u112 112)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5754,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6816,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3399,(R (R Z7334 u16 16) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z1036 u88 88),Z5291,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1878,(R Z5846 u112 112),Z1878,Z1878⟩,⟨Z2664,(R (R Z6922 u16 16) u70 70),Z2664,Z2664⟩,⟨Z3672,(R Z7432 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4234 u112 112),(R Z7647 u88 88),(R Z190 u72 72)⟩,⟨(R u26 Z1309 26),(R Z5456 u93 93),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2069 8),Z6314,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2859,(R Z7108 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u12 Z579 12),(R Z4540 u93 93),Z7819,(R u12 Z579 12)⟩,⟨Z1468,(R Z5688 u112 112),Z1468,Z1468⟩,⟨(R u45 Z2299 45),(R Z6729 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3121 45),Z7251,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z930 u90 90),Z5202,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1731,(R Z5774 u112 112),Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z6841,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R Z7354 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z1095,Z5319,Z1095,Z1095⟩,⟨(R u109 Z1925 109),Z5972,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),(R Z6940 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3756,Z7459,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3762,Z7475,(R u1 Z11 1)⟩,⟨Z1100,(R Z5325 u126 126),Z1100,Z1100⟩,⟨Z1943,Z5988,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6950 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4248 u126 126),(R Z7654 u88 88),(R u1 Z195 1)⟩,⟨(R u26 Z1314 26),(R (R Z5462 u93 93) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2096 u112 112),Z6332,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2867,Z7128,Z2867,Z2867⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4554,Z7837,(R (R u12 Z590 12) u16 16)⟩,⟨Z1489,Z5697,Z1489,Z1489⟩,⟨(R u45 Z2311 45),Z6739,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3179 u64 64),Z7263,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z936,Z5210,Z936,Z936⟩,⟨Z1756,(R (R Z5781 u112 112) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6846,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3506,(R Z7359 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z7533,Z35⟩,⟨Z1126,(R Z5372 u93 93),Z1126,Z1126⟩,⟨Z1986,(R Z6064 u70 70),Z1986,Z1986⟩,⟨Z2758,(R (R Z6975 u70 70) u88 88),Z2758,Z2758⟩⟩,⟨⟨(R u87 Z342 87),Z4322,(R Z7683 u88 88),(R u87 Z342 87)⟩,⟨(R u26 Z1333 26),(R Z5486 u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2195,Z6430,Z2195,Z2195⟩,⟨(R u113 Z2928 113),(R Z7183 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z709 78),Z4596,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1575,(R Z5719 u93 93),Z1575,Z1575⟩,⟨(R u109 Z2328 109),(R Z6768 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3244 128),(R Z7298 u16 16),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z992,Z5254,Z992,Z992⟩,⟨(R u43 Z1793 43),Z5806,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2576 49),(R (R Z6885 u16 16) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,(R Z7385 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3875,Z7584,(R Z87 u70 70)⟩,⟨(R u87 Z1193 87),(R Z5395 u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2038,Z6218,Z2038,Z2038⟩,⟨Z2795,(R Z6997 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4484,Z7736,(R (R u8 Z375 8) u16 16)⟩,⟨Z1394,(R Z5653 u93 93),Z1394,Z1394⟩,⟨(R u43 Z2223 43),Z6518,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3016 43),Z7205,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z755,(R Z4656 u112 112),Z755,Z755⟩,⟨(R u87 Z1618 87),(R (R Z5738 u93 93) u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6791,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3327,(R Z7321 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z1008,(R Z5275 u126 126),Z1008,Z1008⟩,⟨Z1862,(R (R Z5830 u112 112) u126 126),Z1862,Z1862⟩,⟨(R Z2649 u60 60),(R Z6909 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3620,Z7413,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z4192,(R Z7634 u88 88),Z141⟩,⟨(R Z1223 u23 23),(R Z5417 u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u8 Z2058 8),(R Z6286 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2834,Z7049,Z2834,Z2834⟩⟩,⟨⟨Z512,(R Z4518 u93 93),Z7776,Z512⟩,⟨(R u12 Z1421 12),Z5671,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2241 107),(R (R Z6715 u16 16) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7233 u88 88),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4708 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 Z1661 128),Z5760,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2511 113),(R Z6823 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,(R (R Z7339 u16 16) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z1041 u88 88),Z5302,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1884,(R (R Z5855 u112 112) u126 126),Z1884,Z1884⟩,⟨Z2670,(R (R Z6927 u16 16) u70 70),Z2670,Z2670⟩,⟨Z3683,Z7440,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,Z7484,(R u65 Z21 65)⟩,⟨Z1104,Z5355,Z1104,Z1104⟩,⟨Z1962,Z6006,Z1962,Z1962⟩,⟨Z2731,(R Z6962 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z4256,(R Z7658 u88 88),(R u65 Z232 65)⟩,⟨(R u26 Z1318 26),Z5466,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R (R Z2101 u72 72) u112 112),Z6344,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2872,Z7146,Z2872,Z2872⟩⟩,⟨⟨(R u45 Z633 45),Z4564,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1523,(R Z5703 u126 126),Z1523,Z1523⟩,⟨(R u109 Z2315 109),Z6749,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,Z7274,Z3183,Z3183⟩⟩,⟨⟨(R u87 Z967 87),Z5214,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1771,(R Z5788 u126 126),Z1771,Z1771⟩,⟨(R u113 Z2549 113),Z6851,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3521,(R Z7364 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R Z7567 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5377 u112 112),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1993 u70 70),(R Z6108 u16 16),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2764,(R (R Z6979 u70 70) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z346 87),Z4330,Z7691,(R u87 Z346 87)⟩,⟨Z1365,(R Z5492 u126 126),Z1365,Z1365⟩,⟨Z2202,(R Z6454 u88 88),Z2202,Z2202⟩,⟨Z2942,Z7188,Z2942,Z2942⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4608,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1582,(R Z5724 u93 93),Z1582,Z1582⟩,⟨(R u45 Z2332 45),(R Z6772 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3263,(R Z7302 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z996,(R Z5259 u93 93),Z996,Z996⟩,⟨(R u107 Z1827 107),(R Z5812 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R Z6891 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3589,(R Z7390 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,Z7592,(R u1 Z100 1)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5399,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2046,(R Z6242 u16 16),Z2046,Z2046⟩,⟨Z2816,(R Z7002 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z434 65),(R Z4496 u112 112),Z7744,(R u65 Z434 65)⟩,⟨Z1399,(R Z5657 u93 93),Z1399,Z1399⟩,⟨(R u107 Z2227 107),Z6536,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7217,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z767,(R Z4674 u112 112),Z767,Z767⟩,⟨Z1627,(R (R Z5743 u93 93) u112 112),Z1627,Z1627⟩,⟨(R (R Z2458 u16 16) u64 64),Z6800,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3373,(R Z7325 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z1018,Z5281,Z1018,Z1018⟩,⟨Z1867,(R Z5837 u126 126),Z1867,Z1867⟩,⟨(R Z2653 u60 60),(R Z6913 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3641,Z7421,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4212 u93 93),(R Z7638 u88 88),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u26 Z1261 26),Z5448,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u8 Z2062 8),(R Z6302 u88 88),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2844,(R Z7057 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z551 107),(R Z4528 u93 93),Z7784,(R u107 Z551 107)⟩,⟨(R u12 Z1430 12),(R Z5678 u126 126),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6720 u70 70),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7239,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4732 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1672 u88 88),Z5764,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2516 113),Z6829,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,(R Z7344 u16 16),Z3463,Z3463⟩⟩,⟨⟨(R Z1065 u23 23),(R Z5308 u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1888,(R Z5862 u126 126),Z1888,Z1888⟩,⟨(R u124 Z2674 124),(R Z6932 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3708,Z7448,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7503 u88 88),(R u65 Z25 65)⟩,⟨Z1108,(R Z5363 u93 93),Z1108,Z1108⟩,⟨Z1967,(R Z6042 u70 70),Z1967,Z1967⟩,⟨Z2745,(R Z6966 u70 70),Z2745,Z2745⟩⟩,⟨⟨(R Z244 u70 70),Z4276,(R Z7673 u88 88),(R Z244 u70 70)⟩,⟨(R u26 Z1322 26),(R Z5471 u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6384,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2880 128),(R Z7173 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4572 u112 112),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1530 26),(R Z5709 u93 93),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2320 109),Z6757,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u64 64),Z7283,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z971,(R Z5220 u126 126),Z971,Z971⟩,⟨Z1778,Z5795,Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z6857,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3546,(R Z7371 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R Z7571 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5384,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2017,Z6182,Z2017,Z2017⟩,⟨Z2779,(R Z6985 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z357 8),Z4338,Z7703,(R u8 Z357 8)⟩,⟨Z1382,(R Z5497 u126 126),Z1382,Z1382⟩,⟨Z2206,(R Z6470 u88 88),Z2206,Z2206⟩,⟨(R u26 Z2964 26),Z7192,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4630 u112 112),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1591,(R Z5728 u93 93),Z1591,Z1591⟩,⟨(R u109 Z2360 109),(R Z6776 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7308 u16 16) u88 88),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨Z1000,(R Z5264 u93 93),Z1000,Z1000⟩,⟨Z1837,Z5819,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z6899 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3610,(R Z7399 u88 88),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,Z7598,(R u65 Z117 65)⟩,⟨(R u8 Z1213 8),Z5404,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2050,(R Z6252 u16 16),Z2050,Z2050⟩,⟨(R u87 Z2822 87),(R Z7006 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z455,(R Z4508 u126 126),Z7756,Z455⟩,⟨Z1409,(R Z5662 u93 93),Z1409,Z1409⟩,⟨(R u107 Z2232 107),Z6562,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z7223,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z775,(R Z4688 u126 126),Z775,Z775⟩,⟨(R Z1647 u64 64),(R Z5749 u93 93),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2491 49),Z6808,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3394,(R Z7330 u16 16),Z3394,Z3394⟩⟩,⟨⟨Z1030,(R Z5287 u112 112),Z1030,Z1030⟩,⟨Z1875,Z5842,Z1875,Z1875⟩,⟨Z2661,(R (R Z6919 u16 16) u70 70),Z2661,Z2661⟩,⟨Z3660,(R Z7428 u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z183,Z4224,(R Z7644 u88 88),Z183⟩,⟨(R Z1304 u90 90),Z5453,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2066,Z6308,Z2066,Z2066⟩,⟨Z2852,Z7072,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4535 u93 93) u112 112),Z7791,(R u107 Z558 107)⟩,⟨(R u124 Z1457 124),Z5683,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2270 107),(R Z6725 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,Z7246,Z3105,Z3105⟩⟩,⟨⟨Z922,Z5198,Z922,Z922⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5769 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z6837,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3488,(R Z7349 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u87 Z1072 87),(R Z5316 u93 93),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1913,(R Z5871 u126 126),Z1913,Z1913⟩,⟨(R u49 Z2686 49),(R Z6936 u70 70),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3719,Z7455,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3811,Z7512,(R u65 Z29 65)⟩,⟨Z1112,(R Z5367 u93 93),Z1112,Z1112⟩,⟨Z1972,(R (R Z6054 u70 70) u88 88),Z1972,Z1972⟩,⟨Z2751,(R (R Z6971 u70 70) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z300,(R Z4294 u112 112),(R Z7678 u88 88),Z300⟩,⟨(R u26 Z1326 26),(R Z5479 u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2175,Z6410,Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R Z7178 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4584 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u78 Z1559 78),(R Z5713 u93 93),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2324 109),(R Z6764 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3238 128),(R Z7294 u16 16),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z986,Z5249,Z986,Z986⟩,⟨Z1782,(R Z5800 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z6871,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,(R Z7379 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R Z7575 u88 88),(R u65 Z65 65)⟩,⟨(R u87 Z1188 87),Z5389,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2022,Z6206,Z2022,Z2022⟩,⟨(R Z2784 u126 126),(R Z6990 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4472 u93 93),Z7728,(R u8 Z365 8)⟩,⟨Z1389,(R Z5502 u112 112),Z1389,Z1389⟩,⟨(R u43 Z2214 43),Z6494,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7196,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4648,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1606 87),(R (R Z5733 u93 93) u112 112),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6782,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3320,(R Z7313 u16 16),Z3320,Z3320⟩⟩,⟨⟨Z1004,Z5269,Z1004,Z1004⟩,⟨Z1856,Z5824,Z1856,Z1856⟩,⟨Z2626,(R (R Z6905 u70 70) u88 88),Z2626,Z2626⟩,⟨Z3616,Z7406,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3906,Z7602,(R u65 Z127 65)⟩,⟨(R u8 Z1218 8),(R (R Z5410 u112 112) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2054,(R Z6266 u16 16),Z2054,Z2054⟩,⟨Z2830,(R Z7025 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z4514 u93 93),Z7769,(R u26 (R u12 Z475 12) 26)⟩,⟨Z1413,Z5666,Z1413,Z1413⟩,⟨(R u107 Z2236 107),Z6666,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7229 u88 88),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z830,(R Z4696 u112 112),Z830,Z830⟩,⟨(R (R Z1651 u16 16) u64 64),Z5755,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6818 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3432,(R (R Z7335 u16 16) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z1037 u88 88),(R Z5293 u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1879,(R Z5848 u126 126),Z1879,Z1879⟩,⟨(R u124 Z2665 124),(R (R Z6923 u16 16) u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3674,Z7434,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4236 u112 112),(R Z7648 u88 88),(R Z191 u76 76)⟩,⟨(R u26 Z1310 26),(R Z5457 u93 93),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2076,Z6316,Z2076,Z2076⟩,⟨(R Z2861 u64 64),(R Z7109 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4546 u93 93) u126 126),Z7821,(R (R u12 Z586 12) u16 16)⟩,⟨Z1471,(R Z5691 u126 126),Z1471,Z1471⟩,⟨(R u45 Z2300 45),(R Z6732 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3143 109),Z7253,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z931 u90 90),(R Z5203 u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1742,Z5775,Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z6842,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,(R Z7355 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z1096,Z5320,Z1096,Z1096⟩,⟨(R u109 Z1930 109),Z5976,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R Z6941 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3758,Z7462,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7476,(R u1 Z18 1)⟩,⟨Z1101,Z5326,Z1101,Z1101⟩,⟨Z1949,Z5990,Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R (R Z6959 u70 70) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4250,(R Z7655 u88 88),(R u1 Z200 1)⟩,⟨(R u26 Z1315 26),(R Z5463 u93 93),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R (R Z2097 u72 72) u112 112),Z6334,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u128 Z2868 128),Z7131,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4556,Z7838,(R (R u12 Z591 12) u16 16)⟩,⟨Z1519,(R Z5698 u112 112),Z1519,Z1519⟩,⟨(R u45 Z2312 45),Z6740,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3180 u64 64),Z7266,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(R Z5211 u93 93),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1768,(R Z5782 u112 112),Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z6848,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3510,(R Z7360 u16 16),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,Z7535,(R u1 Z37 1)⟩,⟨Z1128,Z5373,Z1128,Z1128⟩,⟨Z1990,(R Z6066 u70 70),Z1990,Z1990⟩,⟨Z2759,(R (R Z6976 u70 70) u88 88),Z2759,Z2759⟩⟩,⟨⟨(R u87 Z343 87),(R Z4326 u93 93),Z7688,(R u87 Z343 87)⟩,⟨Z1360,Z5487,Z1360,Z1360⟩,⟨Z2196,Z6434,Z2196,Z2196⟩,⟨(R u113 Z2930 113),(R Z7184 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z710 78),Z4600,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1576,(R (R Z5720 u93 93) u112 112),Z1576,Z1576⟩,⟨Z2329,(R Z6769 u16 16),Z2329,Z2329⟩,⟨(R u128 Z3246 128),(R Z7299 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z993,(R Z5256 u126 126),Z993,Z993⟩,⟨(R u107 Z1815 107),(R Z5807 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R Z6888 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3575,(R Z7386 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7586,Z88⟩,⟨(R u87 Z1194 87),Z5396,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2041,(R Z6233 u16 16),Z2041,Z2041⟩,⟨Z2801,(R Z6998 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4488,Z7737,(R (R u8 Z377 8) u16 16)⟩,⟨Z1395,(R Z5654 u93 93),Z1395,Z1395⟩,⟨(R u43 Z2224 43),Z6520,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),Z7209,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z756,(R Z4668 u126 126),Z756,Z756⟩,⟨(R Z1621 u93 93),(R Z5739 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6794 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3328,(R Z7322 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z1009,Z5276,Z1009,Z1009⟩,⟨Z1863,(R Z5831 u112 112),Z1863,Z1863⟩,⟨(R Z2650 u60 60),(R Z6910 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3633,Z7414,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4206,(R Z7635 u88 88),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1254,(R Z5443 u93 93),Z1254,Z1254⟩,⟨(R u8 Z2059 8),(R Z6288 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2840,Z7050,Z2840,Z2840⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4519 u93 93),Z7777,(R u43 (R u12 Z519 12) 43)⟩,⟨(R u26 Z1424 26),Z5672,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2242,(R Z6717 u70 70),Z2242,Z2242⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7234 u88 88),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4716 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 Z1664 128),Z5761,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u113 Z2512 113),(R Z6824 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,(R (R Z7340 u16 16) u88 88),Z3439,Z3439⟩⟩,⟨⟨Z1042,(R Z5303 u112 112),Z1042,Z1042⟩,⟨Z1885,(R Z5856 u112 112),Z1885,Z1885⟩,⟨(R u124 Z2671 124),(R (R Z6928 u16 16) u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3684,Z7442,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R Z7489 u88 88),(R u65 Z22 65)⟩,⟨Z1105,(R Z5358 u112 112),Z1105,Z1105⟩,⟨Z1964,Z6008,Z1964,Z1964⟩,⟨Z2734,(R Z6963 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),(R Z4270 u93 93),(R Z7661 u88 88),(R u65 Z233 65)⟩,⟨(R u26 Z1319 26),Z5467,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6350,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2874 128),Z7155,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4566,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1524 26),Z5704,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2316 109),Z6751,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3184 u64 64),Z7276,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),Z5216,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1772,Z5789,Z1772,Z1772⟩,⟨(R u113 Z2550 113),Z6852,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3522,(R Z7365 u16 16),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R Z7568 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5378,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z1994 u70 70),Z6158,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2770,(R (R Z6980 u70 70) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z348 u72 72),Z4331,Z7693,(R Z348 u72 72)⟩,⟨Z1371,Z5493,Z1371,Z1371⟩,⟨Z2203,(R Z6456 u88 88),Z2203,Z2203⟩,⟨Z2946,Z7189,Z2946,Z2946⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4616 u126 126),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1584,(R Z5725 u93 93),Z1584,Z1584⟩,⟨(R u45 Z2334 45),(R Z6773 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7303 u16 16),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z997,(R Z5260 u93 93),Z997,Z997⟩,⟨(R u107 Z1828 107),Z5813,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R Z6892 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3591,(R Z7392 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,Z7593,(R u1 Z102 1)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5401 u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2047,(R Z6244 u16 16),Z2047,Z2047⟩,⟨(R u87 Z2817 87),(R Z7003 u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4498,Z7752,(R u65 Z440 65)⟩,⟨Z1400,(R (R Z5658 u93 93) u112 112),Z1400,Z1400⟩,⟨(R u107 Z2228 107),Z6552,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7218,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z772,(R Z4675 u112 112),Z772,Z772⟩,⟨Z1630,(R (R (R Z5745 u93 93) u112 112) u126 126),Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),Z6801,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3375,(R Z7326 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z1019,(R Z5283 u126 126),Z1019,Z1019⟩,⟨Z1869,(R Z5838 u112 112),Z1869,Z1869⟩,⟨(R Z2654 u60 60),(R Z6915 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3652,(R Z7423 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4214,(R Z7639 u88 88),(R u8 Z160 8)⟩,⟨Z1296,(R Z5449 u112 112),Z1296,Z1296⟩,⟨Z2063,(R Z6304 u88 88),Z2063,Z2063⟩,⟨Z2846,(R Z7059 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z554 107),(R Z4532 u93 93),Z7785,(R u107 Z554 107)⟩,⟨Z1444,Z5679,Z1444,Z1444⟩,⟨(R u43 Z2247 43),(R Z6721 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7240,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z883,Z5193,Z883,Z883⟩,⟨Z1678,(R Z5766 u126 126),Z1678,Z1678⟩,⟨(R u113 Z2517 113),Z6830,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3464,(R Z7345 u16 16),Z3464,Z3464⟩⟩,⟨⟨Z1067,Z5309,Z1067,Z1067⟩,⟨Z1889,(R (R Z5864 u112 112) u126 126),Z1889,Z1889⟩,⟨Z2677,(R Z6933 u70 70),Z2677,Z2677⟩,⟨Z3710,Z7449,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R Z7506 u88 88),(R u65 Z26 65)⟩,⟨Z1109,(R Z5364 u93 93),Z1109,Z1109⟩,⟨Z1968,(R Z6044 u70 70),Z1968,Z1968⟩,⟨Z2748,(R Z6967 u70 70),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z251 8),Z4284,(R Z7674 u88 88),(R u8 Z251 8)⟩,⟨(R u26 Z1323 26),Z5472,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6402 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2883 128),(R Z7175 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4574,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1532 26),(R Z5710 u93 93),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2321 109),Z6758,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3235 u64 64),Z7284,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),Z5221,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1779,Z5796,Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z6863,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3547,(R Z7372 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R Z7572 u88 88),(R u1 Z45 1)⟩,⟨(R u87 Z1185 87),(R Z5385 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2018,(R Z6186 u88 88),Z2018,Z2018⟩,⟨(R Z2781 u126 126),(R Z6986 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4362 u126 126),Z7710,(R u8 Z359 8)⟩,⟨Z1383,Z5498,Z1383,Z1383⟩,⟨(R u43 Z2210 43),(R Z6472 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u26 Z2965 26),Z7193,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z4632 u112 112),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R Z1594 u23 23),(R (R Z5730 u93 93) u126 126),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6777 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u128 (R (R Z3314 u112 112) u126 126) 128),(R Z7309 u16 16),(R u128 (R (R Z3314 u112 112) u126 126) 128),(R u128 (R (R Z3314 u112 112) u126 126) 128)⟩⟩,⟨⟨Z1001,(R (R Z5266 u93 93) u126 126),Z1001,Z1001⟩,⟨Z1849,(R Z5821 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R Z6901 u16 16) u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,Z7400,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,Z7599,(R u65 Z118 65)⟩,⟨(R u8 Z1215 8),(R Z5406 u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2051,(R Z6256 u16 16),Z2051,Z2051⟩,⟨(R u87 Z2823 87),(R Z7007 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z459,Z4510,Z7757,Z459⟩,⟨Z1410,Z5663,Z1410,Z1410⟩,⟨(R u107 Z2233 107),Z6578,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z7225,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z776,Z4690,Z776,Z776⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5752 u93 93) u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),Z6809,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3395,(R (R Z7332 u16 16) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z1031,Z5288,Z1031,Z1031⟩,⟨Z1876,(R Z5843 u112 112),Z1876,Z1876⟩,⟨(R u124 Z2662 124),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3665,(R Z7429 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4228,(R Z7645 u88 88),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5454 u93 93),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u8 Z2067 8),Z6310,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2853,Z7080,Z2853,Z2853⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4536 u93 93) u112 112),Z7792,(R Z559 u76 76)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5685 u126 126),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6726 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u45 Z3108 45),Z7248,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z925,Z5199,Z925,Z925⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5770,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z6839,Z2522,Z2522⟩,⟨Z3489,(R Z7351 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z1078,Z5317,Z1078,Z1078⟩,⟨(R u109 Z1918 109),Z5964,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R Z6937 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3733,Z7456,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3813,Z7522,(R u65 Z30 65)⟩,⟨Z1113,(R (R Z5368 u93 93) u112 112),Z1113,Z1113⟩,⟨Z1975,(R (R Z6056 u70 70) u88 88),Z1975,Z1975⟩,⟨Z2754,(R (R Z6972 u70 70) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z309 8),Z4300,(R Z7679 u88 88),(R u8 Z309 8)⟩,⟨(R u26 Z1327 26),Z5480,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2176,Z6414,Z2176,Z2176⟩,⟨Z2916,(R Z7179 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z698 78),Z4586,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R Z5715 u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 Z2325 109),(R Z6765 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3239 128),(R (R Z7295 u16 16) u88 88),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z989,Z5250,Z989,Z989⟩,⟨Z1784,Z5801,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z6872,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,(R Z7381 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R Z7576 u88 88),(R u65 Z69 65)⟩,⟨(R u87 Z1189 87),Z5391,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2029,Z6208,Z2029,Z2029⟩,⟨(R Z2785 u126 126),(R Z6992 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u8 Z366 8),Z4474,Z7733,(R u8 Z366 8)⟩,⟨Z1390,(R Z5504 u126 126),Z1390,Z1390⟩,⟨(R u43 Z2216 43),Z6498,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,Z7198,Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),Z4649,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1615 87),(R Z5734 u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6784,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3321,(R Z7314 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z1005,Z5271,Z1005,Z1005⟩,⟨Z1858,(R Z5826 u126 126),Z1858,Z1858⟩,⟨Z2628,(R Z6906 u70 70),Z2628,Z2628⟩,⟨Z3617,Z7409,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3926,Z7603,(R u65 Z128 65)⟩,⟨Z1219,(R Z5411 u112 112),Z1219,Z1219⟩,⟨Z2055,(R Z6270 u16 16),Z2055,Z2055⟩,⟨(R u87 Z2831 87),(R Z7032 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4515 u93 93),Z7770,(R u78 Z492 78)⟩,⟨(R u26 Z1414 26),(R Z5667 u112 112),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2238 107),Z6694,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7230 u88 88),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4702 u112 112) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1652,(R Z5756 u112 112),Z1652,Z1652⟩,⟨(R u113 Z2508 113),(R Z6819 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3433,(R (R Z7336 u16 16) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5298 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1880,Z5849,Z1880,Z1880⟩,⟨Z2667,(R (R Z6924 u16 16) u70 70),Z2667,Z2667⟩,⟨Z3677,Z7435,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4238,(R Z7650 u88 88),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1311 26),(R Z5458 u93 93),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2078,Z6326,Z2078,Z2078⟩,⟨(R Z2864 u64 64),(R Z7112 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4548 u93 93) u126 126),Z7833,(R (R u12 Z587 12) u16 16)⟩,⟨Z1477,(R Z5693 u112 112),Z1477,Z1477⟩,⟨(R u45 Z2301 45),Z6735,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3145 109),Z7255,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z932,Z5204,Z932,Z932⟩,⟨Z1752,(R Z5777 u126 126),Z1752,Z1752⟩,⟨(R u49 Z2526 49),Z6843,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,(R Z7356 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z1097,Z5321,Z1097,Z1097⟩,⟨(R u109 Z1931 109),Z5978,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R Z6942 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3759,Z7466,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36390 ok36390)
