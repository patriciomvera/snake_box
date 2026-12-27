import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s26343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927841584031490102) (lf 57349) (lf 57349)) (node (lf 8633913990596238000266) (lf 9372026966613175435342) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 846777896021721124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 958565)) (node (node (lf 109962438189188) (lf 7084306415907579953182) (lf 109962438189188) (lf 109962438189188)) (node (lf 16174686377) (lf 1044923083607834632) (lf 16174686377) (lf 16174686377)) (node (lf 729173) (lf 8707718983484380266544) (lf 729173) (lf 729173)) (lf 1148555360443678910)) (node (node (lf 2080595987) (lf 7600878305864728363048) (lf 2080595987) (lf 2080595987)) (node (lf 11584834533905444192282) (lf 1153018271159943182) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15906676933) (lf 8781695128555888640080) (lf 15906676933) (lf 15906676933)) (lf 3195205)) (node (node (lf 10847144912192639614982) (lf 864791189114060854) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 801734202898137130) (lf 1630403) (lf 1630403)) (lf 131957302050988) (lf 3383707))) (node (node (node (lf 1597579) (lf 1080966172667043898) (lf 1597579) (lf 1597579)) (node (lf 12685025453) (lf 116011094540324) (lf 12685025453) (lf 12685025453)) (node (lf 44535523156041) (lf 1153049058962374692) (lf 44535523156041) (lf 44535523156041)) (lf 17114783927)) (node (node (lf 10671480971) (lf 6863008537417445982238) (lf 10671480971) (lf 10671480971)) (node (lf 3825623077) (lf 8707610875103090622472) (lf 3825623077) (lf 3825623077)) (node (lf 2056347) (lf 936852088532107314) (lf 2056347) (lf 2056347)) (lf 3375377)) (node (node (lf 12684845205) (lf 7822320299542938452008) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029082) (lf 828750302298963988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15503777959) (lf 3408207)) (node (node (lf 31338833174537) (lf 864793388137316410) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503794375) (lf 1071953479075741744) (lf 15503794375) (lf 15503794375)) (lf 17114718439) (lf 900827138461597726))) (node (node (node (lf 1351813) (lf 927851479636181027) (lf 1351813) (lf 1351813)) (node (lf 16040583345) (lf 127557510332520) (lf 16040583345) (lf 16040583345)) (node (lf 1745107) (lf 1153035864956862502) (lf 1745107) (lf 1745107)) (lf 2056315)) (node (node (lf 3422724115) (lf 864777994974527518) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 882808890184990728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 1153051259327840312) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 720663361889681550) (lf 9371765739143089799212) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216705567) (lf 882808890990297108) (lf 69823216705567) (lf 69823216705567)) (lf 15638241481) (lf 3514795)) (node (node (lf 128104447402149) (lf 9372026955618059157562) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 107764757299268) (lf 110514274869385) (lf 110514274869385)) (lf 13577312605488510795824) (lf 864783498371137576))) (node (node (node (lf 13356032135) (lf 131954482479180) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176731336846) (lf 1071986467847127148) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 680007) (lf 846774598292095024) (lf 680007) (lf 680007)) (lf 2089087)) (node (node (lf 450583) (lf 8855392005370522796062) (lf 450583) (lf 450583)) (node (lf 1515577) (lf 1153049057083326472) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 1071984267280367720) (lf 1876069) (lf 1876069)) (lf 3506485)) (node (node (lf 1466531) (lf 927836086473424940) (lf 1466531) (lf 1466531)) (node (lf 9371810785588751548574) (lf 936838893184614436) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16040943787) (lf 3408241)) (node (node (lf 6789194545579406164104) (lf 927851479636213832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893197963) (lf 140753327358060) (lf 13893197963) (lf 13893197963)) (lf 9445818464107210014896) (lf 1080958476085461027)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144014371850010678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 140751649439752) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858300559) (lf 882808892064038948) (lf 114912858300559) (lf 114912858300559)) (lf 134706416615636)) (node (node (lf 1269899) (lf 7822176178857304195102) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 6493992579054663139336) (lf 1466419) (lf 1466419)) (node (lf 761883) (lf 8707800048277673082928) (lf 761883) (lf 761883)) (lf 2105585)) (node (node (lf 1269907) (lf 7379535391378320605224) (lf 1269907) (lf 1269907)) (node (lf 105016045559987) (lf 1062952875682791438) (lf 105016045559987) (lf 105016045559987)) (node (lf 15369543845) (lf 1153052362060709992) (lf 15369543845) (lf 15369543845)) (lf 3375433)) (node (node (lf 12282290311) (lf 9371810780636921724982) (lf 12282290311) (lf 12282290311)) (node (lf 97926681079912863791333380) (lf 882798996190953514) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 69826572574827) (lf 3506559))) (node (node (node (lf 1089541) (lf 900825489529700416) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 950373881725190182) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965263) (lf 846773498109362214) (lf 7583965263) (lf 7583965263)) (lf 17249001705)) (node (node (lf 13892706439) (lf 7600878300367170224158) (lf 13892706439) (lf 13892706439)) (node (lf 7852154917) (lf 7674611221371986198536) (lf 7852154917) (lf 7852154917)) (node (lf 761933) (lf 1153051258925187122) (lf 761933) (lf 761933)) (lf 3375385)) (node (node (lf 1548449) (lf 1080956277062467624) (lf 1548449) (lf 1548449)) (node (lf 12953559227) (lf 1062937482922655764) (lf 12953559227) (lf 12953559227)) (lf 13282160193960349040712) (lf 3375445)) (node (node (lf 26940786647049) (lf 9371810782835944980538) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777927) (lf 103366039699506) (lf 15503777927) (lf 15503777927)) (lf 1974385) (lf 954852741804097566))) (node (node (node (lf 13221798021) (lf 1080973874818842696) (lf 13221798021) (lf 13221798021)) (node (lf 16040419495) (lf 17181597884) (lf 16040419495) (lf 16040419495)) (node (lf 1744981) (lf 8707655929791062081578) (lf 1744981) (lf 1744981)) (lf 8523833403)) (node (node (lf 12013756563) (lf 9371810767442782191646) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 1071960074534895624) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876131) (lf 1062953978281427006) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 855771350710796430) (lf 7822257251347178405932) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691372703) (lf 1098981673104474132) (lf 106115691372703) (lf 106115691372703)) (lf 132506789159081) (lf 3342691)) (node (node (lf 128105521160359) (lf 8855337980866691924032) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 130854501482606) (lf 128107132035269) (lf 128107132035269)) (lf 132507192074449) (lf 927833893154439208))) (node (node (node (lf 73733) (lf 1080977167783411779) (lf 73733) (lf 73733)) (node (lf 4362477613) (lf 720657313366704136) (lf 4362477613) (lf 4362477613)) (node (lf 974919) (lf 8560118009296671146032) (lf 974919) (lf 974919)) (lf 14093884496544365527102)) (node (node (lf 10671546503) (lf 6862963506918730334248) (lf 10671546503) (lf 10671546503)) (node (lf 3825655849) (lf 765699907113009166) (lf 3825655849) (lf 3825655849)) (node (lf 7047258149) (lf 140753327587436) (lf 7047258149) (lf 7047258149)) (lf 3359035)) (node (node (lf 125905692598437) (lf 8855364991469339918380) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047669808) (lf 1098968479770247204) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7584194667) (lf 3252619)) (node (node (lf 8560118009301034123400) (lf 8855365006862502707272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59929625468997) (lf 846768000416923684) (lf 59929625468997) (lf 59929625468997)) (lf 9445818463007429755056) (lf 1144021519279570988)))) (node (node (node (node (lf 1335429) (lf 900822184887795747) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 116009483894820) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532717199) (lf 1071960076413943844) (lf 131405532717199) (lf 131405532717199)) (lf 8523800631)) (node (node (lf 13624500363) (lf 6862963501421172195358) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 7674584199774221926408) (lf 102816619585683) (lf 102816619585683)) (node (lf 614427) (lf 8707908134668730171440) (lf 614427) (lf 614427)) (lf 3219847)) (node (node (lf 10671579275) (lf 7379562412976084877352) (lf 10671579275) (lf 10671579275)) (node (lf 138001394393267) (lf 8781587005880947834894) (lf 138001394393267) (lf 138001394393267)) (lf 7449927719) (lf 3490121)) (node (node (lf 1384489) (lf 927841584031563830) (lf 1384489) (lf 1384489)) (node (lf 1026937276696404162) (lf 140748898172970) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 13503521126143666995278) (lf 774708756708950046))) (node (node (node (lf 2483200005) (lf 927847087293972544) (lf 2483200005) (lf 2483200005)) (node (lf 11879669927) (lf 950367285326413872) (lf 11879669927) (lf 11879669927)) (node (lf 7583965257) (lf 846777896155938854) (lf 7583965257) (lf 7583965257)) (lf 17248985273)) (node (node (lf 5435940873) (lf 7084387480700872769566) (lf 5435940873) (lf 5435940873)) (node (lf 7852204053) (lf 8560081958509419560968) (lf 7852204053) (lf 7852204053)) (node (lf 17248690337) (lf 1044938479991849016) (lf 17248690337) (lf 17248690337)) (lf 3490073)) (node (node (lf 10551960965571011592206) (lf 8855392010868080934952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244535) (lf 846767999343181844) (lf 35738356244535) (lf 35738356244535)) (lf 13282160193960348811304) (lf 3490133)) (node (node (lf 57727112224777) (lf 927843783054819386) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 103366442352696) (lf 44535120437257) (lf 44535120437257)) (lf 62129856913489) (lf 1144003926154002462))) (node (node (node (lf 9597689991) (lf 1144024269602144328) (lf 9597689991) (lf 9597689991)) (node (lf 12819161231) (lf 1071972722542493758) (lf 12819161231) (lf 12819161231)) (node (lf 102762974726248130400632852) (lf 882808892466692138) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315707)) (node (node (lf 5704425491) (lf 8855337962174994251806) (lf 5704425491) (lf 5704425491)) (node (lf 101717107859607) (lf 8560145008904202862600) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 1062957276816310340) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 1581217) (lf 7600923344060025405484) (lf 1581217) (lf 1581217)) (node (lf 140200551866551) (lf 747687708834709540) (lf 140200551866551) (lf 140200551866551)) (lf 7315742763) (lf 3309929)) (node (node (lf 128104984289445) (lf 1080969471202000960) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044949476249747652) (lf 1062953976402378814) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 132507057856721) (lf 837764099630121004))) (node (node (node (lf 4899282953) (lf 1080980466318344259) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446953) (lf 747685508200841224) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728711) (lf 882808892869345328) (lf 1728711) (lf 1728711)) (lf 141304358985919)) (node (node (lf 1543675913) (lf 7600833269868454576168) (lf 1543675913) (lf 1543675913)) (node (lf 4362543145) (lf 855771899660582926) (lf 4362543145) (lf 4362543145)) (node (lf 7852564549) (lf 8707908142365311565886) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 8412490009117514285188) (lf 9372026947921477763116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926222979120) (lf 801732003874881574) (lf 175926222979120) (lf 175926222979120)) (lf 7315693645) (lf 3375485)) (node (node (lf 10994736881380184383522) (lf 954876376337989708) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 12249124504285802504266) (lf 1153012775078117412) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16846332147) (lf 900819985864507427)))) (node (node (node (node (lf 1335431) (lf 927843783054745658) (lf 1335431) (lf 1335431)) (node (lf 15906218155) (lf 14161510560) (lf 15906218155) (lf 15906218155)) (node (lf 1071971074416656526) (lf 8560226089090658467876) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2023607)) (node (node (lf 1171471) (lf 7600833264370896437278) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 6494001586253917896712) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2056403) (lf 1153051258790969392) (lf 2056403) (lf 2056403)) (lf 3326211)) (node (node (lf 10805797013) (lf 8855301938875533361192) (lf 10805797013) (lf 10805797013)) (node (lf 138001528610987) (lf 738678309751390228) (lf 138001528610987) (lf 138001528610987)) (lf 16577847527) (lf 3440973)) (node (node (lf 57727112241189) (lf 7822347328837284118582) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276495052932) (lf 855780696961564720) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194343) (lf 878304192522305566))) (node (node (node (lf 10000343173) (lf 1080971125838446656) (lf 10000343173) (lf 10000343173)) (node (lf 12819243175) (lf 140751649767472) (lf 12819243175) (lf 12819243175)) (node (lf 16174948553) (lf 1044938478783889446) (lf 16174948553) (lf 16174948553)) (lf 140753999134904)) (node (node (lf 149538950479886) (lf 7822257243650597011486) (lf 149538950479886) (lf 149538950479886)) (node (lf 34638441930791) (lf 846777894142672904) (lf 34638441930791) (lf 34638441930791)) (node (lf 843877) (lf 7674701319752812838968) (lf 843877) (lf 843877)) (lf 3440927)) (node (node (lf 86441664369572064459407374) (lf 819749695282135084) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956087) (lf 8707655917696434176020) (lf 69823350956087) (lf 69823350956087)) (lf 15638257865) (lf 3391835)) (node (node (lf 57728185999369) (lf 8855364999165921312826) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 1062950677867495480) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129722695729) (lf 819747502097350696))) (node (node (node (lf 10134610055) (lf 116559171977292) (lf 10134610055) (lf 10134610055)) (node (lf 855780697633505422) (lf 1071972723750453328) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 134154714497172) (lf 1071960076816597034) (lf 134154714497172) (lf 134154714497172)) (lf 208915397509228)) (node (node (lf 14295408773) (lf 1080950779504328734) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 8707800026287440527368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990851) (lf 1071971073140834384) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 417827) (lf 900814488574951468) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 828752502127525924) (lf 12819292319) (lf 12819292319)) (lf 15906726091) (lf 3211631)) (node (node (lf 101716705222793) (lf 9371873836529263165504) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044949476249731208) (lf 1071984265401319528) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507057660081) (lf 107213927055404))) (node (node (node (lf 109960357789828) (lf 1144046259834699888) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879686313) (lf 103364831543304) (lf 11879686313) (lf 11879686313)) (node (lf 1630359) (lf 1071960077219250224) (lf 1630359) (lf 1630359)) (lf 1153061709118619886)) (node (node (lf 1261056277933637652) (lf 6863008542915004121128) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 105565532897448) (lf 846766899428884494) (lf 105565532897448) (lf 105565532897448)) (node (lf 16443580645) (lf 8707800059272789360708) (lf 16443580645) (lf 16443580645)) (lf 3506497)) (node (node (lf 10846928731713944436742) (lf 7600896327959819272246) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 9445602264933595480224) (lf 1044926383753330726) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507057823917) (lf 3473789)) (node (node (lf 11611234443) (lf 1144030862041055308) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 7674638258362913259556) (lf 61028331806735) (lf 61028331806735)) (lf 9224480056519836713138) (lf 100060658950198))))) (node (node (node (node (node (lf 90117) (lf 927848737836482614) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 9372026969911710318676) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 7674674287159932289060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 958549)) (node (node (lf 1138699) (lf 7379454321087469649950) (lf 1138699) (lf 1138699)) (node (lf 16174817457) (lf 1062937482117349384) (lf 16174817457) (lf 16174817457)) (node (lf 729161) (lf 8781505959779352690736) (lf 729161) (lf 729161)) (lf 17249067249)) (node (node (lf 2080595979) (lf 8855256902879259574312) (lf 2080595979) (lf 2080595979)) (node (lf 11585104751532957909034) (lf 846777894545326094) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906676901) (lf 8781713142954398154832) (lf 15906676901) (lf 15906676901)) (lf 3227973)) (node (node (lf 12282306727) (lf 7600923349557583544374) (lf 12282306727) (lf 12282306727)) (node (lf 1663171) (lf 828755800662409258) (lf 1663171) (lf 1663171)) (lf 130307833233580) (lf 3408255))) (node (node (node (lf 1335443) (lf 1080971125435793466) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 950373881590972452) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434573) (lf 6567806593440074252326) (lf 62127843434573) (lf 62127843434573)) (lf 16577781943)) (node (node (lf 13892706443) (lf 7084369466302363254814) (lf 13892706443) (lf 13892706443)) (node (lf 3825623061) (lf 8781397851398063046664) (lf 3825623061) (lf 3825623061)) (node (lf 137453047988378) (lf 1062952878098710578) (lf 137453047988378) (lf 137453047988378)) (lf 3440913)) (node (node (lf 1548443) (lf 8855337967672552390696) (lf 1548443) (lf 1548443)) (node (lf 9224227824150619963546) (lf 103364831641620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9076870068535266164902) (lf 3440975)) (node (node (lf 57728185999399) (lf 7600923351756606799930) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512007) (lf 1098975076840013872) (lf 13490512007) (lf 13490512007)) (lf 16040911055) (lf 89620801486878))) (node (node (node (lf 1613957) (lf 927851479636181059) (lf 1613957) (lf 1613957)) (node (lf 16040468623) (lf 129756533588076) (lf 16040468623) (lf 16040468623)) (node (lf 1728707) (lf 8781695105466144456742) (lf 1728707) (lf 1728707)) (lf 1040507)) (node (node (lf 10134659219) (lf 7600923336363444011038) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 936852085713534984) (lf 105015777091763) (lf 105015777091763)) (node (lf 1925349) (lf 882809993186279486) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 855771900802187414) (lf 7084387488397454164012) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 69823216672799) (lf 936852086518841364) (lf 69823216672799) (lf 69823216672799)) (lf 15638241449) (lf 3162467)) (node (node (lf 101716705222823) (lf 900825483691229248) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035271) (lf 114361827065936) (lf 128107132035271) (lf 128107132035271)) (lf 13577312604388730732592) (lf 900827139132686376))) (node (node (node (lf 7305658333200028598407) (lf 139651063988300) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176328683662) (lf 140753327775852) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 974931) (lf 8707664940288851722288) (lf 974931) (lf 974931)) (lf 69826975227967)) (node (node (lf 3691241495) (lf 9371900839435329765406) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 1153051256106614792) (lf 4362543159) (lf 4362543159)) (node (lf 7315726437) (lf 140753059151976) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 1351717) (lf 1080958476085723180) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1044925284241702948) (lf 1581121) (lf 1581121)) (lf 16846250155) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 954873077803089992) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1053955576127045770) (lf 140753864228980) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8892402629997261095088) (lf 1080958476085649452)))) (node (node (node (node (lf 1106053) (lf 1144021519950659638) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 140746615939080) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967751) (lf 936852087592583204) (lf 131405666967751) (lf 131405666967751)) (lf 2023543)) (node (node (lf 1400971) (lf 8855193846986918133790) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 6789140484234552836104) (lf 3959873587) (lf 3959873587)) (node (lf 1007699) (lf 8781587024572645507120) (lf 1007699) (lf 1007699)) (lf 2105537)) (node (node (lf 1269899) (lf 7822257249148155150376) (lf 1269899) (lf 1269899)) (node (lf 105016045559979) (lf 140750105985038) (lf 105016045559979) (lf 105016045559979)) (node (lf 1892455) (lf 1153052362329145452) (lf 1892455) (lf 1892455)) (lf 3408201)) (node (node (lf 15503646887) (lf 900819986133090358) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 1044928582776586282) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 69826572574823) (lf 3539327))) (node (node (node (lf 1409359877) (lf 900827140743299136) (lf 1409359877) (lf 1409359877)) (node (lf 15906218149) (lf 116011094589482) (lf 15906218149) (lf 15906218149)) (node (lf 62127843418185) (lf 8560081975002093977638) (lf 62127843418185) (lf 62127843418185)) (lf 17249001657)) (node (node (lf 13892837519) (lf 7822239229252087496734) (lf 13892837519) (lf 13892837519)) (node (lf 7852154901) (lf 6789194527430081380360) (lf 7852154901) (lf 7852154901)) (node (lf 778319) (lf 855787295641944120) (lf 778319) (lf 778319)) (lf 3408153)) (node (node (lf 1548437) (lf 1144006672785178664) (lf 1548437) (lf 1548437)) (node (lf 12685107373) (lf 1098966279941685268) (lf 12685107373) (lf 12685107373)) (lf 13282160193960349040680) (lf 3391829)) (node (node (lf 57727649128485) (lf 900822185156345914) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 1044932980823097394) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129856946281) (lf 954870333990141982))) (node (node (node (lf 1006706695) (lf 1144024264971190307) (lf 1006706695) (lf 1006706695)) (node (lf 12819193999) (lf 17181409375) (lf 12819193999) (lf 12819193999)) (node (lf 64327135043605) (lf 1153018273038991402) (lf 64327135043605) (lf 64327135043605)) (lf 17114816755)) (node (node (lf 7748434236364146507923) (lf 900806791993557022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1098981672299167752) (lf 105015777091751) (lf 105015777091751)) (node (lf 1925351) (lf 140750240579646) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 12953329823) (lf 9371783753541599313964) (lf 12953329823) (lf 12953329823)) (node (lf 17114341567) (lf 140750106034196) (lf 17114341567) (lf 17114341567)) (lf 15638012073) (lf 3178857)) (node (node (lf 128104447402121) (lf 9371846814931498893376) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 134153036365940) (lf 114912455598217) (lf 114912455598217)) (lf 132507192074417) (lf 1144021519011135528))) (node (node (node (lf 335881) (lf 1144027565989544014) (lf 335881) (lf 335881)) (node (lf 62126769446957) (lf 846758102933078024) (lf 62126769446957) (lf 62126769446957)) (node (lf 581655) (lf 8707691961886615994416) (lf 581655) (lf 581655)) (lf 14093884494345342271550)) (node (node (lf 12282224791) (lf 7084324435803647606824) (lf 12282224791) (lf 12282224791)) (node (lf 4362543145) (lf 792721504877281294) (lf 4362543145) (lf 4362543145)) (node (lf 7852630117) (lf 140753461805166) (lf 7852630117) (lf 7852630117)) (lf 3391803)) (node (node (lf 125905424130181) (lf 9371873825534146887724) (lf 125905424130181) (lf 125905424130181)) (node (lf 175926223028280) (lf 140748495519780) (lf 175926223028280) (lf 175926223028280)) (lf 7584194637) (lf 3449251)) (node (node (lf 8560118009301034107016) (lf 9371873840927309676616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114947140) (lf 7674593222366639472676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1990771) (lf 837769597188259894)))) (node (node (node (node (lf 1597573) (lf 900822184887869498) (lf 1597573) (lf 1597573)) (node (lf 103915460059301) (lf 90170691674148) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 1098981674178215972) (lf 131405532684431) (lf 131405532684431)) (lf 2023667)) (node (node (lf 1417355) (lf 7084324430306089467934) (lf 1417355) (lf 1417355)) (node (lf 133603213631667) (lf 8560027915313891016712) (lf 133603213631667) (lf 133603213631667)) (node (lf 1007643) (lf 8781695110963702595632) (lf 1007643) (lf 1007643)) (lf 3227907)) (node (node (lf 12550660251) (lf 864783492532666408) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 1153049057485979662) (lf 105015911276715) (lf 105015911276715)) (lf 16040927463) (lf 3539273)) (node (node (lf 26940786663461) (lf 954863182198439990) (lf 26940786663461) (lf 26940786663461)) (node (lf 954873085387358340) (lf 801737501433020464) (lf 954873085387358340) (lf 954873085387358340)) (lf 140203907735787) (lf 819744752982736926))) (node (node (node (lf 4630683653) (lf 927848738507571264) (lf 4630683653) (lf 4630683653)) (node (lf 12819243179) (lf 1044951123838697520) (lf 12819243179) (lf 12819243179)) (node (lf 14027448521) (lf 7674674288259443916838) (lf 14027448521) (lf 14027448521)) (lf 16443580601)) (node (node (lf 5436219407) (lf 7379535385880762466334) (lf 5436219407) (lf 5436219407)) (node (lf 7852040213) (lf 8707655911099364409352) (lf 7852040213) (lf 7852040213)) (node (lf 2097360) (lf 1062952878501363768) (lf 2097360) (lf 2097360)) (lf 3522841)) (node (node (lf 10551960982613777399830) (lf 9372026945722454507560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 846770198366470164) (lf 35738356244511) (lf 35738356244511)) (lf 13282160193960214593576) (lf 3539285)) (node (node (lf 31339370061833) (lf 954865381221695546) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 855785095008075832) (lf 57729259970569) (lf 57729259970569)) (lf 62129856913457) (lf 1144021518340046878))) (node (node (node (lf 10134560903) (lf 113254932774947) (lf 10134560903) (lf 10134560903)) (node (lf 16040583335) (lf 950373883738456132) (lf 16040583335) (lf 16040583335)) (node (lf 134704470204565) (lf 936852087995236394) (lf 134704470204565) (lf 134704470204565)) (lf 16846250171)) (node (node (lf 5704425477) (lf 9371846796239801221150) (lf 5704425477) (lf 5704425477)) (node (lf 135802102669479) (lf 7674728314962298044424) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 140750643232836) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 303139) (lf 7822284272944942678060) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 765702107344224292) (lf 12819325087) (lf 12819325087)) (lf 7449960491) (lf 3342697)) (node (node (lf 101716168319113) (lf 1144019866924712000) (lf 101716168319113) (lf 101716168319113)) (node (lf 936859236700815496) (lf 140750240350270) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507057856689) (lf 878304193461829676))) (node (node (node (lf 110512261111943) (lf 1080980471888609364) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703081) (lf 765699906710355976) (lf 7583703081) (lf 7583703081)) (node (lf 2023635) (lf 936852088397889584) (lf 2023635) (lf 2023635)) (lf 140204578889967)) (node (node (lf 3825377289) (lf 7822194198753371848744) (lf 3825377289) (lf 3825377289)) (node (lf 106115288719529) (lf 1044923084010487822) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852564517) (lf 8781695118660283990078) (lf 7852564517) (lf 7852564517)) (lf 3408193)) (node (node (lf 1026913085091496068) (lf 7084387493895012302902) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115557171377) (lf 828753601639153702) (lf 106115557171377) (lf 106115557171377)) (lf 7315497005) (lf 3391869)) (node (node (lf 10994736873683535806474) (lf 1080977167783411788) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12249124504285601153092) (lf 846770199440212004) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16443662515) (lf 900819985864613942)))) (node (node (node (node (lf 1597575) (lf 927848738104918074) (lf 1597575) (lf 1597575)) (node (lf 103915728511141) (lf 116011631378500) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071971074416623758) (lf 8707800041680603316260) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114783987)) (node (node (lf 5301723147) (lf 7822194193255813709854) (lf 5301723147) (lf 5301723147)) (node (lf 1089971177395601554) (lf 846767998537875464) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728667) (lf 1153052358302613552) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 1319067) (lf 9371810772940340330536) (lf 1319067) (lf 1319067)) (node (lf 138001260109995) (lf 747685509006147604) (lf 138001260109995) (lf 138001260109995)) (lf 16040911047) (lf 3490125)) (node (node (lf 31339370061863) (lf 8855392018564662329398) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 882802294725836848) (lf 1630279) (lf 1630279)) (lf 17114734831) (lf 864780749256523806))) (node (node (node (lf 11074084997) (lf 1144019869408149568) (lf 11074084997) (lf 11074084997)) (node (lf 11879637135) (lf 116011094655026) (lf 11879637135) (lf 11879637135)) (node (lf 131955422773448) (lf 1062952877293404198) (lf 131955422773448) (lf 131955422773448)) (lf 135256306679992)) (node (node (lf 1225023082331226120) (lf 8855274911780210950174) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 34638307680295) (lf 7674674271766769500168) (lf 34638307680295) (lf 34638307680295)) (node (lf 876647) (lf 8560226100085774745656) (lf 876647) (lf 876647)) (lf 3473695)) (node (node (lf 88521357582479) (lf 7600878308063751618604) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956063) (lf 846774596413046804) (lf 69823350956063) (lf 69823350956063)) (lf 15638257833) (lf 3440987)) (node (node (lf 97318121824421) (lf 9371873833230728282170) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 1071957877122252856) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129722499121) (lf 837761893560287267))) (node (node (node (lf 11208351879) (lf 116561319460940) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731369638) (lf 1098994321514725456) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 729159) (lf 1098981674580869162) (lf 729159) (lf 729159)) (lf 208915397509212)) (node (node (lf 116558232961156) (lf 1144001175227039774) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 8781587002582412951560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990819) (lf 1098992670905106512) (lf 1990819) (lf 1990819)) (lf 3326251)) (node (node (lf 1351843) (lf 7822320301741961707564) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 103365100175396) (lf 17114325175) (lf 17114325175)) (lf 15906726059) (lf 3244399)) (node (node (lf 128105521225897) (lf 8855392024062220468288) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663051) (lf 1099005863165591656) (lf 1663051) (lf 1663051)) (lf 141303419314353) (lf 927836086473162787))) (node (node (node (lf 900812293645844612) (lf 6346436652957855711262) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953460909) (lf 855771899257929736) (lf 12953460909) (lf 12953460909)) (node (lf 2023575) (lf 1098981674983522352) (lf 2023575) (lf 2023575)) (lf 1153061709118619838)) (node (node (lf 1261056277933637640) (lf 7084369471799921393704) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1531963) (lf 846770197963816974) (lf 1531963) (lf 1531963)) (node (lf 15638241477) (lf 1153051260133146692) (lf 15638241477) (lf 15638241477)) (lf 3522881)) (node (node (lf 10847144912192706764834) (lf 8855274924974350483510) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 9445602263833815416992) (lf 1062940782262845478) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 131957302051044) (lf 3506557)) (node (node (lf 15772000427) (lf 1144046255204073548) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 8560081973902582349860) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2007157) (lf 107214598144054))))) (node (node (node (node (node (lf 90119) (lf 1080963977066709046) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 950356287525617672) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858300615) (lf 8560118002699601379364) (lf 114912858300615) (lf 114912858300615)) (lf 16443662549)) (node (node (lf 2885804043) (lf 756691603917439006) (lf 2885804043) (lf 2885804043)) (node (lf 132503030833321) (lf 1098966279136378888) (lf 132503030833321) (lf 132503030833321)) (node (lf 761931) (lf 1153025970023153712) (lf 761931) (lf 761931)) (lf 2105599)) (node (node (lf 3959676955) (lf 9371765736944066543656) (lf 3959676955) (lf 3959676955)) (node (lf 11585104751532957909018) (lf 936852086116188174) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547845) (lf 8781713156148537688168) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 11342766215) (lf 7822284278442500816950) (lf 11342766215) (lf 11342766215)) (node (lf 1613893) (lf 103365502828586) (lf 1613893) (lf 1613893)) (lf 131957302001836) (lf 3441023))) (node (node (node (lf 1597587) (lf 1144016570873266234) (lf 1597587) (lf 1597587)) (node (lf 15906250925) (lf 950356289538883622) (lf 15906250925) (lf 15906250925)) (node (lf 5436465229) (lf 846770199574429734) (lf 5436465229) (lf 5436465229)) (lf 17249001717)) (node (node (lf 10671480967) (lf 7379517371482252951582) (lf 10671480967) (lf 10671480967)) (node (lf 7852204083) (lf 1153012773199069192) (lf 7852204083) (lf 7852204083)) (node (lf 6241820749) (lf 1098981675117740082) (lf 6241820749) (lf 6241820749)) (lf 3457297)) (node (node (lf 1319061) (lf 9371846801737359360040) (lf 1319061) (lf 1319061)) (node (lf 9224218816401005428890) (lf 882793497827508244) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1908841) (lf 3457359)) (node (node (lf 57727112241161) (lf 7822284280641524072506) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503843527) (lf 140749300826160) (lf 15503843527) (lf 15503843527)) (lf 17114718415) (lf 107212987531294))) (node (node (node (lf 11074183301) (lf 1080973869248479267) (lf 11074183301) (lf 11074183301)) (node (lf 12819194023) (lf 134154580099188) (lf 12819194023) (lf 12819194023)) (node (lf 1990867) (lf 1153049059096592422) (lf 1990867) (lf 1990867)) (lf 1007675)) (node (node (lf 12013707411) (lf 7822284265248361283614) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1044938476770623496) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 936853188714823742) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 855771900802187406) (lf 7379535393577343860780) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953575611) (lf 1044938477575929876) (lf 12953575611) (lf 12953575611)) (lf 16175145161) (lf 3195235)) (node (node (lf 97318121824393) (lf 7600959383852160712768) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 127555966599272) (lf 114912455614601) (lf 114912455614601)) (lf 141303419363565) (lf 92364077334563))) (node (node (node (lf 1122313) (lf 954876383787122766) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 846754804398145544) (lf 1450033) (lf 1450033)) (node (lf 679959) (lf 846777896827027504) (lf 679959) (lf 679959)) (lf 14093884496544902529118)) (node (node (lf 10671546515) (lf 9372026940224896368670) (lf 10671546515) (lf 10671546515)) (node (lf 466999) (lf 738678309348737038) (lf 466999) (lf 466999)) (node (lf 7852597349) (lf 1071986466303623276) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 3020234789) (lf 1144008871808434220) (lf 3020234789) (lf 3020234789)) (node (lf 35738356228145) (lf 1062939682751217700) (lf 35738356228145) (lf 35738356228145)) (lf 15772246187) (lf 3482023)) (node (node (lf 8560081976655523119240) (lf 1080973869248512072) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710789) (lf 6494001601647080685604) (lf 59928551710789) (lf 59928551710789)) (lf 9445818464107209818288) (lf 1080971124496269356)))) (node (node (node (node (lf 1138821) (lf 864793393975787578) (lf 1138821) (lf 1138821)) (node (lf 1351139265060642858) (lf 116011094409236) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 114912858267791) (lf 1044938478649671716) (lf 114912858267791) (lf 114912858267791)) (lf 8523800691)) (node (node (lf 1663115) (lf 9371702681051725103134) (lf 1663115) (lf 1663115)) (node (lf 7717969971) (lf 846766899026231304) (lf 7717969971) (lf 7717969971)) (node (lf 679963) (lf 9002947953457562779696) (lf 679963) (lf 679963)) (lf 3162371)) (node (node (lf 1532059) (lf 8855274917277769089064) (lf 1532059) (lf 1532059)) (node (lf 138001528627387) (lf 1153029266276384782) (lf 138001528627387) (lf 138001528627387)) (lf 7449944167) (lf 3424585)) (node (node (lf 15503515783) (lf 7822320307239519846454) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 1062942981286101034) (lf 125908377215173) (lf 125908377215173)) (lf 69826572574799) (lf 756694358199435294))) (node (node (node (lf 2483101701) (lf 105564055633984) (lf 2483101701) (lf 2483101701)) (node (lf 15906349229) (lf 950360688256548912) (lf 15906349229) (lf 15906349229)) (node (lf 5436448841) (lf 8707655927592038826022) (lf 5436448841) (lf 5436448841)) (lf 16577798329)) (node (node (lf 927828394254614662) (lf 8855256897381701435422) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825508373) (lf 846773496096096264) (lf 3825508373) (lf 3825508373)) (node (lf 1040479) (lf 882808893406216248) (lf 1040479) (lf 1040479)) (lf 3424537)) (node (node (lf 103364831690900) (lf 8855364989270316662824) (lf 103364831690900) (lf 103364831690900)) (node (lf 105565801365676) (lf 140748226986004) (lf 105565801365676) (lf 105565801365676)) (lf 108807456308923179341512744) (lf 3424597)) (node (node (lf 31338833158153) (lf 8855337977568157040698) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 1062947379332612146) (lf 1646665) (lf 1646665)) (lf 62129856946257) (lf 1080953531370700830))) (node (node (node (lf 2617319431) (lf 1144024267454660680) (lf 2617319431) (lf 2617319431)) (node (lf 16040583339) (lf 1044951124778221630) (lf 16040583339) (lf 16040583339)) (node (lf 102762974726248130400632900) (lf 846777896424374314) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114816747)) (node (node (lf 1220629) (lf 7600959365160463040542) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 140750105935880) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990887) (lf 936856487249707076) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 1319071) (lf 7379562415175108132908) (lf 1319071) (lf 1319071)) (node (lf 12819325111) (lf 8707800032884510294036) (lf 12819325111) (lf 12819325111)) (lf 8855486620552901755048) (lf 3211625)) (node (node (lf 101716705222821) (lf 927847081589702720) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595131529) (lf 17181409440) (lf 128106595131529) (lf 128106595131529)) (lf 132507191877809) (lf 819749701120606252))) (node (node (node (lf 598025) (lf 1144027568137027662) (lf 598025) (lf 598025)) (node (lf 7583703085) (lf 7674512142180183867400) (lf 7583703085) (lf 7583703085)) (node (lf 974871) (lf 1153022671488221232) (lf 974871) (lf 974871)) (lf 115457101795695841518534718)) (node (node (lf 12282159239) (lf 7379472340983537303592) (lf 12282159239) (lf 12282159239)) (node (lf 532537) (lf 828750301896310798) (lf 532537) (lf 532537)) (node (lf 7315693637) (lf 140753864458356) (lf 7315693637) (lf 7315693637)) (lf 3506491)) (node (node (lf 774711505958748292) (lf 8855392013067104190508) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 175926223028272) (lf 765703206855852070) (lf 175926223028272) (lf 175926223028272)) (lf 7584194605) (lf 3187075)) (node (node (lf 1400875) (lf 9371900862525073948744) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458500) (lf 8560036937906308562980) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 7852679219) (lf 878304194132918326)))) (node (node (node (node (lf 1138823) (lf 900827140340645946) (lf 1138823) (lf 1138823)) (node (lf 11611234469) (lf 116009886548010) (lf 11611234469) (lf 11611234469)) (node (lf 1071971074416656582) (lf 140750106165284) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2089207)) (node (node (lf 1417349) (lf 7379472335485979164702) (lf 1417349) (lf 1417349)) (node (lf 133603213598867) (lf 8781388844198808289288) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608356753915930) (lf 1153049059767681072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3252619)) (node (node (lf 12550627475) (lf 7600923341861002149928) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610995) (lf 1153051256509267982) (lf 138001528610995) (lf 138001528610995)) (lf 15638257863) (lf 3375437)) (node (node (lf 31338833174565) (lf 1080963973643862070) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 828759099197292592) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175194347) (lf 878301993499017246))) (node (node (node (lf 4630814725) (lf 954870336271843392) (lf 4630814725) (lf 4630814725)) (node (lf 11879669903) (lf 1062965522348212272) (lf 11879669903) (lf 11879669903)) (node (lf 132505178595529) (lf 8560118003799113007142) (lf 132505178595529) (lf 132505178595529)) (lf 17248886969)) (node (node (lf 5436219401) (lf 837756397210255390) (lf 5436219401) (lf 5436219401)) (node (lf 1387172460663029780) (lf 1153018270757289992) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1704096) (lf 1098981675520393272) (lf 1704096) (lf 1704096)) (lf 3359007)) (node (node (lf 10551960982613777399822) (lf 7084369473998944649260) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956091) (lf 846773496901402644) (lf 69823350956091) (lf 69823350956091)) (lf 16175145191) (lf 3424599)) (node (node (lf 57728186064937) (lf 1080966172667117626) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 882806692772347960) (lf 57729796874249) (lf 57729796874249)) (lf 62129856716849) (lf 774711505823563816))) (node (node (node (lf 11208302727) (lf 113254932774979) (lf 11208302727) (lf 11208302727)) (node (lf 16040386703) (lf 1044951125986181200) (lf 16040386703) (lf 16040386703)) (node (lf 134154714497220) (lf 1044938479052324906) (lf 134154714497220) (lf 134154714497220)) (lf 1144052310303654074)) (node (node (lf 696341) (lf 927828389892030494) (lf 696341) (lf 696341)) (node (lf 105015642841255) (lf 1153029265873731592) (lf 105015642841255) (lf 105015642841255)) (node (lf 1925315) (lf 1044949475376562256) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 319523) (lf 8855301941074556616748) (lf 319523) (lf 319523)) (node (lf 17114325179) (lf 792723705108496420) (lf 17114325179) (lf 17114325179)) (lf 16040960235) (lf 3342701)) (node (node (lf 128105521160357) (lf 7822347334334842257472) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044945627757707400) (lf 1098986071956291652) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 141303419347153) (lf 864785697394393132))) (node (node (node (lf 110512261111941) (lf 1144030866671910996) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583834161) (lf 792721504474628104) (lf 7583834161) (lf 7583834161)) (node (lf 1728663) (lf 1044938479454978096) (lf 1728663) (lf 1728663)) (lf 140204578889919)) (node (node (lf 1261038683465875464) (lf 8855211866882985787432) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12416639145) (lf 1062937482520002574) (lf 12416639145) (lf 12416639145)) (node (lf 6778560549) (lf 1153049060707205182) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 1026915284114751620) (lf 7379535399074901999670) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197728433) (lf 103365234393126) (lf 141300197728433) (lf 141300197728433)) (lf 110016382146554406048989228) (lf 3416479)) (node (node (lf 10994736881380117200906) (lf 1144027563506122828) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12249124504285802504260) (lf 6789194542823244169252) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 16577880243) (lf 900827140072210486)))) (node (node (node (node (lf 1204363) (lf 1080966172666970147) (lf 1204363) (lf 1204363)) (node (lf 11879686309) (lf 129756533358700) (lf 11879686309) (lf 11879686309)) (node (lf 1071970524325265550) (lf 1153035864822644772) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16577880247)) (node (node (lf 2080497671) (lf 8855211861385427648542) (lf 2080497671) (lf 2080497671)) (node (lf 1089973376418857106) (lf 7674593206973476683784) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2056395) (lf 846777896961245234) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 12684894363) (lf 900812289551695912) (lf 12684894363) (lf 12684894363)) (node (lf 7010609527555859234970) (lf 765699907515662356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040911015) (lf 3539277)) (node (node (lf 26940786663433) (lf 9372026953419035902006) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 1044931881311469616) (lf 5302198343) (lf 5302198343)) (lf 16175194319) (lf 878307491057238046))) (node (node (node (lf 13221568645) (lf 1144021520621748288) (lf 13221568645) (lf 13221568645)) (node (lf 16040468647) (lf 116011631607876) (lf 16040468647) (lf 16040468647)) (node (lf 1728595) (lf 140750106181670) (lf 1728595) (lf 1728595)) (lf 140753999036600)) (node (node (lf 149538950479880) (lf 9371783745845017919518) (lf 149538950479880) (lf 149538950479880)) (node (lf 93694038668630720082395158) (lf 8560117987306438590472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876611) (lf 8707800052675719594040) (lf 876611) (lf 876611)) (lf 3490079)) (node (node (lf 105014166282391) (lf 7822239236948668891180) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638576148511) (lf 846777894947979284) (lf 34638576148511) (lf 34638576148511)) (lf 16175145189) (lf 3490139)) (node (node (lf 101716168335525) (lf 8855392020763685584954) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 1098979474886524984) (lf 114912455614661) (lf 114912455614661)) (lf 62129454063665) (lf 837761894164414504))) (node (node (node (lf 13355835527) (lf 131948912148515) (lf 13355835527) (lf 13355835527)) (node (lf 1071953479747289230) (lf 1062977069569114216) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 974937) (lf 140750106214442) (lf 974937) (lf 974937)) (lf 208915397443676)) (node (node (lf 1237015) (lf 8855364983772758523934) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9002947931467330224136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1597603) (lf 140751448539216) (lf 1597603) (lf 1597603)) (lf 3506477)) (node (node (lf 1368227) (lf 8855337969871575646252) (lf 1368227) (lf 1368227)) (node (lf 140200551833759) (lf 855774099891798052) (lf 140200551833759) (lf 140200551833759)) (lf 16846282987) (lf 3342703)) (node (node (lf 128104984289417) (lf 9371900858127027437632) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302231115) (lf 1071986464424575084) (lf 5302231115) (lf 5302231115)) (lf 132506789224625) (lf 927836086473351212))) (node (node (node (lf 900812293645844612) (lf 6715371534432717832222) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16174686381) (lf 882793497022201864) (lf 16174686381) (lf 16174686381)) (node (lf 135254024700054) (lf 140750106263600) (lf 135254024700054) (lf 135254024700054)) (lf 1153061709118554302)) (node (node (lf 1261056277933621256) (lf 7379517376979811090472) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 34638576115755) (lf 846773496498749454) (lf 34638576115755) (lf 34638576115755)) (node (lf 15638241445) (lf 1153052359644790852) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 10847144904496058220550) (lf 9371783759039157452854) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 565315) (lf 1098969579281874982) (lf 565315) (lf 565315)) (lf 1080994218402152620) (lf 3539325)) (node (node (lf 12550758539) (lf 8855392031758801862734) (lf 12550758539) (lf 12550758539)) (node (lf 100948774286038799349235726) (lf 1153018272636338212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 958579) (lf 927841584031383587))))) (node (node (node (node (node (lf 548871) (lf 1080971125167358006) (lf 548871) (lf 548871)) (node (lf 59926672416811) (lf 140746615840776) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405666967755) (lf 855787294299766820) (lf 131405666967755) (lf 131405666967755)) (lf 16443547861)) (node (node (lf 1171595) (lf 7600815249972386922526) (lf 1171595) (lf 1171595)) (node (lf 1080969475564863656) (lf 6125057697579801018376) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1007709) (lf 8560226095687728234544) (lf 1007709) (lf 1007709)) (lf 17249067249)) (node (node (lf 1302683) (lf 7084387486198430908456) (lf 1302683) (lf 1302683)) (node (lf 11585104751532957843482) (lf 1044938477173276686) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547813) (lf 1153051262549065832) (lf 16443547813) (lf 16443547813)) (lf 3342661)) (node (node (lf 15503532199) (lf 8855301946572114755638) (lf 15503532199) (lf 15503532199)) (node (lf 46734412161093) (lf 855777398426681386) (lf 46734412161093) (lf 46734412161093)) (lf 1957999) (lf 3473791))) (node (node (node (lf 7158066364012550996100) (lf 1144021520219095098) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684992677) (lf 116011094556710) (lf 12684992677) (lf 12684992677)) (node (lf 5436465225) (lf 6789194543922755797030) (lf 5436465225) (lf 5436465225)) (lf 16577896633)) (node (node (lf 113810124955783) (lf 819741998700740638) (lf 113810124955783) (lf 113810124955783)) (node (lf 3422855189) (lf 846770197561163784) (lf 3422855189) (lf 3422855189)) (node (lf 761941) (lf 140750106279986) (lf 761941) (lf 761941)) (lf 3490065)) (node (node (lf 12684894357) (lf 954855485617045544) (lf 12684894357) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 1044923084413141012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 62129453998121) (lf 3490127)) (node (node (lf 31339370061861) (lf 8855301948771138011194) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893165191) (lf 828760198708920370) (lf 13893165191) (lf 13893165191)) (lf 9372026984762366017742) (lf 927848736225869854))) (node (node (node (lf 13221666949) (lf 1080973869248479299) (lf 13221666949) (lf 13221666949)) (node (lf 11476983951) (lf 17181409363) (lf 11476983951) (lf 11476983951)) (node (lf 1728659) (lf 846773498377797674) (lf 1728659) (lf 1728659)) (lf 8523833459)) (node (node (lf 12013723795) (lf 8855301933377975222302) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 1062952875280138248) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876163) (lf 1044939579771912254) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 855771900802154638) (lf 7600896322462261133356) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115691405471) (lf 1062952876085444628) (lf 106115691405471) (lf 106115691405471)) (lf 16175145129) (lf 3309923)) (node (node (lf 101716168335497) (lf 7822320312737077985344) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 129754989854828) (lf 128106595147913) (lf 128106595147913)) (lf 132507192107217) (lf 92364077555752))) (node (node (node (lf 73735) (lf 1080977167783411747) (lf 73735) (lf 73735)) (node (lf 3288703017) (lf 7674485120582419595272) (lf 3288703017) (lf 3288703017)) (node (lf 778263) (lf 7674674293757002055728) (lf 778263) (lf 778263)) (lf 14093884496544902398014)) (node (node (lf 12282159251) (lf 6715389554328785485864) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 747685508603494414) (lf 4362543159) (lf 4362543159)) (node (lf 7047258181) (lf 1099008064067895404) (lf 7047258181) (lf 7047258181)) (lf 3506487)) (node (node (lf 88255274378863047984037892) (lf 7822347323339725979692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047669808) (lf 1071946882005975076) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1941613) (lf 3424627)) (node (node (lf 8560118005452542083208) (lf 1144024264971223112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 6789149506826970382372) (lf 59928820162629) (lf 59928820162629)) (lf 9445818464106941382832) (lf 1144008874291871788)))) (node (node (node (node (lf 1204357) (lf 878307492936286266) (lf 1204357) (lf 1204357)) (node (lf 11879686315) (lf 90170691575844) (lf 11879686315) (lf 11879686315)) (node (lf 131405666967695) (lf 1062952877159186468) (lf 131405666967695) (lf 131405666967695)) (lf 8523800679)) (node (node (lf 13624270987) (lf 6715389548831227346974) (lf 13624270987) (lf 13624270987)) (node (lf 7718002739) (lf 7010501413119470108680) (lf 7718002739) (lf 7718002739)) (node (lf 1007691) (lf 1153035865627951152) (lf 1007691) (lf 1007691)) (lf 3187075)) (node (node (lf 10671579283) (lf 9371783751342576058408) (lf 10671579283) (lf 10671579283)) (node (lf 103916399648939) (lf 8707800029585975410702) (lf 103916399648939) (lf 103916399648939)) (lf 7047274535) (lf 3457353)) (node (node (lf 8486322021408760414342) (lf 9371846809433940754486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 1098971778305130538) (lf 117111478853765) (lf 117111478853765)) (lf 13503584177088541573222) (lf 878294296917508126))) (node (node (node (lf 4630585349) (lf 107215269232704) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 116011094638640) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7583965261) (lf 1153018272770555942) (lf 7583965261) (lf 7583965261)) (lf 17248985321)) (node (node (lf 3288457225) (lf 9371765731446508404766) (lf 3288457225) (lf 3288457225)) (node (lf 7852204069) (lf 7674638242969750470664) (lf 7852204069) (lf 7852204069)) (node (lf 778271) (lf 936852088934760504) (lf 778271) (lf 778271)) (lf 3473689)) (node (node (lf 1302559) (lf 9371873823335123632168) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 846766899831537684) (lf 1564735) (lf 1564735)) (lf 13282128667113555558440) (lf 3473749)) (node (node (lf 57728185999397) (lf 9371846811632964010042) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 140749435043890) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946225) (lf 1080971123556745246))) (node (node (node (lf 2617368583) (lf 1144024264971190339) (lf 2617368583) (lf 2617368583)) (node (lf 16040419471) (lf 1062965523287736382) (lf 16040419471) (lf 16040419471)) (node (lf 102762089264516544363790356) (lf 855787294702420010) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816699)) (node (node (lf 5704425491) (lf 7822320294045380313118) (lf 5704425491) (lf 5704425491)) (node (lf 135802505339063) (lf 7674701293364533772296) (lf 135802505339063) (lf 135802505339063)) (node (lf 1892547) (lf 1044942878306795588) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 12953329823) (lf 864785691555921964) (lf 12953329823) (lf 12953329823)) (node (lf 105015911309471) (lf 9003074038853966594068) (lf 105015911309471) (lf 105015911309471)) (lf 7449976939) (lf 3228009)) (node (node (lf 97318121808009) (lf 954868679756578880) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 1044939577892864062) (lf 128107132035209) (lf 128107132035209)) (lf 141303419347177) (lf 878301994438541356))) (node (node (node (lf 4899282953) (lf 1080980466318344227) (lf 4899282953) (lf 4899282953)) (node (lf 4362477609) (lf 738678308946083848) (lf 4362477609) (lf 4362477609)) (node (lf 103367511432038938879508502) (lf 855787295105073200) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304358985967)) (node (node (lf 819742003734659206) (lf 774711499985092648) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 466985) (lf 103364831592462) (lf 466985) (lf 466985)) (node (lf 7315693605) (lf 8560226103384309628990) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 1026915284316102818) (lf 9371900847131911159852) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1441187619047669808) (lf 792724804620124198) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 62129722466349) (lf 3219847)) (node (node (lf 10994520700901422022666) (lf 9372026963314640552008) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12249124497688531386436) (lf 8781397866791225835556) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 111830139851395719213236274) (lf 864791194952532022)))) (node (node (node (node (lf 1204359) (lf 927843783054671907) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 116010289201200) (lf 130303739125925) (lf 130303739125925)) (node (lf 936862535504150670) (lf 8560145024297365651492) (lf 936862535504150670) (lf 936862535504150670)) (lf 2023655)) (node (node (lf 11543855236) (lf 774706002426953758) (lf 11543855236) (lf 11543855236)) (node (lf 837769598262853778) (lf 1153011673687425032) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728715) (lf 8781713125362212110384) (lf 1728715) (lf 1728715)) (lf 3293443)) (node (node (lf 12550627467) (lf 7822284270745919422504) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 1153052356020912142) (lf 105015911211163) (lf 105015911211163)) (lf 15638257831) (lf 3391821)) (node (node (lf 22542605918217) (lf 1144014369366573110) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 103365905481776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203907735783) (lf 837759151492251678))) (node (node (node (lf 1122437) (lf 1080969474624847936) (lf 1122437) (lf 1122437)) (node (lf 16040468651) (lf 1071972721602969648) (lf 16040468651) (lf 16040468651)) (node (lf 16174948559) (lf 855787294433984550) (lf 16174948559) (lf 16174948559)) (lf 140753999134952)) (node (node (lf 149538950201352) (lf 7600896314765679738910) (lf 149538950201352) (lf 149538950201352)) (node (lf 1499191) (lf 7674647250169005228040) (lf 1499191) (lf 1499191)) (node (lf 2097312) (lf 140750106329144) (lf 2097312) (lf 2097312)) (lf 3408159)) (node (node (lf 10551960982613777367054) (lf 7379517379178834346028) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 7674638249566820237332) (lf 35738356211743) (lf 35738356211743)) (lf 132506789404841) (lf 3359067)) (node (node (lf 57727649128457) (lf 1144016568389828666) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 1044936279357980728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129722695761) (lf 878296496611885096))) (node (node (node (lf 13355786375) (lf 113262784528460) (lf 13355786375) (lf 13355786375)) (node (lf 16040583311) (lf 1062965524495695952) (lf 16040583311) (lf 16040583311)) (node (lf 117112082825364) (lf 1062952877561839658) (lf 117112082825364) (lf 117112082825364)) (lf 1711434936395595868)) (node (node (lf 14295408787) (lf 954849988058906654) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 8560226073697495678984) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925283) (lf 1062963873886077008) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 352291) (lf 9371810775139363586092) (lf 352291) (lf 352291)) (node (lf 140200551866527) (lf 801730904363253796) (lf 140200551866527) (lf 140200551866527)) (lf 16846266603) (lf 3162479)) (node (node (lf 128104447385737) (lf 8855365002464456196160) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747592) (lf 1062977066146562152) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 141303419347121) (lf 878307491996762156))) (node (node (node (lf 92368171745412) (lf 1144046257687216240) (lf 92368171745412) (lf 92368171745412)) (node (lf 11216124835161333661736) (lf 828750301493657608) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 2023623) (lf 1062952877964492848) (lf 2023623) (lf 2023623)) (lf 140204578824383)) (node (node (lf 1261056275651919880) (lf 9371720700947792756776) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953526441) (lf 1071944681774759950) (lf 12953526441) (lf 12953526441)) (node (lf 15906709733) (lf 8781713133058793504830) (lf 15906709733) (lf 15906709733)) (lf 3473729)) (node (node (lf 1368103) (lf 837769591349788726) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 855775199403425830) (lf 106115288670369) (lf 106115288670369)) (lf 132507057873069) (lf 3441021)) (node (node (lf 12550774955) (lf 1080980466318344268) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 846773497975144484) (lf 1695823) (lf 1695823)) (lf 16846315699) (lf 100060658843683)))) (node (node (node (node (lf 1335435) (lf 1080966176089964602) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 950356289404665892) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 8781695104366632828964) (lf 1712209) (lf 1712209)) (lf 17114783975)) (node (node (lf 5301854223) (lf 9371720695450234617886) (lf 5301854223) (lf 5301854223)) (node (lf 8929061901273685835922) (lf 8560036922513145774088) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1663131) (lf 855787295239290930) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 1269909) (lf 7600959370658021179432) (lf 1269909) (lf 1269909)) (node (lf 9224227824150620029098) (lf 792721505279934484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16577781927) (lf 3359055)) (node (node (lf 57727649128487) (lf 7379562422871689527354) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 1062946279820984368) (lf 13893181639) (lf 13893181639)) (lf 17114718443) (lf 900809546275553310))) (node (node (node (lf 1220741) (lf 109964249628744) (lf 1220741) (lf 1220741)) (node (lf 12819243151) (lf 116012436914256) (lf 12819243151) (lf 12819243151)) (node (lf 696403) (lf 8560226090190170095654) (lf 696403) (lf 696403)) (lf 140753864818872)) (node (node (lf 1204243) (lf 7379562407478526738462) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 855787292420718600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106994141370981130044981282) (lf 8707908139066776682552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 105014166282383) (lf 8855256905078282829868) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216705591) (lf 855787293226024980) (lf 69823216705591) (lf 69823216705591)) (lf 132506789388457) (lf 3318163)) (node (node (lf 92919941079177) (lf 9371900854828492554298) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 104466222415934) (lf 128106595147973) (lf 128106595147973)) (lf 13577312605488510992464) (lf 878304193193394216))) (node (node (node (lf 11208417415) (lf 131948912148547) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176731369614) (lf 1071984268823871592) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 729111) (lf 1153049059365027882) (lf 729111) (lf 729111)) (lf 208914994790492)) (node (node (lf 253975) (lf 9371873817837565493278) (lf 253975) (lf 253975)) (node (lf 9076653869361651826838) (lf 8781695088973470040072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 1062977068025610344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178801)) (node (node (lf 1400995) (lf 9371846803936382615596) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 882795697656070180) (lf 17114325151) (lf 17114325151)) (lf 16040943819) (lf 3375473)) (node (node (lf 128105521160329) (lf 9372026958916594040896) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772278987) (lf 1099008062188847212) (lf 15772278987) (lf 15772278987)) (lf 141303419117745) (lf 954857689941966892))) (node (node (node (lf 109962438189190) (lf 6862945487022662680606) (lf 109962438189190) (lf 109962438189190)) (node (lf 12953460905) (lf 936836692550746120) (lf 12953460905) (lf 12953460905)) (node (lf 5973385289) (lf 8560145030894435418160) (lf 5973385289) (lf 5973385289)) (lf 1153061708850118846)) (node (node (lf 1269787) (lf 819747496258879528) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 8707655914397899292686) (lf 34638576050203) (lf 34638576050203)) (node (lf 16443613413) (lf 8707908152260916215888) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 88859811120682653817520134) (lf 7379562420672666271798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 792727003643379754) (lf 1614019) (lf 1614019)) (lf 1080994218402152620) (lf 3359103)) (node (node (lf 15772115115) (lf 9371900865823608832078) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465358) (lf 846774597486788644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852679253) (lf 927841589735833654))))))
set_option maxRecDepth 524288 in
private def p26343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb406a8d829b2312bc19981050265362e0a88d88856b0a2c15a4d898d1612da6c3c7310e821dec32d472d8ed61cb26c2c4ad0c86353c33387730eea1e0a6c1c45101f21cae39587750d553606099846d0ccd35fe1aa867a9aef185429a84df0c9a164c33c4d758882181c2ae84de9adb0b8c1b54d6b8bf6196a6b1c7410d7935861458ba69ab70dac6a9c6b51aa31e043784d4f8c86196a0b3c03502cd34d61f08d2c9a23148428f847c95a7193c310867a80c3057429080608193134c26b80c905391ac63a086b0959f156c045821904012aee27f8582956f134c2be468f82c21a3a557c55315392aa602c847c953b02140f94a7f8c32152c31d46918d222b0a536c1610be60a6a533c1610bee0a6a382c73f0e091d5618586c08e9f0584262829a8e930e8c01346d586fa112c1c546cf95860acc367406180c2063a369c0471a691b2e3b4874e822f15542be4115822e045401346b389fa35ba34fc6d70d2a3532346c68d00111a6e2d9852a8d2304a453f43998d3e1aca0b9c15b09fa05ca179c15b02e50a3e02e847c84270dfc1cc417b82b60104113816c82eb141c0b7c15b02dd001e6c08d770426001c17d815b1b0205d455d86d3156e05ec56e82b10d3505ee0ad8d5082eb36046b98add02ea2adc1798ac282eb075456b84e5037a2a742878d810322084c003815b051e0a2c1558a6d008a05d4281850915b22b4c1be8691155215440bd84bf0d9a1dbc3a246919a22084c00382fb02b6022c10042f39b02084c00382fb05e61a4234dca6d008a03140ba84c505390bce6c08213000e0bec179832c8d23056c6a7468f818a35722f6c69b0ea90c2e3b686ca8427055c554821302b22adc0ab8d8b15510c260ad82031ae9001e0038d811aed0aee0ad80490a1205ca146c15b0a0e01040b9400786122adc0038abb1b021b4a003c309156e1d2400382171ab62abc0ea8ad715b216e427181bd153a143c0c88d531ab62abc0ea8ad715b216e427181bd153a143c0c882bb159e361c34786cb049605f40278a66800f1d2418581d515ae06f454e850f06122adc0c88aa91b0a360c14686d50d221b340be80071ac22b6427185ec9ac308ac3a4c0410e91354e0bd8adb9b121b2a3a4c309156e056c0ba850715ba0aac56186cf825629b234ac6950d9d17b618785510db612fc34d87488617356c557815b04060c2c6b18aa88617080c0ea8ad7037a2a742878309156e06440ad808b1aa62b6c02081750986138428185090a0e080456c8ad315ba153c1be85ed158612fc1858745159e1a4415d8d6c9aa7080c0de8a9d06122adc0c8815b049e09345338acf009e0aec0bc86cb0d1e1d2c6b581d515ae06f454e850f0322356c55784e10a062b642dc852a8da7056c15182a514da2b74022850702e90c266ad8aaf02b635fc5368045018a36040ba84c509fa140c14e8ad715b216e418486d3040e354a369c19104ee1b7c34786d3061e354e6a98aa8861f15440f843099afe29b40ad80451b0205d42628d0f056e031414e8d5b155e2b0c187830915522b3c6b083651575363e2bd8d8d8aae15642514d838406360a6c2caa9040606446c24d7f9afe2aa46c5821384262b0a6c5c15b1b16130c2628ac3061e0a7400e82009b17056c0ba800d001e354c14e84d30401358e1038ad90082358a6bfcd7f056e36040ad8d71098a05ac14d801d012d36263478d878e9614aa6bfcd811afd36160de81d5153a2b5c287817b0d9a1a4436a8d8383e215441158ad89b03089c5614d7f9ac22aec1588d7315b935860c88d5b155e056c0de81d5153a2b5c287817b0d9a1a4436a804102ea140c56c8551040e07c26adc15b043a356c55d8d6114da0ac456e85071ad535f63668d7b8ede1b526bcc21d1aef056c6bac04102d935ce2838d7182b635aa6b7c15b02e935b6366817a9ad701040ba4d6986fe012428483949acf056c27e816e9acb1db43694d638a0605d26b0c045043a356c55d815b02ea131427e850715ba0a9455b8d0f1abf186431d47038ed21c0a6aec5f30539356e02081cd1ab3056c0b64d5782b6012428481708d8b1da43624d558aca02441004d53861e2b0a6a8c5070be60a7400781749a9f0a5c14c800f098a05d22c2c22d0b03160426185849a9b055c027817c9a971a846a4c7810d6927ce23786b90ed61cd24f4c9f31a92279421289e89a9310bc21489e09a8f0584084810d053927ce218842d084e27ca535c2b314d53516026850f02f9350e04884a28e1f1d943874d41888211f269fc19f03262a4a69ec689096d32fe083814098d731ac2de85bb197d31ae63485b718d534ee2ae85a69a730c9469bc6530ca2137a68ecd1d0292044608880269a6b0dfc2298505073134ce0ad850902e915762af855d094514ce1ef84a30aba1072085c1090216009a298c7750e5512e629984b90a611c9e5af81cd173519d623e867509451a7634e872688cf11b423386669a6307dc13c825e9a5f10cc1cf841a9a5b0e7c21984169a57193c33e4d298c9e17dc14e4d2781f6349635a87810d51348e25781050c9204d4690c667063f1af43a08788863b0c7c250831c9a3f14342a985909a3b039408781489a37044c0a14d1985c60cc414582c09a2f16c42d68cde9a2b041c0a14d1381c604ca044c089011a128a688c4d7098601140ba4d0f818a0a6a686c15302cd) (q (ReplayFast.packedGroup 6 0x3d2700c03700ed37fe1cf847c9bfb17ec31d4dfb8c7614941dd4df985620acc6004df7834a2fa21e3c3c708f937d63bd871b8e821c6a6f9c7310ef537c627e854c9aff193c6bf4def929e16042b58b9e9bdb12bc06f81329bd71dfc07d4de99aa20da2386c76b0e191ab6356876b0dea0daa6f3c45d1b39379632484ad067e18443334de3888e11f2227c43f089d37866ea83709bbf01bc05e4b2d895e2cb239fc6150c711a5e004873f0d2d377606f80f89bb701ac07d4d13895e0d0c68947318e821cc26ecc08100fe375e0358ab495471dfc3514a9595be2a540cc8aa281fb1e0438f40f581fa117c07a4dd581f2374e3bf86f48ec71d943b14dd188f618e26e7c6170a6a18da6e6c47d0c6e15141d548e9895e23a26e5c33301be0dac6a98d909b9336543794da18682346e2568d1a9b3b12b46d04d2181d6044c0a442db87b6128a16cc2d908f60b6a68dcd2102652b4e1a88ad2965b04cc516cd5306dd23de6a8836c8dd71dd437548f5887e0e1c22646e3806e025a30fc7810dc5167e2cf861b8c36187c26f48f3892636b237ec43909651bee37e86fa91d71e1c392c7650e491af60368a7688b301b407d4327895e0d0c596416d86ae346a040c6bd0d1223d46c588eb1b9209d4143816d010223dc19382ed1b3a180c5168c6511e6049c22c4dc99b1623ac0b686bd0d1223d4143827505da2e526e0c14d1ab5366669b8d989b570ac407b4349820e0d226d3c2ed06d5366e22284a29b330d341908323052636aa6c4c5170a99360603683b89ab703ac1ac8d1491cf028401346bd9b161af243dc44b01ed1af60b6832711d618e425b8619029a239c43d82e70d792f8e30c863897a701b407b4b2d8c862cb468946bf8dfa1afa5d7cbb117960abc5ad416d9b1605b2372c76b0dc91dfe3b586ac8ee7185c30984de82db23ac04088f702da21ec19d82e1095a0c9c06f864306d61bc437986f50f021dd43b5877f1b021dcc35686670912196c22e860301f223cc0668c848d7b020447b833b095a038c3218dad0efe1e243c0874109661bc435e836f026e09d404f8d88965b0c7c6d6416d829a05b2474cd5b02651ed63ba87730cb905b647582e1010223dc6cc887b067605b434488f50c8609d41b786f10f021dfc6c08dad020a239c6cd88e882db23ac6cc887b010223dc19d8bd305f20c9c5f187b505862ebc15582a9165a2dac022816c9b3323ac170808111ee369c34488f51b82345407588e706720a1c6cc4dc1810223dc321868911ea0cbc13a836f0de21e043bf8db11b81370e3bf82750f0236da6cfc3391b3d35466a8877e9b6f1bc41b44da791d60b8404088f71b4e0cbc1a988e90c9236dc6e0c35911cd36de04088f71b3f367c6d84da79a2a2f4c075833911cd02060408da69adb193432584de9a4b13dc2a64c8f8c9e0d5c3404c85888211625d2c4f70af911562208454852f031414b4a399a4a03e235ac0df1b21020634286b510f61854040835f11e3166c33f40818c2a1ad443d8d6d06c60c9c47a8287174a28e431b8c8508fa23c40404c85827a03ac33d8c8511ce193c19888e891e30f0c1cf8c8f085223c2476c3a308f90206476806d156a01fe03f800b010135b66e1835f0cfd1ad630a80df1b82193c47483331b221ad43c086f11b6e0db46e1867f06b635b44734d778a7a35da6dbc6831b6e0db26e0c68501be185433d8679065e370c6e08dc78d6a1e046e2c6f106d9370e13a859b11e937062578d91026e23a404f88f106aa16943404da58a4a364e170863c9b0b0a2c65347b78c0a181c2c9c59f0b42137a193cd8b11d6369447b8615064e1a141768cb705f2164c1ad867a8b270c9c6d288f70c2a1a146c988f30c0e362c47587b70f6a18142c988f505da32dc3198ce31b8212846c24dc18cf233ac32685ab0afa33a22c9c6850c2a164c6bb867f0c7a0d6c17c4dbf80da0eda6dec685096d36ee322865a8b2f0a2c64f45938b26165c26f4db985ca0b026c0c4ad1b010d261a480eb0285360635a877f1b0136de13a88f49b07120421f8d829b6b151431e4db38f021dfa6d8c4ad0c220ce43334daf8eea1dcc32d4dad895a18441a186669b5707fc26f4da9869e03ac68d4da59b4a369e6c588ea9b4b0c9c2fd8d9d096e18c41768bb09b3b190c256814d10f60bb406f8da4864f17ec3da87b71b2623cc193811d02a20534475832d10f60bb425780df1b3a23dc3218da586760dac37886f30f021dd435a87730266368e244865a9b3b181430a864f0d0a19e433d8d7506a2144c17c863c9b1323c421b88f4864f0c9c43d84af1b1223ac6ce88e705c60cdc25b868511ee190c3088da18cce367e3bf87810de20daa6cecd9311e63624196810d064e21ec30287b50f6e18646ce88f70c9e0d446c286809b3b34f46cdc8f511d60cec143834d1b3309d45cc48ef820a191425780e305160cf418286eb0eea1adc09943279b2623cc30285fb0f6a366c23d80e501d60a6c47388ef064e36244754d858b4235d2193c10706c6366419681451b0a23dc3278681049e0c9a6c2c61106723612477c4a911dd366e68a8d8906a60cb26ccc32f06c60cb41ab834f11ee239c3088d849b27129c6c9843f0bf612dc34288f71a9e1dec3a0873101aa12042284d939b26053443d4d97873e0f5a6cac7750ee5364e6c588eb0bf6037c240843f094e) (ReplayFast.packedGroup 6 0x12dc4aa894f0ad6287438f86850a96255c321858d17ba1f5444981070aba169c26083a107aa392602182128fab10fc38f80df013e38bc57a89350486095417a81e8889b129c724443f9c9e2534241806d0faa113420f843f12a610dc0a6895111260e7404f80df0d3a1c343bf83b701ee392e1c28e41819a115a3b2c46b01f510fe25387d50e3e151c21f8e4f129a120c725844d083e10dc0a68e4112a2224c30584ab073a027c06f87649c9f1f5421c844c9c9b181c1c684549c9712c42264e4981aa180c2284e458a96150c1ca4e418e3e391431e80e11c81387e0828e1e9c8f014403c47d5829a1f5267dc35f1953193c33d49438f0a038423747d58faa113425889551126250c4a8894f0b0215ac4a7894d090601b45318ae31952254c3c08079074e014c23e86190c2a24d44ab8643183532a622483871c6e33ea4a1c0df0faa2534241806d089a12c420f839d013e1a74723870d0efe0ee46d280fa8fab053438f854b089a10cc4a8894f095225542b585810962224c06f809f1c8e18f431b8e4505ea254c22086050c0e250c08687d4928724d44a1832d05320a2c65147d78e4a1aea3eac93512a2224c04f87d50fae2c5447680ad003a023c0778a6d094611f465483a1051634dc4a148ed80b223b2723c6190c2a24d44ab86431c5d391631e863705c217ec06a8d829c8714941dc4e3988ee18f271ac72b01e937661ac8dd89c3b124c3334d5d83fa0c8a699c089012d344e3548cf99a9236cc479c8f31a250c7e18f8666889b38b42264b4d807201e2226c9551c2a11344a984b30d0a255c3218441029a224c5a6894d00da120c3488c1b126a18643ba8e34983736b471d83990f152d36226895309661a144ab8643029a224c06f89550e3e253c2c0856b19f2390c04c8e2f126a0bd453f8d5d0c0e35bc60d82ad19ae049c5a64cf980ea0e3c699444d92aa3854226476588de1a7635c87230ec911362538449029a224c06f89550e3e12cc34289570c86253c2c0856b19f2295c2a5844d00ea390c04c8e2f126a0bd430c8a7f1c7217ec23e86571c3a1a743bd4e43961e027c4a88d35012d38be1a18e2f1b59113638f854b090210fc06f84af07ae0e6c1cf89510b1a027c20087210e4614c4237844d0c22390617a89349c7f00dc04b801500f138f62ae841107c538ee07082e501f538761cd839f1c3938e623c847b07a218ec28282129bfb0e741fe444d9a660f5c1c284771bfa113270ece1d12a133e6224894f129a01b41c3869119f238de01e83929c6b1e0403c4e3381ba03ac07d82e5126902de04c80b69c6313fc31d476d81da1db2717c7891ac604da716c689096538ae07280269c53190c3334e278ad61702712c94f12aa16042b58a829c47037406f8cbf1125383e4a78e0f12a9388628283949c3f192419e8d1a9c3b0f741fe4e1b89220ff270cc4e91a19385e07280ca9c231a5c39d4e0789f60e526f7c72b01ed37660c182de969b25544a785810ad62d326d0c18303d135de1ee83fa9aeb011c1ca4d5d929e25542c0856b197935160c182d89a7f16341fd4d338a960f62691c3eb091e197254ec39f07a11e0601c803d08ad1dd6076876f80ae11f23b6c0e7004d1dae211856b0ed30fac1fd80fd0e291d9e3028d748ecb12ac703475d8d0635da3abc0411a651d4e1a08d2282cf13d40b3474782aa2a723a2c19d1a7d1d060d28d44861f055c1874135895e04d20bcc15502f105f60aa817c830305540c041f382ae07ca0f7c15703dd07c60ab81f083eb055c0fa438986fa0e221c5c37d07150ff625583fc88a310fc228444d887e1132333c4ad0ccd04e62578138826312bc0984137895e04da334c4ad0cd1199625686648cdb12b433644038956100a200c4ab08010fee25583fa87ff12ac1ff47378e821cda353c7410d4d1c463a087108d271da434947398ede1ce2380c76f0e011b0e3b786c28d4b1d9435245ef8ed617ba237c76b08dd1a663ba86988e2f1dd438b47358f021cd2374c7810dd11bbe377875c8e871bbc3a947078dde1c1a25fc76d097d1a363b6868c8e7b1db43ab45ef8ece17ba25fc743097d1cee3a384be8e731d1425f44958e76125239bc73d09291cd639b84948d331ce424a446f8e6a11ba004c69900111a4e34980089aab19240828da082ff05540bf4d2981c604ce25781329a4317cc06382c7053519ae256866a852f058414b4aaf82ae2aba53fc2f514fd343e0b08d5c95230584694439186fe0e421cbc37f072d17e622285f88197111c065417182b605c20c7c15d031d115e220845687c70e0c1f1439386fe0e4a1cac37f07290eae1c083aa8403057c1004007800e2a4214ec16105390a7e0b0829e8537058414d429982c20a621a7c1611a1d0d261a78d208297052c1a44acf82be2b3a505c15f1aa91c7e0408dd90d1234f437e84b3129e05344a6807f083e10dc449806b0906282c4a880df073a0f7404f83fd0e3e1e0438486a10d520ee405d81b501f537664aa8081050e01ac1398def096e37642598ab5029a10cc4498951013e2c040288077001a02b26f7c08112aa09cc1438e11096237ba708c08112aa09cc1438e111c2b10bc4a74e13807a01da708c955129e16042b58c889c1b037c7064e0f8b0215ac5dc4e0d81aa03e2705c3a108f938261c383b69c0f04c424883fc9c0b005c06d4e0380d6))) (q (q (ReplayFast.packedGroup 6 0x16642ca84de9e7f05840af83248e8305543a04f3d80aa01da79dc1051bd905c627e81d7007605c279cc33511693cde0ee8f1f8bba0a1a0c6c1fb03f2063478f818e8a3b14740c74f35879e01ea0c6c4cf031a009a799c517031d3cc602a805104b93cbe4628387117d3cb678a88c89e570d044b94f298dae1444793c04f0d2a0602792c55103e53c8e1fc8d1e9c3f184470f4f2186760ce419a88a09e3f006c26f4f1d8682246a78dc33511193c661a1833f11613c5e0268f029e2b0cf44d44f13810a07ca788c04d02fd3c3e2d98f0d8a1a14b2785c31306c13c260278f028bdf013c0bc44958bde1252783c33b121d3c16027817c9e0714440be4f018b523bca77fc08701593bf66a68d7d155d3bee0278ef98a1e05f260bc52d0e861b42568c05101592a3e1568c12857f0afc0d781ad15a10afe60b81b9151d0af615f846d05792aae0d581b115553bde0168d0c9deb0f2c6b4434981560d22779c5550af50e5e1e684fb007a0e5a778c4f709fe18da776c5430c752f6601e84fb079a0e525d5ccbd18ce16e465d4ba197ba2e842dc8bd89533049422b4a87953206ac0cf81b7150d2a665d581b103322a625d5ceed15112de65408b79032e2d8a5b8cb5716e206645d54eef84122ca2776c1a517c93bae0e78d589dd3140c0b74ee7848e0792004c00907153b960ae815b03c93b8e022804908ad14de29b85990bcd34ae2d28d2a9dc3123c1fd4edf959a02bc58548e79d923aa468a8107028a036407488e69dbb061c2914edb87c2009a76cc0cb004d3b5e01f804308ad3b5627b81e482233b240a3814501d20442769c61b0cfd3aa668a8ec9020e03a40a28457010e010c0134e8d80823aa233ec42f1d19167e33d859f0cf93b4629687430d913b3e08981449d9b13a4686875502f93b2e5d48b23054e2d6a70bc10f1c2d3b260728d149d8f041c0964d8381aa360a715c1f7063934fe0748e2a86f310ac1ee839d1a7d0d161a283789d8b15ac32e4ec38ad6191432e4ec1822602ac0a24e8981aa3a2275fc10907c6128a39bc7370ef5360e2538d829473038c51c8d288e3f0e7438f4d879b0e114275ec481094e180c226872d0eee36ea370c5730cb90ad637082b49d7708141058c569d73082463b4eb7818603ba702c00b1c093ad60228eb38a0e35ba758c00d003a036a38fc06d0e3d3abe1e1847c9d5b055c10281669d5733b465382a918293a7e74f8bca9d53140c1158d6e9d4f038407c4ea5870e113a2fac5f5069d3a8e2f9834e9d13129c7444ea1810a07ba74fcba905522d6a74ec1f706453a6e04f8b0a9d3300fc06d46e18e621b8274bc39f086a0f5a74ac38f01b2115a749c54507a13a2607086031d113a466ca86b69d1f0a4c3044707801a01e2004c70700113a362b583f09d1710dc2ce85e69d130b946c14e878e6604141a086490d6e1ae4375877f1d0b03dc07d82a306093a0e06a82e501f13a0602a8e009cff0a6c00e800f012d39f61c184a29cf7166c6954e798a0a00f41094e778a2635b273ac63d0c9a192c28984f909bd39ce6b686788dcf1b9c3728d6311e71e1447941e1830a07826d0c54b1b411cee39d8705071139c62a5863c83ff07fc1914e6f813e04c2399c1050e6539b638386c89cd7151c31f4e698a020e52733c58d0c8636cc4a9866901320cbc0a34e65875611f270fc0e31c3d398e01b87289cc3027c6fe4e5f812e002c0564e5d8c8a1cd24abc9570261396e342873e9cb3193c3404e5788ee0f5a72ac39f08293946293806f077538ce02183929c4b0524050c0a1014a009a711c6830c2a18f270ac6150cf117e614985f89c1f18447144dfb8a86137a60dc5090425255e23583fc92ab0cf40828d2887ff10041ff846b092204c24a9cdb301fa2546321858d0cca11a4200494f80aa078a4a6c74b0e7a163a1aec35d028524d622084571127010c6994733868237b2397c043072910fe6f98656814f029c70a8955087e34f2053c43f014e116c22e8483129a12d46f784b7129e10cc4aa868512a2255c1ee858d0c860e361fd88eb0cc9029e21f8d3d014d02de3c081ea814f029c254894e814f0e3405380b68e3f037c04f80f70d3b1dfc34e40b7887e3942053c43f016e254c25b84b5014e0e344aa894f0b0238942b583c507962f7c22b80cd0d0a18944ab8d410c86037432b80f702430e643be40a7871a02dc4a9843f0bf604844a68c8508aa033406c8385096a12dc34289570c861c7c449843f1c4a10ec03c80e9014e32fa38fc71f01be306c07b89350d5e0bd430c870f1bf50e3605b895300da25340908955087e253c2c0856b071a2f7a394c087012d0e364aa843f00da25344a7856b0b0212dc032871f1c9a152c3188e0f01e60b94594893501b2060c6b781e6824302dc4a98955088210fc38f85fb190a115406680d9070a0e344a7858114fe35bc254856b126a2d9407082e5055203e45e38bad0d56048419683110e2e128c1ed83ea816f10fc25387291c660354301844d0e661cbc71186a5016d38ce21f806d129a37be21c84b48fab0e7404f8e570d391cce6f784508e531f5421f84b70d0a255c3218e551126041c06a844d0e521ccc6d9839901ee38cc2368143065e199a72bc70d077139563ea80df1ca703546f7844c9ca338fc7124e4f87e2123c32b47d580da25342c08065089210fc25a843312a2) (ReplayFast.packedGroup 6 0x41166738c5b040e31ea821c447088a0a7a820c56d0cb9255e13a8269127d123e07e8d490926123c4ab4f8b81463e2a81fc7010e9940f604f83fe952300745484d9b89be34dc6cd4d5d813e255a56bcad71832065c61f47238a4a16fa215c1151aba009a1bcc42b06f216341ee839d0e460e34245846ea0771dfc6ee4f3f821a3cfa78ac3431e2a262281cc209170940de135836ca06b1bbc3684f0786663c1a710ce2119093c8619d8f20a0670ccc19d89aea063067478b502f9ec63212816c16102be0c72815c0451f1d40a61628260a04f140427f8454a04b15b45dc50239d22197254ac4a715292aa602e8aa88baf175c2c0502180a2009a80fcd7d03e9407619b80e31659352e6a580ba8fcb1c5c6ca87e49f5315ac7d4501b84ea0db280cc26906d9405e6e98370a02b02241f150138ada121a808c3eb1f9e195a099cdc702653f662c98fd8a01f037c6c1500d819a3772691c4a91a4509c613883709e572974143434386863caa1fec3dd07f9402e195812c9a87350c25150098c46382a3ebc09f07ba1f5a803c2151f21396631083511cb140162808390a0070d347ae46e189521b82800c4a91b753ffe21984b28e3b1bec38e47d7826e1f5c1fe4ffd8c420d6c4784ec384ea3b0a7fdcdbb1b920daa6a1c64f1a863fe619185658aca0f8a7fbc27506e13fd66a981369fe7027c1ee84a9095e04141998645026a118435b84650d310ff621283fc9cc310b41ee8e609fe30cdc7e34fef858e11f27f6c6871cf70d5473d4feb873e10cc1e9474987021d227f4cd95090d3f9e3bf832f1fb53f961358370962310b405e4af7962212c457b4fe3870a0fba7f0c6a101713f7e76b8fb69fbb140427b83d09fb71bd41b74fd98c420d6c3404fd78d4a02ea7eac0930ed923c634388f09fa71a1c21b84b288c312bc1ee809f084a3dbc09884610d321ada7e8c6870df93f3e1c285fb08a92a5606a8a949f9b18841ad867e9f97081460a4fc98c8619144d44f8789523e1a7e3c4a90ae60dac4748fc58de6124c3da4fc3980232741538b3c9f8334440c74fab89823eaa56fc4d909aa0e0c56f42118422160260dc04918353efe07f8dec95472a8c05d46e7808a0bca2bfc4ff0afd0b06373834305813ef626184c50ca93eee062829c9f730e9c21d4fb7990a388422b4fb5823e128a1fac3a31a810fbe1f7848507e93ece7d785010946194c2bd4e078792381a16ec0c505b93ec6086864f06453ebe28085590af53eb62b58cbc9f57132c2bd4fa98ae625c27d3c5f10ca93e9602880769f472ee459480f31505039e16c82df01ce0a727d0c18905bd3e7e1078f909f3b14147244e6f81be39ba7cdc6450c8627027ccc6210cfd3e5e11285809f2b1314269857a9cbb12bc72e4f938a0635ba51cc34314713e4604580969f1f141c17948f38d7223ca7c6c3a708393e2e0548026929f253c0f54f898742148a7c3c6450dc13e162bb84de929f253c03c4f838ae60fc2635c1071a2a05140438c6a9f03201440380269eff071402a807a9ef7128c2ae8f7a9a87193c6a183229efb15cc2434f7b8b4a0f8a491c06d12453de60218ee09eef1d8c37b4d5581be3552790c337066625f2457cf21115e22f27bacdc9090d3b0e2548ec31b920db26cbc4331b2d33165df84b1198928b6516813699732ecc2588cb89ee709bc13480809ee31ce43ac4f6f87ba027c09887d707f93db67b28c9898cf319c5ca4e999d322ec27b5c26906e13da619d88e90926367251cc0e101f228e435484931b6636b27b3c10506662cb27b2cb9f0962322265eccbd177131b66368bc69ec7035c06c80269ec315ac2434f5f972e330663e84b118e531b667484b119ad319e63384b118d932f666084b119793a6665784b1196d298674c812c94bb0d543278f5c946b28d452e85b314c13d76086832b1d393d6e1c0844308f93afe00e84471d7d3d6611e82390d013d4e6388c7b08962cd2457c333115d3c661eb83d31dd713ec1094e5d820a39723cac7930f2a009a770c1fd03ee025a767c3531d9d3b6e21984b49d7315ac2b9889c9d4b12947524c6b81d2030c01348af86620cd44574bab98d62eaa6c1c6031b053a062548ec29ca712047294e2f81c638ba2bfc55b0afd393e19c8f18955706bc5554a8f85622a3a71ec2051d71361e3218db09a0307147404cff80763baa1aec0eb06b91136240844c82cf054c0b346ed8b1a3b843344305860a1bb43758d630f063d62621c41b08320e9c76d4c1f811e38f23b4c3dd0ed11dae1ee84a90ed52fbe6598ce7055e303a54ac6031b0d1f962548e4e8fb31f642b585730fc91f66430856d0fb12a1e5438a95034a06c45f74adf8caa128a54fccff190e16bc6804a8795be310c0cb8c1e8e8b2a1c7a9874517da06a454f462788860e04313847c9eb304147abc3410cce3d562368132862f0c5c2514f53950e2ac45fd819718553a4e1bf83811d253d460e88d668aff08442bf4ef381de11f273ac28b175120d641783871069389e3418e1488a33bcc2bd85570cf110fe253843f08a12a762178e26886b10d454e430383060d3416f43018606124c1804dfb8a7637ea32fc6850c2a396c33f8e750cf519661368f4e890f1964243865e9e9f15b42e04f4d8492078a7a5c6bf0f1619a27a4c00b002a025a7a3c91b11020d0c47d4f4580863d0e28082129e83)) (q (ReplayFast.packedGroup 6 0x34fc23e499b86763d5c6e24995820a04ca4c3c3dd1f0525ee30a86830eba18da49fc5af0b72297a481c337067a269a456c6850c2a32a2403cdf50cb920166e980f484cf099c6ef434786ce354c35a4165900a0b844cd8d8b130e05340b288ad0c16185406f8f69133905966c58987100a059448182e113360d1c4bd814d115a037c6bf899d0676369c4ca86f1127e3524335832b03ee09e440381370b0e06f404c825c900f0cec37886f31a9236546f6848903ee09e48298567045d20161a3897b1b16261c402880705da3fd449f8995133a0d5432f49959b16261c7b586f31b2a190c4ca4ff59336053445680df1b16261c176816512060d1c4bd832b14ba09e474c899d18ca02cc19d8fc79fea369a4cdcfc7068e25ec402880713363204806c03f21893f9e25a854b0875266e8748fc71b16261c40288071fce0cbc83f80dd11ce27cc4cd4fe78c8624fc4ab836d0de636544cac6e113293f1e45689951b16261c6de899d06760d1c4bd80df05da369c7e38f690dea24fc22e877f201a32027edc4ff0af5157e2af83e29e573f9c07a4cb58efe3f6a0b2cd8b130e09bc178806b06e21bcc37a85311b2a1dfc07a80cd02ca11344cd41658322362c4c3826f05e232d41a3897b08ae32142fd8d4f133a3cac17c82bb17ea31940b2832b127d32d625489948df3037c1788cb4868f0d1c4568d8b130e2014403814d05da1be43bd877d0e621bec226836b13360cbc47346f9868e22b40a686f921d336f44ce46f99b16261c1768645066a0dac6ce86f508da11743bf89f301f2266c0668c850bf640044ca46a78d4e1be21a3cd8b183e261a194c4c10a26182431b414f820e0ca41a3814e8dcf141c373831d0be60aec47550e782c2057416c4ea78a22154c75350e5861635946a684bb0e8d2b5e8728beb034a2b5a872c16303622b5a56dcadb02f9438e19d80df0fad438627b857aa1bf0d7c0558681093a128420e84790291437628790db8aa21a7a86cc44505390d76083835ca1af3df46fa8f82a1ab16bc243500b84e62742641cf73014e099c136891899030434805466f89523e0a044c66f011238f42514c7f98fe320c2d58c80a1a70aac5c950d1a02a128a1d5c3c500ae0eaa7bdc15d02be097275dc66f1ef538f62ae840707c537e630c847c9a2f37e468b8cd50b56335a6fcccd919c216dc6724d279a4e3aec71e8c469a4f2fdc607820717e532d603584811a4e3cea59eccb51679327664e82a5055e2ffa64ecc010552327265acdf9196940fe2e4875c9e67072479944e5805613941d9844b071640fc2974f11805a3c443aa8d0c8437086c67f50cf807207647d250cd8b1a10a43218a9d0ebe432e07e8db31aee11a4332414f829e04b4635c03f18d50c16324810506820c12864c4371c59431e30a8d7f8d0a35fa862c35318d5430e3448e27829a12da3aec75d0c96389a860c35b0cbd09c617582709c3b117470e50bf81d641fa850c359214142f66748c152177082462e50b98d2e1b6285bc33b0cd6371285ac7811f6d42ce27b863e8e770df439d469f8d3e1d1a858c6150cfd42be5918bcb05622ec282bc06b20ad42b62a88f12a1570f9c1d88388977f2efc17e8b84a15313ec72450a78a2e01840c7805f08f9429620e843a801b0054006807a994b32945978c1305562ffa652cca516760aa45a44ca585660a9c65250a38da21b6c753c17d000a07ca2f2c2e71d4d11662418458828316742f2410f821e05025d3cb21052e2e9a850c0eb0156041c0a44e3388920e1c7198a7c9c6b027c7528fe09b9f38d46e7509f81aa38d42264daf891236ba160c611058142760cb81a9185d426e60a8b4b054e329a84ccacd0766334a84bc3a107a942560108013012d424e00f8011012d42461ef841c9a1716cc2dc8d0aa11f222c2b588849ad735ac642508d8be60a62635c12518d5422e273874121130e2438086cca10f076403b507b89ea1c0483d446b96b608145c2445f88be11ac1dc50858ac60802841cca518260a8465a4e65820e39f2181c61905ea0c0a4f9c2ed1b0523ae22b86088cdb2fd4602819f17cd05160838144891b3444732448b84fa3d042f0446f8882111430444038806199c3c2878908de358c24681388807124c24589f3027104d609b813508d611b42488493080623ac336508182a212da83fc14d1a2941f63278678a0f703541c54f9389a60a7210bc2171f2541e619c907791ee361a83ac33106d5369e19d8da69fb335b47ec50738a8214e46b6503da07a0d0419989d8a07b268c19d89ba9e4326a42c689a69d4b03f46a4903c87ff027c6a480fd1c360cbc33f858707fd307e1768dca915f3c84457461d893e307a2fcc61d0bf1373e23f8ea49b9b373c6e6418d82ba0632838c06d1d0941be234866ca0db17cc304506b80d62422834c2ef1bb5419e6d58dba9eaf04146d98d490c923d5a832c33b0b1a19aa6d7c4931b5e1bca831c59b1c4d41862a3863c8cd735246d986690cd6124c7aa505f8a0e182282ec6431b3f0b8c6cf505b8c06404a82cc52715c1415e0368920a0ab13fc30450538c8619726d5cdab01f54146223844505351bb633584690dd9413e3218668a09b0c8c2518235046e11c420e504980d64122825c54507b1412617480fa9c3703f46a4809f026e04d42358e1aa08f037c09b50078082401a73ec4431cf9) (ReplayFast.packedGroup 6 0x5ea10dcb5516c60dcc0ed821b050d1396006816309ca43c45b18647070a2c641518b57071213e42f988ea8c8f04ac3a844eb82ae0214025868c89cb00343a884950256080c0208eb317b62edc1588b26892b080c782421b8bb62daa006c7510556081c0b1800d075a0ecc095821b06eb0dd40bd81cd03a629d21bacb5514de076403f421b801a0ecc3a882ab040e058c1ba8b1914d2086c58f437582c60dd400683b314de0fa61d682031c7d0e261588b6886eb00341d987510556081c6b983751a360dd410d82b114ed0dd65d1821b150900363a882ab040e058c272800d02f62d52006c4e50ea205ec27287510556058c101800d16a229c411d8ae5010a13b42a88239047a2d745b385ab0a1a0e241f383e907ca2d840a284950dfe359439e81f50b1e2dac19a834106ea177c463449582562c645b3850d16ba283c509837d02ae1b5427586750e961cf425f84950c8e163a33aca6f16ce143429681b916b2198e1b982870bbe2daa275c50d141e284c50880371a66190424a874b0a5112560ab8d650e7a12fc0fa858f05fa0bfc3318494871313b41c4850d0b561c14275417786ea2daa006c163001a29bc091c1a514e50036573850f02c60aac27285250ea2080c58d8b5906e62c745728287006e43d40bb8a1109da1544091812b197e2c6439d83e7012e34cc5b0808d001a17341e2826308fa0b3c33a830d06c11cee027808502ee0df40ab873b071217ac37f830b0d1a35340c080bf01822dc415b829a963b00dc7d24b1b806e143c0d18b831a9a3e945724ae782c61d44538c033171d13963a882ab02c613940178033171e29c410381cf163929c61038b8114e913963a882ab040e058c10184e50a1e29c45aa8b6f008206f45b64a7189ca143c3a8820314e207340dd8b7300823acc5be82b1163529c60b184e50a1e14345c444e583221d44155820702c6080c5388b551702010458e8eb3174613940958b1e94e329c45a98203182e06ec57380410e51305e0b18a7116a62b945c5c23b16a129c60c88b830ea213b41be82ab02ae058c0428d4d17161d2c3a687010716285c538804b0d1a033c58d81bb171f04ac58c4b1b82562c6a5c5c19109da14ba5c4cb51047a2d9a538cb8914e206ec5374b89838a073c5a84b8389da1b3487786d096a7064453987510556081c0b18203163a2d4c5c0c20316aa00ec0e98b6d9d662e540958ba305622c7a5a9c1cf1cc62b9258ec20314de29d40e6804114ee3acc0958a85056229a23a8c2ab040e058c5ad8b970ea206440e781d1037629e45e28b7514e7143c1d9802f09da422c3a0856f182d1d460b1830916b51ace1018d5889d71d4429442ab970a2db45c18b8117121acc0b18b53040635cc15581d3039a29cc27590c485572e3c27683ad1ab205bc00780450076131427e8b1d14e62e2c36a86ff06160aaa5b6c16316a6080c5b68d73171e356402282b116392db65c2819117022e240b18b53040633146b98f51043606ec5c78b8b14e62db428784e5218933160b18b5317022e2427686b3075a06441018b7f00823acc5c78d7109fa2e2c2dc84b90e9a1c0486286d580661b525c0c16316a62ba610187568d67058c5a986b3170207345c28d73171e04ac5744b8182c60c245a942ab85562e0414d82b7058a2db4026850f034a05fa574ccc516391ace0b18b53040601046ac8b850256058c5a98ae914e62c742758d69171113ae101816316a601045bf8eb3171e13ac35987050ea233fc6624f0589fa35c267fc191037a07545b68b8b0a1e0ecc2dc852c8d6700ac101816316a601047598b8f09d61b541d986b317152ba60b18b53040600ec0b88b8b09c633fc5bf85b921ee06440df8b6d0a1e14ac3a5830b1e0a391c57450f7840600ec6ac4cff82c62d4c1018cfea1eb014c03b5039879601e2777c50f1723013c56d41638412159c81c8b9102c643125c8c2091dde2e445c750f38a1e013456d4b918c622e42777c567207204ac1598eee82c7058c15690f196b208245c14d73840635ca877c7010e860e242b7852ca1db0bd45364eef9dde2c72875c4fb21d3010c6428212a07340e45e3507ba0f61d32869c50f15b543160958b1c9feb11dc31b4f838c6e1864309829a9b230c2c3a04cc585622e0a5d6c1cd0c7d28762698582942f28741018bad198a285c23581231b2236342c1446b88d62e5a50bca17040a28426c8c12b1b222c7c1028b189b2313fc6c88ba31ce30acc5aa4e6d875a01e26c8c2030b0208146c88a6f006e39b26c8c0b51b2139b610182050b02025c0438ae5016636465b085d516d533165d68203143a28545a98b850256048c58e8d8d0b0613fc1598b8e975b3a3450ec203198a364450e8b8d040a2f1c5b2812b00822ca469980971d6600745ef8e6d05562eb26c8c2030416081c5a98b85142a010409580971a6600747598e6d1b222e02736c3110bee0a726c8cb1d05562e3a662c20316fe2e7c50b820916aa2e5c02080971a6600740958b1f008233146b88eb3098a2e8c14e90d29a370ac45ca4cc582562c7c02083111d662e4c1558ba2891b06242464a95998a332a335c4811529119619d866a88c711942318d1a92a31afc3c586bb0e4a027c4a844678f061adc32484671b21377e30c82f51ce135fe27a838b1cda059a6a9c33b0cd636da654c45d01f5297e01b8078933b)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c43c84d9164e21443e582f10d391df619d86270efa037437d809f1f8d1fb63788da68c4f118c37d8013004a008400d86270fda1fd47c090c712c2202a09ac42902691fd63fa8fed10151fd63fd84d914221fd2313c80308c6189c43a8827066e110c6c387891ac62b7c07f8d2890eb18543a84627a18e200c012801b20ba03bc3a882e710061bec1bf802100363a2443a845708aa189431384b7015a049c04f8b029713037c1768da71ed21bd422e903a9067190c3354803829a200c2318b8917b636f4413883305ce2e2c320827506e21bcc6ca886309523b125edcb891036389a5c4cb890df62f6c13a90cd0ff62d761738b5c97b719841b18d3d17b5200e6c590c308c61bec26a84cf098e203c41c814d1006193c41e85a70b1a20bc2bd856b17b92a260da81af15112f6e0b2887920ba20e25eac2ed01e92f4e2258b46976b0a9c5ac45898b1a23da255c64509560f742c44ba598ba31f41038ce897471a9c1b74b9b88ae3ad422a4b91820a037c7b747c380da01ac3e14b83813e1924214840090db120c8384795820a39ba3c5c62f21351afe120867a88c7118c35f8d8b05f61e543ce46bf8df61afc08286450952118606f84608d7f118c6c5882e88031afc3c586bb0e4a16341a0906f0801206e342868910f11e5622181071c4e1a1456f44d988723a4a231c81b09b221b43228d9f0f2a110c17d881b0df62b7c07f84d910da1914255801300362e0c1ee84a9126e118c3d78689164e34f43c78077023a2e3e0358acc88c70cd423384630d312e0e26c8c1f0f491e5600980250042006c3a8879514e3182c6aa486d983e1eca26cc4d910360bec26a86551cc9219617a8a7090af19242c6866890672e24405481b983e18543d3837f1eb636f406e89f315321eaa3d3c6851c4d1bee37d886d0d0a18545c7881b1b1620cc71387a69007043473e47a7983e1e9a3bec6191eb51bee32186fb0cd6219237dc64306fe11542fd86fb0cb612a442b46fb9b1620cc3b8877d1b661bec6c388030c322e0c6d387a6971f2b4c67d8750971b04341b04b8b822639f25c4c619170703ac7ad4b81893211f25bec183050d2dee19989c08fab037c3ea4b738af23e125b8cd8d174924e634286368ed70e741c3876a8e6b12ac1ee873512712db6546819d17d12c6e2c690ca8dcb37943c286e5067e184458d4b6b81c21cea5b4cf770b812d9e176872696c3374c22c4b5f996a03ea5aec27506721bb46db4b5781be33e41738ae696a71dd43c08076891b01b42464b51832a31a2215cf3f08552c9e30c82f515092c9630c854705ea18f258fc77f08b12c6e070828b1b712b9e354845895cb0e1c6df4aa3867233e41738db6950b1a24830496188522582376cdb301fa163421486ec94e71a2437e49519b16029a49bc4230ad6190c829858d0e6f432c3b845898e6e3a0209ac58d12a2027c09a4147828e162469e895c8b13051c4ac81470ad616a42c08d8b014e10bc13a8f6d050e06446de895f126e225419d8bd1047e0904119823915ea2f745c68b7b0b16162434f49378c86356c6cf8936863f02ac7674147863e362c0a34969848609040a2496181be027c19d8951026d24e638a83f0828f16a42c084b5083e3b6c25b80a704ea24e40a3856b1eda2f441438241046608e411f81911fce2f745c68b7b15ea2f5c2868efc828f0cbc25b8edb1272029c13a85a90b0212d420f856b1eda0a1c6de896112d20b9c0708339066e1fa43f3889f11ce051a4b4c93b219a25024b0c4b5083e0bd41768cbc9273258434280a704ea2594321858d216e225c47b832f06723454075893891ef23dc33449638eaa1d0218fcd8b1bde029c4b18edb12d20c7c44e8d5b14e50c7e05380df013e36f44b886430676438c09b8469063d29ce0b28dbd20ba25c2538c0eb0c323762246c2ed091929a61768e0c9427120c5e9471f89061c7a508c39d21c51a7604f8427073a037c34e84588fab120c03687d4803f006400f80ad1ef5283e2598c8508aa011c70348938c2e14d431e4751803600940778f5a856b180c06a844d05ca0ad239dc2e70e4f32d422c46638c2a41cc31e4597986a06ac613452985da427a272c615216239dc33d434b86b60d2c17c448d81aa373a155c0e1209105ee16882d3091905de198859682c701b45518458828f360c4b7400d82c605ec5ad820302ee0cb40068b5f1422051c1888892828f058c0bd8b5b028e43c40958b1905462d5a0bbc16302f62d6c155820702ee2d521bac4fb0e5d086e28781a3172105ee0a3800d02f62ba45da820300823acc5ea812b05622c920bdc00d04061d5c5e04147801a0aac10381630406051c5ad8bc1172e07346ab4147828e35c40bd85090e4d051e10d84e316aa2d7c021814716c204ac1ba86630322070c5a8850f0e821b443a184e5075a14ba272ce2107250dd65b08a6f07960dd20a3c4e514de051c6808b5086e711f41698fc0828f07641b98b1d050e010c87a85b709c615440a3874b0a5219d61d6807e8a53143c294414795ca013c28780850616359439e818103ea051c7918b66828f0bec2cd824116ba051c727833d06622322272c5b709c60ed40588ae509ca08ec5a8864704862d9a323c50d0a5a36443a544e5834a2e2a10dc21b0c8e1d5c5cd400d8556081c0b182030ea20034272821b0c8e3c145ce4647839a) (ReplayFast.packedGroup 6 0x27c619889f08afb36342be448b96e6122a0a0c437028137a630b861316e510d62a284349bb70cd481b411382260d4c74e4dc59fae1bda1b2cccb06ca32da6c9c50107b12c8e5918bc108962f2a5b3ce21045d27e6146822e93ef35b470a49f185ce1ab42f249e381be3da24e7c33916d526ce2f184b10bc1264e37a846d1bd525863b8905288a318547788450924f0bbc701449f893a127c19048d78c7e184c304485b9966082c6004859996e2d2c5ee82b11a1e33b23d3d05d14050d2620e8020829f02ac12f414b8692235c0a6814b06921e9c46b414b8692235c42d885913f2249c4e7814b029e264c37289b2924f27e46e2896086930d246c589ce8693216c42c892713ee1a241a489f90c2a12cc81f8d9313e10d2649389f70d121bf44f18b570692264a493cb6713f21a14493899315a626cc19980df0d0a2b4c4d9899584ea26525b3c34920ba264a493c2e7124e27dc4f8c6831fa627c434e86fd13c5249e17380e304ea3d9c86389b28c030bb44744349869209d413789f7164e249a2fec0df0676190c6d385fd0c020bb437886f30dea36744748d4908ca36543bf845d0c1e0404081904720a636ac6ee854f009600ac708434986920ce419d8b6713250d263218db113260d244d9899b16cf370446b43499bd20d244f8858d13ee190c6d8899305da0db46ce86f508da1174593877f1bb6249a1a4cde90b0e190c6d889930692235c06f8da705da1bc43938d4913c6411c04c8d2e92c3190c69e84b512c227c476d89e31bea36c44c98d5b11ae037c5b34df5866a0ce419d89b313260d2446b4de98c8623da4b0c3f712c210ea6e2cd3d04ea27da6d8cdb105ce37a25aec36d1b3a1bd4236845d1bd5258625a841f087227dc13a896116ba235c4c98da901d626cc73383351b8936b637d8df50dc10c5e0488316816f3b8c05b47b58c8636b43da87829c6f163432184a90ad60f7486587150ee24042712c29b194937de6fb8a8c9c4301040b94e0d82c2056c6524dd9959a30540d88ce29ba70bb417288fa97bb2f746534dd1818e03ba6e7cd7f04b5373662e8fcb18f936fe1c08383082a00826dcc1d51acd36de04582009b233d342f0447f894a11fa6bfc59d00423d026becc65166a0a8c6304d75801a2ee26acc0a1022105c601d81711d6618fa6a8c10d0645220e0368882808b35340228baf0d1e31a2022c0451a9b2ec45d482a1054a0a8c5e58b5b20562c8a533c31d14ce0c8a699c92b0ad624ca2f7cea11afa17ba634cbb116b60ab45914045808a42bc687800f1f1d01160228fbb098a0bca602c6150cf52fee60281ad03662fea602cc6903523012694c0eb06b2389268dc4730aba1dca67fc4551aea32123b2c4830e1a1dfc3b283b699f727ac04f88d2998b13a40d88d0c996b11bc31b4c9d8c8638ba647c2cd08f9201e2488493100e0fc22c9c64b0c9a164c7694bbf977e2ea217ecccb05fa329a61ac15d02be096a17ec2fd18b92b6e28784e915b52e868158ba096932d2454d4c2ba04e15ea613cc170c0e18da5f2cbe51ba1305e27d84f908a92fb625086390c7a144c3b3494d89c6153c4a6852a97cf185472d8be589f218f25eec2a316952d265a48c3897b7181c6424bd784aa30f25d0c2bb0a0e23aa5c5c04502e52d462818ed4969306c45f44b3d888e4362175c2eb18c92c5e7aa8e28961f0f2c71b4b0d833e3bea581c44108e23d0c802803d07ad28ae222844120bd261e4c38a2a95ef07540b94adf8baa15ea547c4e90332143c2964a1584821072401c3b31005261e0948a14888700dc2218447010e408249cc5111e1223d681a859090eb143401681b1076a3b44686443f890210fa41ec441094511fe23f88f4906b0dbc6a88668904f2cf45478b2f055e2d2240dcc9d2105205621689c8901f14447884319875a39a20f9c5531e2e35f40f9431786320c5a14cc2f50531202e1d9838a900700bc84546fb89521bea3fdc0351afd1fd627690aa8f97081c85646d58c2a24e22ebc2230bad13c627886d48c3b125c30e47bf843a3d423d9c22b1dd1024604885648f5700846e64379895a0de23ccc4251edd0b0607182c086870cec1a1477d8c2e14ec31e466d83160b7a2fcc6510bf1165e02183d71cd106d62778d0c833706d43be866d0336068c5fd41b5836a165c0d381af185506d65f38be5036a2fb23bec19303322d420a1c4a308ea050a38fc4ef1ded1bee21289868d432e84313c6270b5e16cc5eb4627973e16ac5ce416d82da11ec64744d98b4a437a231c44315bd02ee6ca8d4e8043362c010880308c61e6437d80bb218e1ecc3d7879d04ea43343d240bb89b21e843d2868906fe004c00d84b700f201b456a83870f56115c0938acc804302ec31380211b16431c41e40218cc202ec40186fb09aa0084267801b1b161a8434488390b4e1634056809f08522bda350cd8b0966107c38f86fb0176027c00d8803004202b41bf86a109b220ac41a8b0c8e3f02ec40186fb06fe008400d8457019a02b404f86a109b21c7c41546a18cc21bec26a84cf1072169c2c68b168c4f02ec2318d8b101d02ee23186fb0c4e1df43e5882701763ff441140bb8d0a186404f842904ea0ffc35080bb00d601b43df8ddf10291f2e3be862710061bec26a8021098e006c3e585a9218e02b404f842910c615ec2b58b0f162a12c457a47cb9036)) (q (ReplayFast.packedGroup 6 0x2e3c44543b7876e1e943d188b50c8a12bc1978331114e164c3108c270cd6052a257cccb04ea31f43d187a508a233a41ad88a70482038439d8ceb1c2a232c2d5907319c5119e23384af065e0ccc411881f01be185432f859305c2309c6c189bc895f12bc259841f05da037c1b586f10dea386c3bf89b908b23ffc4d644af999623bc2554467876e119c4da8dcb06660b9c66584ab86b60592233c467065e0ccc19b897704ea3e6463e85a504863a6c4d844679996119c13a80df18fa08fc585809f13623ffc1ad89ab0e7625da233c0df132905e60bc811b118e08446748a491b1a363c87084ff0da905e60bc83b7134e037c0828645095212cc23089d708662724241806d08ce3cec19785a52161119e35b86b91b2a1dfc32d80fb0bf60b8439f43e593d210ec66e43b78ad611446744179949227444d0864502f20cbc19e89810c423e6433d85a5139a10a404f8cdd161610ec476824f015a2a4417e417981be04146658f3b0d6e1ae4375877f02f221b44e1417993a23ffc4e6809f161608fc12b8c7d19d6094c2d9854b19c501c67b78bcd00e231f40bc8ce9076e38f441a43b782f201c463e8ccb06c20f9423384ab11ca23641378f9b05fe222c3b8877b1bbe36cc38884b305ea18644688667083e18f4241806d076d12ae25589fb13823cec7cd84a9204512ae6748a4909560bfc30c87711de235247df8d8e8957307c4da446793a2277c4d38961118d0f960bc8ce900e238f463e43b788d2390a17fc4a920a5094e805891282f305e441a8f27042215ac6e242118ad623020bcc07118fa2924665836102f2084412983b711a1094e5238a4b04a60bfc4fd89c11b963cec17086b70c3218e46ca85fb20010bfe52482ff135a0ede0368acd060f18643ba8a5e85ff0c147ab82890de20dac0928bdc84a727444ef89a71392205425484831aaa3cec0828f570c9201b423486b70e120edc1f28698842301c463e8ccb02f20d8410888c704de377c44542118966107c7ff856718fa292452382111bbe320c17f825304de24ca129c64904a50bfe137890c84a70084182810508ce0a24375830703da08bc0498125023602540ad876d019640243a480271a7611f40c4825d0c16167a108c9d113be269c4eb81050c9212a41ee84ae82f30d8415b85af19d6095c129824d161630f462e804f0f961b5c34a827302f101c62b48ce90b02080c2c58071106a332a038cce9042231742c0820304ca291c13c858b19960bfc03f8acd00e22b74255833500d62232255c06d116501c656e8f0700e240ca17fcfff0966107c3908b7b1b8a12a472e88df117a0bfc2554e5d926e0cd445b4dc59e72236a5bdc8c11192433446147218df240f41ee87211e0e09c404f806b1b891c862548fc90cba1dc472e8721135115a62b48f81106a332c119858b18ba080c1048287182a049471f81cd16962b340798cb6906b3c4c41a8b7b13bd3e062b685690b16332c7c282791f013e162b586f9112d3e0603f8acd1e4e15ac794c06d11953c9e2b586f99f02274c19989b68ad33ffc2b486f919960d842c582031bbe0a1a37ccf13207a1be441a89df1fe62702789c8c711ca0cd445d483586760d044d346f99f0227ea2b4cfff1f763e142b4458b86c208cc120823f04720adc62e8ceb161630f47948aae8ad30a1c10182650ad615a40a5858b116a423c46a88c111b619142c682f1066a20d22c5c6f91f02332c1b08241047e08e478982b719d62c2c61e86d70b163c9a37cc9d3136e1be44954f13846608fc62e8f1316153e162598e951c9a3e127ddcddf06c2332c13c88af19fe029a7c2c28705e6080c60a8f8519c616ac6758243047a08dc5858c3d18ba143c0cc90da9f0b11241d683c9079e11546698acd0c661fec0d68cb69f030cec1a089a09edf05445e64e3d8b022924049811b1b1e3ef427b84a319c616cc2de8ceb1c7a33724b0c4a91eae25827aac5b909c6434a797c56d0ae627ea55bc4c5156d158e2b186549abb3cbc4604721934e268c7908423219512be25786990d6e1c846ae400d801a2f1a7a8c037129d3d36813857c9e8306745f84a1d99da29b4653466d898a2872311c6230cd93c8e60782a1194533fe2b6857313a1305e67f8c170c752b76036806b12211b3e035891a800f001c3678adc9e433c844d14e37884638da788c40f04b1373e288817d206a163a67ac197143d1aee0c38dce8843108435d4cef99ea33bc2588bce9e0b12c43484937895224da77ec1971e2138f624b8e3c988736fc621480b89ce202a774c5b11e4533160168cc497cb11ec5f24be78d0a2f9a3fac02f0fe93b560218e069da7024c2c04ed18952435a719c3ad1c65100e2568402880319242004ec5806241ea323c1a50c8d2e462128b9095af019456b44678682119a37cc3330df11f5621387d49d3b1d241eb4e939a22373a210c72508411d5e6608c6d0b72338a3a9c7571735167e04c8752881b103423e442187ba10821a4c38107060d222c9c5930b3d37f619981329b8f371c6f6460181be1802210c4211bf939f682e81649cef0d844578cca9b630ce46d84b5388822d4a737c77500ed39a603f8acc89b3185426c4e6780d601b44928b27131d39962a58d971401398e2fd8636819303242ae4e118c863752701c2ed1bab36741b5846d08ba37526fac441204e363a6f5c4170041) (ReplayFast.packedGroup 6 0x7dc17d827b044a31741018a4919d20c3c36b86c5096e087460a8095024a2d2c01882b3036a0ab484d8ced196e18cc17c8dd9059239ba014c01f021a292413f828105ee0c8c01480a703022e946e68d8d03f906061408c7d05ee029c041831719d1020e1058c1500823b82014c01f04fe0c8c1408c7d0302064408682fb149200a46c6831718ba160c29f85010a063a2c6698c151b9a3ab43608d651d4207bc58580831cbd0c5e0868a491b1a07f40868a491b1a0a042c1853f09fe3a2c04884a306363aaa0fec5030b0500a600f818104fe0c8c1408c7d0dfa16a40c882fb19d2025c18b8365005230546b481d3037a07546698acd187a338c27690f280530bec0c88281012e07f46748c7d04163b8471f800b0052010c56681b519a61b1c38287f519ba1cfc1a2c4370159025e6748c7d18ba2e9418786d70d8a0d1460a8e3f00822b3404b80af010e2c2a1a2c71f0d310c5e524831707ee0dea191cbcd03ee3174101828118fa1bf40c882fb0966151c671832319d2171c675850d0aa607c436b86cb0d3613a42738c151ad2334a191c7930e4109fe00f832302a209fc1a243238646064408682fb1492127c10181f714ba09e462e8c7d179a14743be8ce9045e0c3c6b286df04ee16bc2dd875719d633740e085131e2234ea28ec27903ee0bec28e8ce90efb04345248d8d18fa317410181910fb23ecc6c790e1075a334c0b48ce3182a426475680951c8e01e402a86c11616439461e451d84f231f462e82030322159c187822f1aca1b7c13b85b90b5e338c67581d704ae3b7a24fc0a70b0233fc6744323979a0c8c63e849f069a0bd41b2449f864631f40868a490efa332c1b282690a3a0eb47ff849f0f5e0bec0fb8793103d14761918c7d0efa332c134836507ca147469587af92ae09d419c89708a3b0f9408682fb1492080c0fb8f5d0f260c743298ce90a3a3ecc3ec90e10152338c04a807921311df61918c7d03220bec524877d075a3ffc18b8c5d0a96338c411858119d22e943d7482398ba31f40c882fb04061ebc40fcce90fb3080c0c8810d14923ecc6c78cd302d213fc3e5cc1519da1fec092844b16951ebe18785b90dae1b2c25c477d86aa0c8c63e818103220f941fb877d0b0233a41bd8ba512ae09d44b8889d16ae25721bdc24b049a2c2c67585af06f51df617d81f70efa1e4c674810d1492363c0b484ff182a33b409282b316951e4e62e82030ace0c3c11786d7037a07540e98695187a338c3a08acc8efb07dc0868a490e4233a46c690e11b1e13fc31f4721996e159c117812502d235a45a587210c7e18f430988ea8e43075c0798acc86f709341228ceb187a153c49c432383220bec1bd832307ca377c524810d093e0f9466582790b0233a40c8854b19c61c8467582371a760c742668e7e8e4316ac28681650672253224fc64f1a850c8e81682790b0233a43ec810d0646127c181877d17ca366224fc183187a0adc0ed81cd03b21e4c6718c15159a048c1048cd31ef23172191c2790b0233a40c884b30646070c0ed81cd03b230f46718c15159a138c3a0804d21a61b342d586c319d6331411b90ba864740b466582790b0233a43ec810d196e0c8c58584090476090c8268c3d19d6194432982b91bf605942d58ce2864732dc8168279021a0264191904d0ca2194c6fd863d08ee107411b8e7f06390c8e1fb902d032212741ef8407093e0c8c67582310a9e30f449c85ab19c607446fd8c15052a1c821bdc23f048208e41198b0b19d630f462e85531e12021480f42f782a20bdc1bd479383b207340ed81c3159a30546718c3d09d2143c77e475d890229a23adcb0d18791d662fe8d4f1b92369a3a4c36b08ca1bc239fcc7d161602bc5668037038e3b8412c4721855e0a8450e451d98fa3174585825f04b23a8416286d70d8a1c8428e8f33038e06f46718acd198a3052390c055015e2b3200fc181003d1c2610180968d3338fc566464584060a1a2c5d09919c506060a68bcc80e309d483c401f80e2362c37e801f056e0604322858b09662c9c21b807f159a01b40358e67123a247c4848d5508d2438a2c5c6fd164e162a322c6fd0b3f2c9c255c07f076f048456641819ffa007a090c06b1105007e00f8e7709560eda00fc6fd179a16a43308fd30b36008467590b1065e04842cf8181003e1d744bd8e23136617ec17085671eea0daa2cfc1210b3642c419790630c2a33ac7e980210cc216a406f858b0322151c1408ce30daa007c4d9850d129a17ec27f8d6d030e148c2cf839b13421f5c4d1459f9e763fa435b41218b3642c41978fd30242167c45088b301c20b9c33d459f8042166c322875d0b3e388c45388cb05c2038433dcb6106d519163c9879f003e09945b5459f89521d744bd8e230bf60b847fd41218b3618547e9802111462304458879b117e162c07084a912f62a142fd82e11b76048422c458b80fe15a656e8acc83030cbc132823f046608e41b68b0b18ba30f4378804f010a154c2888d490b1e1d6c3ac86951af606044aa81f4895f06ac60a44ab86c23c546654467820a37f21dbc8c906c2228c7278cca80e33dbc03841799d023a4435a407180e22f340bc8467076e1eb446c88bb0f5e1914255832f066205942c98621184e19ac47044ab999612cc25582e720ea038437986f51b2a1dfc80084590bf6234436a854b079e))) (q (q (ReplayFast.packedGroup 6 0x235240bc817116e24dc45a48178c860cec6d386010de21bcc24490651b2a196c40c88170bf92a462a58d96950b406c534c56b0de6365417f4a4784ea266a45dc689117628f682e8a3c91770d8c34486610c8620d452382651176307c33582ed0dca09bc4708dd502ca222c06682f50306321431781e891770d8c3308835117620744108a4b8eb212243004a4786c6198441a8643148e266c33582ed06da23846ea86f3019a365464285fb20022362523c3630cc220d445d881d10420bb406f8953965a12243ac43fd8852386a180c42912a507ce3728a3c81370384198828b1a320af4180845d08d238ec15583fd1aee026c0f94a3d9b82059230ec06d15050b3e1678c8e86af356c0b2416d894a0fc20a1c1070c9e0d5c0b681430c3a0512233c0df08cd250e6a48099208d12b625686111286361a50ec3dd1da126e60958fde936712a40a549b1829a12d24cac0cd1b2a35aa4bdc06d1249255e007803f1c490ed61da89569017024c08581251db10b46260880a82a30b440a849618dce1dcc6da480b8996160a017c02f1015256610c86e288973144599844b18b5255e66a8ac307663332087c6050c6d0396072810e92ab041c5c6494d87020e0c6f54923809e2b6a383c0150e0d024620480908dc7022c371492184561ca224fc61b093d107602b841c8e0b004401180da8dcf13fc85943658e0a0d94614437386e62fdc55681b118e909fe13f86e715591c7e104871e923f2c241038afa923b01b453c46e78dce31ca1cac395172d1dbe11f8cc88e3f4394360871e8c5b014c3b743c78c5a43d41e3807e8e0b0d943828bf68d7f185435f8e148ce7157428c86730b4d242611e8239216123d66268cb3041230023d7c2fb21191d5e3ab87af1962065460648839822082462c43b59106333c1da8ac091070ebc1d88ac48f271e4c66f4823951a2b1c1048aa685430a845ff82a3165d0a8615082ad1675207e06180da8fb3186424c8e6e8f5f1ebc3ab473f8e7e335a3e5cc4f180e082466447af83460664600475b8eb62d22397c72f18751e4e606820918a91d6e3ad8199034a2a323becaf904122bea3adcc0d158a065c61c475798722fa40d78c308e7f314c1048c0a8e5f2fa41048c248dbf13f436f4721823615742ba4705832e2ab2373c0b115f91b7e2d2802102be093427246cb8c0a18e2363c0e113e50ca6266851906511a6e06f89f28d3340f44614679824a11bc47585f104ed17b669f8cbe829334fc0a44575a02a09da278c70309e109fe13f8ac3016629921cac39515dd14fe25b852b824a3f7a28ecf5103d512ee30c82f8851f02b402c828e895f11cc24c8678893f148c739440f81be01b46d5405980b202b21fcc0b517850f9e5228a3d089628321f2cd651d4d0e560578a7886f70b940b243758416337a090c055006e04821b9c373151a06dc6064373835606a4562436596da06a40c98a9a86470fdc18bc3ad08750bde286851118710b4e1628a6c85930eb41ca427f816a02bc582427b8a2223d478b42778236128a0fec15f1a6e42120f8c4f5006a065c02683b121123c0a0e5c3b50c8d05f61e7807e800300040be403b807601540df8076836b01540e580f0833b13a42878a8f0e961d3418586c302fa000468641819afe3e220a8c2d308f9048687a807b078a0dca078c0371e6902fe0218f9e812f16ac786408384061602040c9590ada2792014c5010e5d007e2bd90e11b25001600f802903021bf403f8acd000a02fc63e80970102020c3d98dcd021a01fc5668ee1007e04b40a88f7315b9025e0d481b3036e305465b8db919c5020e6748c7d05f602040418096817f02fc2ec84b2817f001437e807f159a0bec67480f1024230f411d8239047a08c45858ceb18ba012c042854f02ae07d436c86db0bda06746ab86e719a62e6c676837d005e415c34b844b017e010406d8b4a833b16a460a8dd909de08242ee83750aea33741f38cd28243065c0d28c150f7e338a078c08101e231741048c151ace355c67190990ae62472078c5a9046208d411b8c3d161633ac288854f1e1224e436883f90e8633742ee8ce309c614aa002cfed0dfa01fc56682fb04fa07dc63e8c5d01e200140d487b31829001610180050d8202d466e822b0ba230546628ce2800b0c2c6b28ea103de07c458580050976154c0be8bd719d503c662e8c7d04061bf403f8acd0b520bec674822f061e15440498d690dae1b6c6b28cd30e0617b436f84ed0fea15d466e843704f601fc5668a49015e09dc5858bcd029a049409080ad16963f7c02e805920ae11f41c380f101e6182c7b48924830306047b78287190631f20c0c10d1492060463e81b51b1a06741d684b721c2363c0fe8ce30a0612ba0fec203021a29247d98d8f19a613fc28187ca833b06d463e807f159a07f40d4819d036e305461e8ce30a0636220fec1b500fe04345248d8d21c23ecc6c78ce319a613fc84c8ced08aa24842258b4b024a2f320dacc7d03ee317452e820305f633a4117830f012a1b5c34a8703036a420471384b303fa09fc5668fa500ee0f3c58580550eb6338a13fc1f718fa09ee0db8b6719c507f6699908f03fa094c2b5891883fb09d419d86431996367c1a68164836b01fc6b48acd19a61fd466e81b5033a06dc61e8ce30a2e37c20dac07f159a0f940578b0b081e33ac2d789228303) (ReplayFast.packedGroup 6 0x8b434480711b16100440b814d096a15f40a68221177229dc5ca85af015e2eec12b8aec8afb053408380a70d8e08cc11f8cbf08ea11ec2be8d74902f04a40388d8b102e0cac053826d0d1210042c08b95046635d240bcd8b08020cbc03888171352232479d86b71b2a3a044e948178252205a40cc6f7122d205e6c58071065a04ac1168227177215ac10889a116422ed418247ff99fe3e8a200cd8b00e21a24200810720fe11d423d87ff065615f4053814d20491ffe2008107029a362c03884630ffe20ec473871c8fff041c23190bf029a1f8e37b87e30ffe203447347ff8dca1fbc47347e3934a1b944c24401825210023eec83313a90a2e1458f2d13111006200832b1b1601c4344858106564094053457d96e238c42be44019b16100435ec221065910062008d8b00e21af2367c4411e991af625a832b0d8e029a200c7dd1b1601c420089a911922ecc19e898914ee01b43678da11395100635e8bb28273041420081388d7b0cb414586190d791f863f088c11c6e230a3f0c6f91c6e40f235ec4410fc2230471b88c31db61af445f47e1868229dc5ca806d015e267c5768edb11da024c05647dd9b1601c438e86fb17651c7637b89dc8df70d0c37bcfc90cd50d0e462834113490a2e1a1828a8d8f107c1368c668c3b3b246ac428b9c9e228a135c56d04d640dc09984891f89050e6f08371019a1bcc22b83850fb501c630e832b0d0a050c038828b06c70bb47fb86f30a62365422689bf1d02052a145c61d06561a2437b814d0d0a12d420f8107028601c46fa8dc1051618c484682ed1f5a0bb44cb8d61136d0a2e0a68455190a0e14176828b0ad61f6c3798ff685170bb414b80cd06c6265c4db827505162e9c5c9827905f1187634486f70d0a050c038814d06c60cb46d485810fba1b1c30e83ad1db6051c37d905b0ef61cc422646fb93fe0bb437d871d1fc918762b5861d0c0611346f98f608c3b18744f646c782961b1c4cb47dd829a26e41d68e4d028e0bb43e785fb025643a422a47db8e2e365469147cf9fca372480946f782521bda3e6c7cd085e1f3a37bc685096a107c0a180710dee1f3617687cf0ad63fdc37987170a6236542268f611a463f3c3e647cf91b6307c4db47cd91c6307c4df46f78d0a050c0388689065616043708965028e1ba62b5861c8dc30cac2c0826b0ada0cac1b182ed173e2ee414381cd0c622d945ef82b30cb704ac59441438cb6050c03886890137053434289fb096a25c4176841f065627046e0816501c241d437886f50c3e1ba407e877f013611645008edb13dd196e0a180710d121a141b6c8e512e2307c19589c082870d8c101832d00e21a2432d81650dc205340a1887910ee03844f9836d14051b86344865b02ca01c4171868513f623940708ff08cb704a434480710406196c2b98581150615cc344868500d604ac7d182f51265196e34289fa81f70cec525407180e20cac34480fb0cab0534321905d0caa36a43e687cf0cd60d4c473893c8cab053432d8655004209d482e8da90c8619ac17683710dee1d8c3ac87ff06da266232acda91db619541978ec08cb736a473e436d86a6239a07dc0710d1203ec32d80818656020419d836d0dc2226449b88968dc309d432182ed06e21bcc37b8d950ec61b8446a87598b1a10a432c436d8656020419d82750c860db417683710e4f1bcc6ca88970e1b15ac17f436d84ea19ac17683710de61bd46ca877f20261b842fd814b190a033409380f51db63ca2040c2750c860db447b86f10de61bd42c68d491b6636543bf8e2908da1174040870d113219ac393470d8c862c5c24490410fba1f6c3ac408184ea0db43788db31c52117423686f50efe1bcc6ca864301021f84335870d1ec2225a3f0c27520b61c9e809870d8bf60bb407c8dab0e4e03340358c85111229fc467408184ea0db43788db31c5211a422e846d0dea1c343798d951a92190c47b8587026e2c5c04c84891a5e414c2b585ad0b563604040465b86561a2432188170cb60cec44e82ed04d21f841b8465b8c86196c44e90190fc31bcc6ca86e111b1196e32d82690fc61f84525465b8c8642dc1b685870de21bcc37a8d491b6636543bf8e29162e11b422e8489026e414c32d80991a5e2064207895c90331b8404082ed08b1205e32188170676206240bc643102e206646e889d1b5a236240bc7ed1a9236cc7148b1708da122409b809f10d2219c3ac40fb80e21a241958e7d20ba03ec0948edb0b02195419d88a5114e3ae430e465584ea4174321836d14d2205a07dd05d04ea03ec19d88a9111e163421482ed1fca3ddc32c40fba0ba190c1b688f70de21bcc2c68d491b2a22a449d8ded09124102038c0fb117601c46e0814d1db6195419a827520ee09d419a86431d86205e4c582ed1b3a11b439346558caa0cbc05581448cab09d4542897716d626aa038cdc100e1162626584cd0ca901c603883350b12205c6c34589866a162476189908b1309d4321858880e301c42eb481785c6370a2ebc977126e25e207dc8bb06c60cb409488171db6175c52383350c860bb41b58d9d0de61bd4236845d1b2a1dfc07d8e811e51175e40c88b3116a09d4036856b14ea175c54148198676190c1768da70c02375437886f3091211946ca90530cb6088411385af1ce1205e40b8a47066a0bb41b586f10de636cc6ca88571d02)) (q (ReplayFast.packedGroup 6 0x1a6404c90e71a6a1db2111c0a301be0204345807100ca274c32181f313421be41b141f38d16020409580fd0d1201c4086832b1bea029c3a98cff04da04a45b28b9f050e07645dc82ad0cb504ae05180df0d120204345807100ca277c4e884a90256269c6aa8f5708ba1aa43b8906682571a24345812b096a107c04089d10952277c32180a300e20cac0538cff100e11841dc8e3e82570204344868b13a212a44ef8643014601c407e8781088204740938d6b08ae32143b8877b070a18c43128f5719f21c6c02b89a702ca01dc195834d014e351467f831105b60fca07ec0a3025e1a24040868b00e2100415283010ad603f419580a702520db40f940fd9f921c7432e87710ef63d5c398844d1349028e34280fd00e21e0422080810d16088c095879d0f3623044648e3711860b6445886e51146186402b80791bfe028c3b642d981021a2c07e822302562324460821105fe1de43b1877b0e3638dc461842f00e21e0419580a7025209b43378f4f1db60f6c2c380791c8e1072095c071029a0fec25a83cb0255088e345868901fa020403889df118e2744321814d07f612a425a8edb083e0f2c1e289d708aa0f742fd86251da2353c6a080a70ee203ac1958db3045237940b240fd8d0a1a24040868b00e20cb4152814d07f612d476d841f0602088c07e80a706561bda07ec0fd05b22762180c30113bd100625389b287733b6c4eb436d9db638fa1b1cf3b020a3d5c6aa86b70d5211743758e84865b205c46440a3814634d20a1c56b1ed90206342808081371e0402b807881031a24040868b0136050c19682030f9a0db20a1c07100ca0204344809b065604a425a841f06c61b840a3889f12ca0bb429482750906037c7d4814312dd0d8e24789708137026c1dc8071029a0fec25a83cb010204ac1b1409b8d160ee419682030d12020404d43b981021a240a6807107f60eb41958147096a107c2c082691e5e05341958edb00421a2c0388f6d050e01d41a990930c390b663018a1c81031004040864300e201942be864300e2019429886431b3e019445088330772186445c832f16a6015c3c0818305ea01e416c80e70be629fa2bec335077110063218071029a0fec6f78edb010201946cf8a3d07720cbc19a90bf0bad0206038806508021a24321857d0a620cac44e808120ba223a2bec07100ca04a425a841f091d14c619d83b985da0ee2247c2ed04d20d5c7b544858b463b72200c32b00e205341fd8def0ca904ae095845680af014c02b8d4087f70fec00d8a5e87f7297c383800b003201442f643b99bce0dac4c98d9c85d32604174891286af1a9c05e430587823502111c9dd0c86088a152c9d31066052a151c57d139508a64d489a11e42432c4d1422393ba052c29889d480e304a403841f381fa23244ec89dd013e10a482d866b091e1dc207ec0fd08521f72038c68503e6088c344807105ca0d5a038c0711b16088c0f986270d12356c19584b5083e041c231830d090a3f24116870d0ee21dec6d987111c1e38a4334845d08d2161c17786f71ba6261413c8df505463b6c11442a392fe01b41dc85250d4108b61728980845310042c686c68447362c0f980710d12189c195822313a2231c4d384a90d0a277c7ab83050ee20a946a742238d0a189c6c581f300e20fec76d807103e60b846c5832b0b0a186411689cb13a61c74036856b182e0bbc541862f123608a411181ea845b01c40f98d8b065608b4108856b01be26844e18f5705460c12116c1f3045a17022c2c32b05160d84116865917a10fee170832b0d7a0fec2c287e1042215ac09a89cc8d7b3f244e988c913522764254810508c1161611685848cb308442b589d31342387c4c046279b161a2403881f30b02029c67f85c185c216160958fa28afb1ed44bf45318b1a1cdc3864485865e1f8a151c06d09061aa415180f687f73f2440c86fb0cd21e246b183fb11861ccc4d143fb8dee23143ca89a481fb190c2b688190cb21d7c3b080fd1b663654332905308d2121425383fb13a910061728982861b0b944c44221813e228a0f9c685080205340388d8b0d1208844ef8837107207cc195812b1066276c754830d126907ce20080711b161a2411089df03e6269a200c4010d1208840388d8b0252161409589df0656029c1808c850c621ffa200cd8b0d7a01c46c582210d1204ac09484010c62321437b89da880320d45d9836114ee01ac03689191b422722180c83313b508863448d8b0afa053425a841f080218d4318807102561614642853104ca0884053832d1d9e0264055856d0602277430186268a6305342c285310656029c136856d173d14c6083832d08c6024c04a8227029a370417c8ee503ca187412885ec860320642e0875f0ec20c04298844d13a920662c687dc8d8f19a43c18d950e1a26843728980828b091412381448c4f03545a7457d8802362c31a863100e215f41958129025608b41108227190a1b1c17a862710ee2062363c36105162f445cc85bb0d8d21de53a8b9d03622d5242bc8811e3a241a313c26504e62204483891b1f920d0439986271e951b1e2dc8cee8afb10046c586890c6201c4053826d0252161436382f50af91b1e09485850256029c136856d05f22e7c0e686c6902f20cc46246c796ca2f7c1598b288afb15b41438b9e88031a240388d8b0802205c0a684b50afa) (ReplayFast.packedGroup 6 0x534404807102c239d2071c8091b1620ec038816101c620941b0817681c720243d880e31b1620ec171807104ca057c011810d14ce3cfc24e823f06ce1bc46a4813701fa027c4268d2d10d50b666c5822f00e2024c6e087b105b21b8441242d9907609940828dc6845f01c46c5815f02c20cbc18e822f107620940bb8333101242fc3d8422f82be0584038832f063a362c117880d067e0d043f78dc10f3508be0af816100e20cbc18e833b06720cd43cb8dc10fd5024e049815f02b601c405d80ef024a383426d84d7099223ac3188029096610e42bd41638c1208ba049c15f02b601c405d816309ae13242bd80931a7908be3828e0c812701c40ad81610125058e038815b02be02ec0a1812501dd050e0ad8161054103be26b84c9096e2b7c25a40bb845e349c0534093824a3f0a03cc093014d00967ae80a6804301c40a68ec680371bd43bf86f11b6635246f68e1d1bb9004e00990c90041004e0108025003602ec0108013020e053418f8462802701e41bf802100263fac6c584d5098e03bc415806d08621a44417857b0ad62a0c2588ae281df01e400980ef212904ae3218f4a81df0dfc0108feb00e21354263827501de25346df82430af62ab40368143085e20fa077c27506fe00847f584d5098e107c07784b10af604ac0a18a8302c60cec2b58862828701b43e1883f04f2050a0b1c02107060e0453a868b14f6026450a412b8f421ba43d240ef84ea133c26380ef0f4201b455a82790a9a41643c740ef84ea037c077834901320bb40b18851067628b2077c2750b0e03bc85b885081df161c17680df04ea354c22c88630d5e1d8c54e40bb8c2a36f43428f5b029a0a9407740798026362c41c802110c20dfc7f5884900da137426380bb00f221e430a84d90d0a04ac3a840bb804221841bf8feb091a212203cc37f10e6115416c84a90bf602ec35540138042004c00d807700f210cc2a5848a860f03545ea42d986fe115c0668bd4857b29740534227842a089c18e414785ea051a151c15502b20af214bc0e11d05051e2fc82d882670d343118d98814f25440a380a70676190c1768da70cd618046ea86f3026612244ca4147814e051c15182970d121bf471f4297828e053414b80a68547053403882a30d121bf444a806d15990a8e0a68297913a0bb43938ff6828f051c1d680a70c8601c414b812d0936041c6cf891d060e223a14bc147075a029c3218071052e367c50c891d111e2d3430c8774852f051c1d683fb00e22472053c0a7052e252c1518dcb08ce0b9c13a8f7312822c9c4b842a3814e01c444f832b028e0eb403683fb14f10a5e05387e70fd201c40868297113e0cac806812c852f029c34d813305da037c14b895f0d3a11644b5877f0dea3fdc8648970852f0434053896514e6029c4b886cf1f5210bc1b140a78d0a362c0538dbd029a0a5c09990c705da403c75e8890852f12cc20f86151b1636f40a680a7184e431c176835d0f2204ac4488071111e361414b82a286bb362c05380df1b961f4c3e88593065e0dac37886f507fe1dfc4a384591ffe2512195c14d113d04ce099896d0df638b421b89668267254437c889b06ba25bc32182751b6224f44cd894901be0cec80d88f702661bcc2448d95069a19742d6832a8df71be444d895106ba25bc539895b1422052a37cc951029a34f44b6835d04ea051c4b789cf1ab624f21aec95100e2431c4a486f9113605340838147025a0d7424180cd13e224f237cd0c712921f7c6e582e105ce2f9c342812b12791b1e13286c70d951bde1e0847c8dc30d3481645b195c2065c622446188c2321c64885ad1925118623085b70b62325a230c46119111b2e54f85b50b763412363c5b30b7a340a247c48f16411af642d8c648b7f108c1f9858d0ebe16fa353c6050bf11a665c18f3a8d17352c823466f81be3a1a32dc095024a3eda32cc0951fa9023e047883c887f3d5c3b8870c81a7180c06a843e819f034c06786928cab16dc63a462791ae18f2245c38106fe0f42196c32d0c0e122a30ec72b1425185e21c807e8b833af447142ab9a260aaa2c2c5c10b0a42747a045d787420e9421d45c18b0a2a5c0c98aa48b0b2ad484e8bfc8b0301ac84f457d980e0a9c64f45318aaa169a294cb810d01123e1578b1888c316ac645441d8c2e382a200c63121350fce2118b1a839716c40e54121838e04820cec19903390ee601e903886db11cc65a436380e231b21adc0711d310d1e0cb871e812f138c04b410f8c26043a196c6130d950cae0388a9481932cf4064431180e23d7a180c197101d0b6e0388cc085b337ec31d40a18156008405041ff8ca607fa095c12b00420a962d28fcc85474234642428b86660d1a093cb6906e101c60388126850f06645524223983e23520f9c2ed06761d22098c39d1cc21f5c392846d0f0e38a2097c06d162104ae1ad8592824f04a425b411d8d3a36943ea40fd81be0cdc39d40a3915e0a2a040c273219901c6342812b0d161a2403880fd0f02028c06f8081044612a42b5842f03e63f2432e87710ef61ac408e81271db63edc03c80cd00ae284c30c82a2824f3f2409786bd1eae08a208ec223095204ac2b5868b010207cc7e4865d0ef61c6c3b88d49085e028c03880fd0f02037c097811d024e118c85a8457190a0e141e086310c4a0fac6a0849107ba37b4098832f0516))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1470a46e9900a0dba249c0df06760dbc59686f10dea124c6d9877f1952199a2fec19f1ea9051e873814682ef130c0bb459f88623942268c04112ad103e241840e8983134426044ad81da1caa14bc481052d05c64058170895717dc41c446d82ba205a16fc15f05bd0c86020892085270d348168367064207fc149832a884305842f9832a82730d0409c4403812a1ba21e3c1df078d0e762109046871b0cd432482ed01aa3752098c6890dfa01c43f6806d1cd21a2437e87ed071a2d5c201833b026212a48648b270ffa20042fe438d8d121bf43f690c9218601c42cf838d11520ce41738e0f01c22c7c3c2438d80e21a2486186fd0b3e1fb4241806d095609f420184a91c5a107c321839d095a151c00d883f05c20e342c385e10ace11b432f8e630cad11b6241806d0ee21dec3bb8db30d621c443b28d8701ea2b941c280cd08ae22aa1c6c39d07ba0e34865846d15cd20fe37e801b0a8e09f431f8893065a189c0b4851c895b01fc41f8a07095a21f2201c6890dfa1fb4864807108061a2437e90c300e212ac13e8843164e4174453484380fe20fc4424403867601b45ab840313222c9473444038906037c08e839d013e182c20144ab84d231f414084aa908313240ad84d70b06349a3f6d0c300e21a248648e2d0fda41742cf88a48fdb0cec20f87df1c361fb23efc33b13c2210442187de907f09bc6eb46bb80363ac42f644c1899a130414086ba9077018c01348398636158a417ca43041628ba3efc4a90bfb190c2fe87df1b4d20ae5638aad04162a32412c911085a244a40cc4f70b0507d62a9808503e9205e043805b004d045608a8324901f138c7774513940a128a16fc51305bd202e0e990f69013101c2af480783f6096a03ec3ad00f91ffe1b486808fdf069c55847e797f61f9c0d88bf48fd70b14161825a8fc31f8412f47e991123af443f47e7836e2fea0a7c59d029d1f8e2bc8e9309b51f86165825c8fbf1bc43798d491b6636546d18b168fbb363428085828fab0dfc64247d38ab6160a365c0cb004d1b1e06c844107f617b402e869a88c3118436385b90d951f4630d8d408f9b180c4ea473b8e760082075c14d004203ac65f80d701b2021c6a0805d004d19b617789188407080c6db4227840619b2053c227014d196632c80a68cb7196c053432d865a029a3e1ce2b014d0b4610182d08e53080c39446cf84061b3a374c6e9014d1f061018f488dc7080c37147b784062ada0fec20303f91d4e10187528cbf197c05341138226029a3d8cb67014d1ea64fc80a68f4b080c5cd4171840605c23d1c2031905136e26d80a68f43080c5be41178406045a3cfc20315751e761018f1e82eb080c0ba4797840635c23cacc81014d1e4610190848f1f080c759478984063e423bcc2031e6d1dd61018d66831b0634053477384063ad23b6c2031cfd1d9e1018a0a8ea334c4053422b8456029a10fc21f014d1d261018d6e842b0854053421d843a029a112c225014d086610c80a6812b0254053420f841e029a0fdc1fb014d07e60fc80a682df080c0b745778aee029a142c285014d09f613e80a68b07080c2c14201840608020b4c169014d15e62bc80a68e770d4c1ff40a1814217b239bd003014d1cae1a68fa08e4f323459b82b317f108164c38a2f040a2882392c02101451c7e61b8abf1986331c0918cc888973d4c225820717a633421f2c30b07c91c7666b8c0b041631ca383cbc716b6082c5cb4705849207242f042df8ac20caa0a3c61907120b7a009c013028d04ce00981328cb3004c32c432d80260cb237dc0131f151be60098fd88dd3004c405449f8026127a370c01312c107f600981fc8d37004c4ce45ed802617b20a4c0130291198e00989f68cbf004c6f4461b80261dca300c0131a51164e0098d1a89cb004c2c944df80262fb226ec0132181136e0098b7289ab004c33144cf80261392263c0130f6d123e0098d3e891b004c817448b802640fa215c0130855118e00990728803004c6cd43ff802631aa1fdc0131ec50e26009876c8707004c6fd43818026197a08ac01302290446009811086ff004c3b343758026186a1b4c0131ad9042e009810a86cf004c69b435d802634721a4c0131a710cae00984de804f004c013431f9a9a2ebc7518c68860b06c45ac42e3981a0dd463a41f783ee029a16cc2ef1ba509e613c82d9055a0e2216ccbbd05662d6213cc48f165508be0098d3f1a2905de26988ea82c7115c1828fb6828715cc2b689b4826b288c25140e39c2e028200dc01b0d0a01c40ad81612136008e09284b68037362c00d8093045e008c071807102b605840bb8279026a426c31881431f8504d66c580e300e23cfc13c8163093a13240668453026a19e469e41358f3620dc09a883100e240b41a68241047e1fbc69782e51472120c414427980e2056c0b08e0d024a3a7a0b1c4db0992058a0bbc79b101a20b406f8d5508ba11a433787d700ca01ac03688310f822a4441440e39b16038c09bc07106a640b2071c80d1b161b946e087ee8037024c117802301c6006c09b87ad05da09941b486f31b2a1c343d141378d121bf43cf8d3d0f46123429587a88037008c117807101260994176815b02c20dbc00d80cd194a10047e140fd84f2029a071c021019a0bb47084023845e01c4049815f00460b64071810701fa20941a98a6681fb) (q (ReplayFast.packedGroup 6 0x5ac2f48437200e34f4394814d024a112c36f82690cfe31d236fc9d5138e1a74462444b8896411236ac5470c4e141c73544c780f20fec263427984f2209a35fc1d117591a160af88408d0728d449f8a330b5628da33fcc2915fa203c63b4677810e0a3a32ac6770b76195233bccd50b7231ca331c1851e6207a22dec5b70b7a31da327cd47025a0314530464b8c96339a326c2b3181d192e609820b18f519163028c848baf31fc2eb85b90b5e33ca2ebc5d719e1137659e84dc868f2de454385ab068e2d9231fc0d71909185604a822e8c032af45558a8a8bb707642b445d78b6633da2dfcf1b10fd08062ed81db0c89005e00a80171f2608021acc359100d0b7e1a88e590bf20b7c7d842c385863c2a2d0c6430ad616fa2cdc01b004e29b430c84ac8b03022c3b3879104ed05be16281bd02dd15a613e86448a87006c30286070fa20ea4195453b949a29442d58a4e8a2b056c0af80ba89cb3fe425144dd8956128a26cc6590605135600580d9098d133e37d8f8d004d131e0968ed702150fd630c80ed07ea3ee46a044bb9e6201da257cadd02620da6035897a84fb0da413e448b8df6310a228c1070c01101e020872885070b0c1628262850336342ba427d8d1202f4140827d0f823804861807105061bf471685d9086e3bfc203877d10462b74098806d19f5101e71685dd04fa1bf405e82810f823804038828304622b3456e81310eb625ea1dbc9cd013e23021c0c9c3084a27121bbc92b085a24921b4c281061209f21a5cce919c6334c61e812315990d1e0d8819915410ce621c904a8653302c2ef8c14856b220c67242a586720cdc44641b994de06e45b1422180fe2b7434841d598422fc40d28a9682b318dc25d863e82532a340948a6e824f37dc0d881991535037666f880319a102f66c580dd03aa006c34284b31b7a02f40938be7070211bc11f83b7080e19dc13b41278c2a1a1406e80bd054a0be40ac837700e2169426a867e817b03740ea801b0d0a1854228834b06520da47788be70a0e02f434282f905c211441a58e2701ba090c0ea85fb091601c48638241046e03f43be87cb024e131c15a8220824f1f3c0b2890306623a2445c40bd81ba0754342812705ea1afc3258ba10179049e00d84dc817b1a1406e801b0916185417082f50d7e191404a86590fb22e041cd834b01ba08dc34289091c4e12cc121858708a2107c1328071017a12bc62e812716162b3460a8347187912be25788810b022312257ce3501be360c4ea40bd8d0a122c5698e27095e02f44e889d7118e2e444d340bd8d0a2b4c22884b3083e389c06e8265091601ac05e86a30efe0c1c4fe88e1137a3fcc0a5434b88a21a1406e81d500e21cac325860920be41545f386150cfe08cc267834a844308844c142b591de0ad446244c7934a3a244b944518d0a12cc06e801b0c2a309c263867f0cc6114411f83b6898f075400d84c688a31a1424580dd03aa13640e186330966185422844d985f216847e6436986d21afa26ac233099f42f407e42a185423f0a0acc1cd02b112be496891902eb24a44868ff3111503760388685003607541bb8175099e131c05d808b1b1609346028381115a1e44319809501ba09240c887450fb20be206ec6150d0a18f4267837700e205d405d808b096636f46c581d509160ca47ce824d180a22b43c88125012a389c2d282490876037426a82f5095d135617082f90fd21f641ea839b09aa04146e589150f32244a26acd831215037606e8b810756079406f87e8899f36f40ba86850c2a41f47e68125095f07548468685093f01c484d44518bae148a1dbc72b093a006c24586850c2a2f9c31e84d50cc6145485241758d0a12cc0ea801b0916185428381750c7a0edc39586630c9619345d081bd0bae127a1dbc5a503aa1a1428383b71b7a006c27286770e4105d60ea85071b7a1a14259801b091605d429d854b0cc63b5421d84070cf105d60ea85070d0a006c1bb8071174205d43d884cd0dbe198a1dbc1d514561a14257837700e202ec24c824d18090dde342848b08a10a2e6388aad18ea200c61441d59cb61b5400d848b0d0a01c4145837703aa14ec2a184cf0cc609341db44638ac2155405d43b788a202ea1bbc6850916118c25983770696396a1bbd0b10b4a10ea145c4631cb61b54342807103b60a2c6de807f06ee15a2145c6d51cb6076c342846300e21afc327807f05162b34036906a8517118c14586850966122c26c843a8517396c13282e105161a1472d86d503b6118c03f8071076d118e36a801b0d0a118c35f848b0daa150429c801b0d0a133c331824d0a9611440388863017514fe51d8a21054e2832245c6850966006c24586d50d063f4430a90630b3623c41a5864b0502178429f905490c70a3471086d490c30144013485b893618b40854851839a35e2275c37d006600bc27586fe9093110460d484383821dd241fc079004d20ee41d826f04e6276a41dc91704ea24c241cc44701b505660e8863c82ab05540ab8159184509e60948278902f06e4544480b8c5a01da402c47508e2111c41d477d8efa2c223a7c3ff00411ace2ad85030b05007600e800f0e1105be359816f001e1d3a3fec7fd1b9920061c48de3004d1ff67468ba4898313041b346838d061854716848b0c791fb60968591807e1e222b8c56b0a9e15c47b885908e57) (ReplayFast.packedGroup 6 0x101c584407b80e200ec00b80d1039e07440dd8ac719be30ec17b807b1e2e1b443a180dd19a2139c0b640dd95d2005a068cd8b006a005a03dc21d002d00ee00b803b032235e201dc0710322005c63b803b158e06dc3f48cdf042a1ec201dc071002e010463b81910b0e00ec61d819f19be210425d403d9c42005a01ac5690439005e0388c0f006a00f400b807b158e01440388191148603c466f8199035e034461d407b80e206a40cb81ca802f01c401a803d00f602ec00b8ac70dc6014463b8c0f0772334427a81670d921d0c3cc83ad079e3c3c66f401780e2064c61d87e7006a01ec05d803d181e290c06e8125168e0a9c6518017038602ac0ce8580838701c405d8a431dfe102413b831b0b01005e0548017033b0c6c0b8419380e200d403d824701750376038807b18ee00f460790310eaa037203dc071181e01ec563803d006a054c11d8235047e30ec62b85111e2e154c04386cd0d8603740908cd106fa13d439c85eb0036362c0c98bef0ad232cc0f38f23055a13e45a3803f069e1a3c6a383890c460a4a0c9c071181e01ec5638035047630ec78b86cd0d8600f406e81210da21d0c2888ce900e233446c5820119be13a40b6c3b30a5d0486021872880f701c401a816d00e2362c01e8035181e433c0ec85db168e00c411d82351876315c1f2817d0d82386466f403d80e200d4607858719ae048456380510386064c0ce8d8b219e07640f685db168e337c68b803109d2143470c86c90e8614b41d683af00f600f4668419d80e200d40908ac703862c743ec8071006a335c0908ac7038631dc2da81c5181e337c01b80871c8e0eb4384819c838b077c58e419380e2303c0e28c770176064c3e741c580e2303c0f68cdf033207120f6c071148600dc1e341cb98ee071611d8c3a838701c401a8121158e05b66598071181e3c8c156801b168e031428d412180e200d460781c518ee04840e1823b02da30ec65985110396138427a84f319a2339c79182ad0be62d1c347834f08a63a3a0e5c0711dfa0ae43b741c380e2335c2c38cdf1a2e13a443a416d80e204840e28c77006a303c11d8c3b02da08d462b416d80e2065c1f286c11dee13cc3198ce6824301c40e28c77024201c40b68cb303b6218a090c071038a31dc6078cd719be13a46c58569039630ec0e18cb3055a04820e2c071036b02d466b416d80e203cc090cb47024a2f1a06ec071198a059c66f8ed519a103460908cb2806b01c401a8c77161202fc0598cd6817f107c1b1403580e22c246078a43017e2b1c01b80d1041e315c55786d70d8a1a5406e8cd7038a05b461d81b51efe048466f83cb196613a466881af006a34320e2c07103220714430416d80e23c240cc817d19bd037603880bf158e03441078c5716122abc36d86ef1dd2337c36b8695181e33a46808071161230ec7848195103503460388587017e2b1c6c58b09181e15a40688191038a077468b8c3b1246337a068c071017e2b1c5848c0f02a61de42b485db19be06440e28cb309d2143461d8f090d9a35ec371801d0f82315c1dc855303ea334417d837d0e7217ac14e8f22817f01940388b09181e2b1c016804b02a602c466b8bc7024a2d1c05f820f18ae021455786d70db21b143818cc519be3b54668837d09ea059c34b806f01a20e2a05fc0711b162f1c0928b47181e15a405f807103b605b205fc071181e2c245638d8b01622f1c2b480bf024a2d1c06e81c302db0ab465940dd80e2303c62b81911612161c61d81e71e121b34153864d1af6328c67381f505061eba05fc071032204945a3811b04ca290c0f680bf0b02083466886dd04621c6c61d8f09054e0ab43668ca319661c0418d81db0946337c06e83db02da00ba431cd8b0ad121867848c3a90831dd410a481b8c6a32ca407cce700e219340928b46900f13e421047e980e206dc0d48cdf0eea303a3f3c071178d1f660e38c3a8f9f091c61d479f80e2180c66d479980a2297a3c8c0711b9908160388445040a057c2ad832a8ee701c43b98791040a1e7c2ab85591f691e462ad879e8f173b7c63e476784ee11aa395c07114911c1e0388cdc8e0b01c448f8afc8dfb01c45e2400d80e20032235c07108d51b7e0388ba48dab01c440d467f80e22f32300c071217917e603887068acb1f9c3004305976e0c1453b451b806e021c43044d989b2342468385af1929140e6bf861b1dba0caa1bfc51b06fd13666858c990b5616e464d444b8cb22e0219cc08306c5089e00d84d884072d045988b4502462d1a0fec0430f1105c6045856504ed004e30c801282d709f40a0c50302d61a246c580710f12022c01f8171098a133422284d3044e07f4101844b02820ce425788270bf20be2257c5f30f150ce634485e10e4234f20b8c5030f12010c01b833902d602f46c5807102e2112c257882a89a318647f741718a0605c422486890ab6415426885828a0705c4224816b00e202ec11390550a0505c634481710cfe1bf4014467f82e2089c0b586890a06415454c84b68a07007428181251a79140e3448071194a3e0c2e88e2c89a33bc430c807109a21e220b8c16b00e202ec3c4803f008605ac225845702e1112e03880bb0d12151c6c88705086f1b8c0f2417180e202ec371882b0672415a0b5c3090d1205c457483390ea616a46c580710322151c36a82e1039a06f46b987970a06))) (q (q (ReplayFast.packedGroup 6 0xe8475f808f03ca2d343c08162811f006c77182170216009c047825c81a309f42a385e11de218dc00d84990be2155c82a832b0a0603440c383a114be07943a9822a82f304341a4401f9b1623ec3c7816504ea02f448287b911fe15ac866842f06722404232858710f221f40bc833b11f20b647ff84331a5e395404c849d07be1a2c0128065047e007c7b242d99b161e3c0b288fb11fe1ee4217856b067209d405e8905219a240443c887d11fa01b416c849290f301e40a680ab012a17b2232cd8b11f61e3c0b28275017a24143dc8a9d0ebe36cc232904f10fa0cbc3a7478f9b1623ec09880bd1209055e6c582f8819f03cc1f281250b7d012e05d8041002e0c6c0428157075e012c04c8395024a16fc43c80cf0dae1e3c792489181be116236ac7730da9223e03d872b8392070e0e186c28dbb1cac25141ed83da005a1dac7b3001907b60f685ab0db901c603883b48cab01c432a420380e2080a257c071095d0b7e03882de8d0b01c434244c780e2131a327c0710c9d135603884d4869701c41a5464b80e2192a28ac0710a29049e03881268a7f01c429f475b80e21d6a145c0710515139603884e4865301c4194446380e2118a3abc0710ead20be038882e904701c4411429380e20a4a15ac0710569222603888f484ff01c413f482b80e220aa3c9c0710f251cfe038873e8fdb01c43f6411580e204523e5c0710f951c7e038871e8b1701c42c5471d80e21c72089c07102250b8e03882e2826701c4099485980e2216235ec0710d79220e0388fb08f8701c43e141ff80e207fa1b9c07106e50e56038839490f301c47a943f980e20fe243bc07116450f9e03883e68f6301c43d847a980e21ea243ac0711af921ce0388a6690d701c4634404580e2011217ec07105f90bae03882ea90c301c45df485780e242ba215c071085521060388ca4904f01c468b482580e240b2150c07105411df6038877c903701c4530481980e22fba407c0711d95201e0388a6a869301c41a447fd80e22fa23f4c071144d1f9e0388a408fb301c466d47d380e229123e7c071198d1ebe0388cac8f3301c4661478b80e2334a3bcc07115811dbe0388c508edb01c4638475580e22f0239cc07119b11cbe0388c788e0701c456446ef80e2338236ec07119d51b6e0388bc88db301c459746c580e22882361c07118291a5e0388c108d2b01c45f9468f80e2302233fc071180d19360388b5a8c4701c460040bb80e202ea2f7c071141917ae0388b328bb701c45d445bf80e22cd22dec071194116d60388a2e8b4b01c4637458580e228fa2c0c071169515f60388b428a6f01c450c452f80e23182296c071157d146e0388ac489e701c463a44e780e232c2270c07118f512ee0388aca897301c45e5448580e230a2229c07117ed10de0388c72884f01c4605441380e22dd2208c071186110060388a9a87cb01c45cb43cf80e229e21e3c071195d0ee60388bb0875f01c455643a580e22c1a1bbc07115f10c960388324863b01c418e436580e22e121b1c07118a90d160388c5c863f01c462d431b80e2311a189c071154d0bde0388a64857301c4577429d80e23192141c0711571086e0388caa841b01c457e41ed80e2338a0f3c071196d077e0388acc83a301c467641cd80e2329a0e5c071161507260388c7c838b01c466541c38416005a0dfc0710ff906de03880171666081c59a41b580e235420cec8571e0e16fa0c9c071178505fe1d28484825b01c474f400580e20012088cec902ba11b408840f180e215f459f40dd80e20b2c16a82a081a30ea423e805f0a450246038831e8003143c36286950002386203dc0711b9a2b3c06e80d100f639ec6c589590f12161401f80f109fe3294189831b025a171c13080910e5609dc33f416da1860d12096c0711b9a1e24021870707b22094098837681e301c43e98dcc81bb01c46e6855b103103460388dcd048e1b8c3c5407b80e2373406885d1086e01c46e6855b00f6060c2c184c50ed903460388dcd0116156c03d80bf0a6e034412485e70392201c41340d180e237343e986e316a102fe01f870880f701c47558773213500f60388364807701c4096403580e21cba00bc0bf00e2362c01a8c770a2a005c6728a4319ae02cc05a8b09158e2f1c043803704ae332408d814d1c8e2c742ae8ad1049e168c20884130b3a169405d81d719be0f442de8509080220d201acd8b00e21f9c01e8ac7006a32cc09280f3168d00d603887e7006a00ec319880e807701c401e8ac7006a303c3f3803b1876337c0278569003a04945a382b319ce0a9c8768ca2809f258c6624035839a00d201ec07119d201c43f3803b187600f4038821d002e339411b8c57048609045848cc9009e18c4407404f80e2303c6598195057217bc5f782ad1e460bec3478b46807b01c401e8cd7002e339401d8c3b0ad209042ed82430322073c0ee8cc919662c246078cdf0572013c274850f02fe1b443a1807b086214ba03dc07119be13a461d821b196500f625887e6807701c400b823d19c9005e03d807118ee00ec05f8cd7002e02cc068403b80e202fc66b8017043a31dc01d80b3161100ee0388017043a31dc10a8c570aa602fc66b85b5008200ec06e8ac7007a337c2868fa5037e30ec1f290a30e961bbc68f8427097100f600b81d7007903760388017043a31dc05f81b481a3) (ReplayFast.packedGroup 6 0x6fe64280790d8d01166c582f9008905ee1ec8066829f031c061814e82e712c457041719caa019a09cc1710d2102e62c585d500e1019e05e80b902e6019c4f790c311a502e60b981390172307c4d7416b810605ea05cc06702e602e405e89ee817305ac033817300460af44f74067817a05cc0de8067019a02e43ca852b01aa27b205cc173027209d405c81bf131e03841738f67135d019e09c8173017206fc4c7833701c20b9c0de884f109609d41b786e91ece2cb437a806900ce0da44d7810102061dfc34980fd03ee179436b848103de27b432d8b7e817305cc0df898f02720b9c0de884d11a605343a78079012a279c19785ed085e09d404c8ba3017106f62d481bc837f16a405e8173037e26bc4f3856b085e0ce408680171bea1cdc4f6864101a506fe05e8173037e370446941bf983e04e20b9c1c5037e05cc09c821b108a211c07d905d11a236a40b2421b803605cc25b81bf021a00ec066803f038a12d43218139027a19ac5c482ed20ba3754197821b00f2131c11783f51149086e4678da9131904f62b6813d002d06fe0e28173096a06fc21d83f70436211442389ad11a227947ab812b1aaa1dc4307860d0ae20bfa10dc139043622cc46583351d85086e09c827508ce204440980fa837f07140b981390c86086c0df8db11ab625d210dc1390042033432183351c0507160988138837f04e413a89ac82e706fc0b981390262053413a88d0837f06fc09c8131108a211c07d41bf82e609d409c41738272086c19d826102e60d340e28d5309260dbc2c386f10dea35243bf9047013214ac3ae81bf0ea2415a10dc1390436053417683710de6365438688ca84d70bc4035849284c304e482e87f10fe6085c0a688a4843704e4098814d11a2211c4228216838b0bb409c4173829a05cc0e288b302720e3432d88ce838b071409c88131022085e06f833b05da254a0fcc0d505da1ba20e2c99b027105ce09c8131027205cc4d688b30676037c13541738272266c09c88d11bb61bcc6ca8f87119504e60118d8b03f205cc0e288bf013e0e0405e89cb01be272409c821b133d07e66c580bd1396190c86481f9133e362c4e4810d138615ac10b421b9b16270c4e4856b021a190c10bc0d3138e37d400b41f99b16270c86489c9017a272c0e2843f117d04ae3998341025507166c590c31392053425a8829138610ec2b5815910f106fe6c585a504360bd42b441bd8ada05620c0c095107d05ee2b9801682e7362c4e280bd13d604c40b988cd029a10ec25a41739b16271405e87df13d505c625881de82b3020c00b41418b9e17440a0414f908218c4150413d8baa020a06ec0dd05aa0b2c36a40238d12008a047c5810566074203dc13f04b5008e03d80230612008c13e888e8047362c03d801b011e008c32f85770af204f40a786e11d2e18dc23782f902b205c424f86d3212e136c08785f11d620f8c7da41718be61084162818082b301ec011801b0cbe04f41468636829f008c03d814f02b2006c2bc8d7f0be215dc2cc84210b3a11bc14680790abe3ed424f4159804615e40a7846f0aee05642f88d3d219215d20acc0230af2006c0a7813d0cbe01ec26d86090c7a00a46c5801b08ae0be40c5852307520494263414f8036008c32f813d0c6d05063c581df07621c1a09ec0230ba212ca011c07b04fa04f43d481f7028218cc0a7827d00f6006c09e87a9028207ec29a853d0656008c257414f82e62e2c0078858828309f403d808f027a1ea40fd81f703f217842ce824f049202f47d387a9003634f404a880502e104f603d81150966006c03d827d0a7a14d42e487b103f607e430d832b088a04f471390c9051d04f66c584450a8a01ec13e80bd1c4e4324507863905f204f40bd8261059a1eac0058e0515ee210209ecd8b058640a2047c07b011d04566c58158811f185c716407b811e01ec2e384b2811f023c17a807b0a8e09f400d85e9027a02ec124824f011609340f28809006e04543958d8b017a07dc05180bd1a7a049408d84dd01e104f613e8547003601ec2ca859d1a7a05040b48d7f0c360db431b85f10ae90456083814881a3042c365408f80f616642a3827d003639ac04780d1065a04542838626822b078c089c24901750346735854704fa35cc6c880ba811f006c03d85950a8e1b8413e8e8d0a3901ee2a3827d0bc201ec735854700363a340f581e3006e01544a7810b1b6a1b8430985570ab220f482a407b8a8e09f42f0808f04fa006c32f81bf0d6601ea047c54704fa179c2f080bd003618dc77880d1020e04542bb836d02263e9c047814f0946041c8688107003601e4202869b08fa003c09e881a829f151c31b827d0bc23bc406881150aee02f400d81131f4e0db410c810704fa096c0a7809505020442089c35303ee1304089411584fa151c2f085830ab606fa068c27d01a2151c2f086370ee63bc417a80bd06da045408685830fba05da08acd8b01460d840e240d1812a09f42a385e10c6e03440479055099a3bc4836836d0aee0bd42f380bd00363d0c10b81bd030a04540fc802721923afa08acd8b04fa0454051836101e2097c75b840d1dfd085e6c582f504fa02f400d82d9042e096c4aa834906c10b6617a854704fa0794316857705b210d452f42d987563afc779408f84fa151c2f085771de2006c087832b0a0605fc1d4818708f2)) (q (ReplayFast.packedGroup 6 0x114c1598140805f005c05d80d504921cbc2a781fd0eda0df422984ef1056054c045805305c60dcc28680970e961d3425f8701005e17fc325801d0e1200fc2df82a7055a14bc16986bc81ab02ec0fe80d500ce014c2c884530b7e0ab415986bd0c66192a06ac82b090a005c22980bb03fa1db404583ad0e1200fc74a85bf1d8a03542b78a8f024e13ca0a0c64b08a60ab431986bc824f114c159864b0c6602e206ac0d5029500f613f8141002e049c41580bb016a093c22981a90e5e091c2a7803d090a09ec21281f102421db20a0c71d024f2ba424a8070819f0ebc10383128173033c14e40b3817202ca065c0171056081c8038312817309a403880b90ef2432421c90c30f82019c77f839505ee14ac1db8569070e027c1ef40b980e202bc00280030baa005c10580b9080e091c05d40b98e0a401c1bb40b3800a15e403884b1072a101c7738a1680ff07240ef888f015e101c0e54001883e0c44001807f000208ac00b85b909621bf2000c07f03ca00b400b80bb009e00042dc851b049e02bc1d24001875e13cc242804d000101fe136807f03ca00b400b80bb0ade07f4145407f880e12c41ca404f87b21cbc2dc86ee8007000c2ef85d500fe12c42fc864d08260f3c02786fc80ff000c258843900ce35a402cc3cf0dfa0ecc3aa4053875e1724279403186c60ecc3b7400384fa01c413f8043010e000c746815b0a12178c6b48c1b07ae3a7423c83a30212035c065848d0be635fa001c27d04fe079401685e3049e02ea000c02d002e0254029800100620504016801700a6025400080310006033402c9007016606940cf83af063615447c7807f1f4a321427083ad041a306c3a3876d09e21b5a059c4e321a612c432a40598bfa114a018cf9f043a1a5401885d1024d00c62a8850f1df21a7c36683771af608fc121830f0cfe1a5c2d58dcf066a0d02001c003043a193409286d8800700b400b80b3028100060cc800100b21b5c00180311e4a01ec10780b9028317f41f240b980b200c4059c1250bfa16fa03dc365024a17aa02cc50f03323b32029c02d00a6016443185790eea20bc229405980a614dc09285ef08820254775862f0fa60f9c2cc85b50f7e0acc362405380a618d43178857005a014c31a862f0c52006c1dc807b00f2005c01f811f10160f3c0598eeb096a0164036806680b302f41e7807b0a723fac7578d3b091e06cc02c86db08260e5415c854f0a2206847cf869f06c902ce22a8ed5096901ee431857907c9014e0928e210c6a18bc13c402d805a046c092805300f613dc2e78d8e80f7173c0d584410b6a3d142cc862f07cd014e029802d024a046c0d58021096201ec059827f1cae365c0be867680f738040b3807e80a7014c2e285d5005a06ac05980b904fe010c2cb8729160611e41cf83a304323bfc0a0807a80a700b4029807e82fb11c42208f4507a1014e2ea81251c020e8c02983d11fba2c0c37b862521d1059e1d183d11fba2c0c6c74141805a02cc08d8d8d02ba05041d183d508fa140430d4141805a02cc0d5814d1b2e12c477f827e81870f1c21382ad0af902ce01484b100e100b60d587b307ca19340598395034e0f3c1fc802d0baa15e410c836501861bf42748e190d821b24185873d0e861d0420982550db616cc78783231a3d030e0d583e501660f3c1fc85d50af202540d383950f661934703875502820eb41e187fb0a6e18bc3148877003623b423e80c3030105062ea8fab1a4902ce0d583e502822c7415c80b302fa064a0a0c07f0b5a1d543d9864d0dfa13a40d583e502820eb41da87fb02ce1b243a18f0f0db615542e285af1fb621da2d7c5c50a6e047c25a80891f563b6c69d43b583561b8c1da45ad806e06ac1f280290796064c0598fa505710ed61da846a83670e2485341a9835216ec2d6872e835310dc2d78738834f1ecc1b986350352069c1d781ad08a5069e0d981a7025106a6141862303520a722f0c56b07ed17463ab862b10161f9c3f481990d8917261d9876c8357218c11240b9817205ea0a0c64d03561bf205cc14101710f662d785ab09e501c61ec807100cd171e6cb806680e701cc033409b8036135430c809b00ae2d4c72684c702160bd46fa87490fda22222d2c6311909016e1cf8066802b23a46d7836a80170574005801500b605220caccbb032a30fa116cd8b045908066c582008b3b362c7a345999b1620ea110cd8b04410ede6c583b68b2b362c336458b9b161f322c1cd8b0e4915e66c587a285d3362c17440a39b16028a0cecd8b03390c366c5830c8453362c11443439b160d0a2b8cd8b12a915b66c588348423362c10845699b163572129cd8b04a5157e6c58cfe8a8b362c40a453d9b161e8229acd8b0f39148e6c58fc88a3b362c41b45039b1620c226ecd8b0f35136e6c589888983362c4e944af9b16244a232cd8b139910fe6c588c0886b362c4c044059b1627421fbcd8b10590f7e6c589d48763362c4eb43ab9b1624521d4cd8b13450e366c588c28703362c4c143699b1627721b0cd8b13490d266c589848683362c48c43399b162202196cd8b12350c266c5890685ff362c4b942f99b16268216ccd8b10190b366c588c6858b362c45142c39b162312147cd8b11610a366c583608503362c4ed42619b16277a117cd8b1351086e6c589a683df00ec4078109021a343a0e2c27d0105) (ReplayFast.packedGroup 6 0x482091c85f10ba03ea090c86710d203ea08bd0e308d2278a00ac09b01be0bb44fd81170d5a04840668c850bf60052090c0df1bba03d4493845b00ca24cc3eb8e64822f037c084c67b00cd026e19d833702ca0cbc06f82ed021204941dc809b05ea0f3c0358932821320940868bdb052632142fd844102121bcc37a8d950efe121c22c806720123cbc32c4109990a04347b5837103ee089c1328df50f5103ce470810901e615b2084c8e505da190c6ea836b019a1bcc6428d950bf6353c25488d881e7043417688e520ba059408484410f5a0cbc76b8125190a2f6c149818b01e604cc0a386591da6022c3a9888882130ee404d82f5079e01ac44540f38c320bd47c786331116202c3ad40dd83ee0c9206ac1d50b6206c414340d18a96019a067c43900cd032e0a88156817f195400b40b98c9e210205ac0b517d630740d08635180502d60d68197188218d461940b3839e000a04bc43300cd023e0fd8034811b120c30e844e810f1dfc3b28e4b01e901ee31d8d5f0be9017604786c2809f04341b3883d1d1d00d601a80bb00ba047c04a85570ab23ed441e8838806b02ec02780350aae156403d8277208614fa03dc03b0212041c02e8095009e00d4231808708da01ec12d4087809e00d4231825f00f702f4146405d8176155c2ac84cb098601ea027c05d009e11aa02ec4cb09ae134c02784c302f200d41a78794809f132c26b80bb0ab2155c2618179006a414413b40358996130c01a810d052500d605d808708c6135c04180950cb2013c12e825f0312060c01a404f89ae021c05d8083012a118c0278f310886042c6c6404f810e02ec041804f09ae0adc2ab855908c6023402e844704ed017608d80950302122c236805d012e27a46fa8f18812f046c3488135023609dc6fa8a2914b23d1418084f514a5023602784b4810f02ec2ab85590996130c2bb807b840a1d9a027c0bb009e15dc2ea8790809f02ec2318087009e097403d80a908761864476407b89ae020c2ab8559012a042c251404f89ae02ec041809508c6060c03d804e810f135c05d8083012a01e4261808709a6132c37c82b70aae156423184470882060422884cf1e8a062479880b3012e02d404640978312096c1978f3104ea025c05ac2f503c102ce24d8a25143e28dc518851309ea0c0204bc30907560ce434c832c811b24b40ba8340810f02ec20f84d30996130c26b86f908c6159c0c880870106023404a827304de094c027807b043609841ac864909520b340828097088e10f437d87350761025e26b80bb010e020c32c809500f206442ab855908c63ed404b874503363cc43f580d0812f132c261854d0c323aba043c0bb08c615dc04380bb04ba037412f40878f82021c0b6408d832202ec23184d70106025432c804f00f602347988e00811b064426584c30e8a153430c8eaf144a33d4502407b89ae155c2ac818908da042c22384a2809f196404a825d04be062401ac2d5080601dc1ca402f8aca205c5fd87ef152500a6198833d067100760278016801b2aa41fd40038166000c3d28041003a036c01480b300061efc038804102b61f04085802f002e218c0dd8851007612c40ef800d01e6080a018c08d1011003627387af02461042001c029000608f40188029000608dc2e580351046090c3be80b10e7e00342588600806b13dc08b40318052000c05980710b9a020c0598029000608dc00b88230f2600d4091868f04121dba001c029006201ec11a800280f700a41188030800701ec01880970006020c0018029016601c4119871f002e00140af84b10e9e02d4036806707aa1fb423b84a1021a1a042b640b5816615bc05a4003816602e4001834a812f01ec01488630322100428d82f71df61b443a1827d025202cc381802900f601c443181910a3600c405f8807097615fc00b854f0b56025c1918938817f04941e7407b805200c4059886303b601ec04580bf10d501ee43181db024a09e415085f309f204944754031805e032c0598029002e208c15a82090ede0d144318191019e0d8c01880971d8a01ea067c0170412080444482af0c5e0c7a065c69701661a3c01780cb005204a4067873f0a6a076c44480f30db2049400640cf802e1fd405886ff06ee0c2c11d8863006a064478b40cb81661a3c017801709da1a54094802900e21e4c20f83b30a1a16ac431864703221ff404b874b1aca1cf419485530a7a08ec11c81650b1e1df43e5833f03e902e605980290bb2174c03840b58eaa1bf4401841281672ba402187290f1200bc411877d0162003439f84b100861e2401786008097005c41382370e7e16dc3c9403d86a2396411b8882805f0714014c02f00963d1422080290086020c34280b3007a165c2e785490eea223a01ec03d005d02ce1d1810b0fb901fe1ea8066809701fc038804b005e173c0e48707016a077a03fc02f007a012e041802e807b175403f402f805e012c803803c8097101c017403d8e0a0e5409281b701660ebc18d80cb0eda0df4017803d108613cc02584eb017203040b7852e81972ba401740b3805e00f442180b3024207f438280af019500f601e802f01aa049c57484f3090a005c06781230ed9049e24a802e81ab005c067802f015e1c140908495016500f6803802f807a00bc2fc84b1038500be05d80d5028216fc093802e828304941238394824f)))) (q (q (q (ReplayFast.packedGroup 6 0x108c1ee83eb0ed21c5c1cd87610e46019a08ec05b026d03ee15e8008816707dc004405d849a02ea025c05d023604942588689002602cc3178d7300961edc3679054816703ec43180b304f103ee0ac886280bb046c092811d10c603ec30082d100ba127c27f84210aae156436e415983b2000a0a1c08700cd04c6021842a823b05bc00140fb8f2e141c35f40f7812a01da075c8830011039e048862d00cd02de72c800880df11842f18012808b218418e8009816e011403587bd0f7601bc05e890f001203ec43f4009808a02dc03580091b82007a05bc045001202dc00f8dc100de011405b80bd121e04c40098275034e21fa05bc06f04de0bc4073836f016e12cc20f8356816f01bc13782f101ce0dbc37a877f060e03dc066801b01d602f40228689002602dc0d28c8503de18c425880c3085e26dc24988b481cf03dc066806f05e209bc00d80eb017a011419785830c32008c009811d04e21bd43bf8307016e115c64286450c62039c14181891c250476037826f0046004c259841f06ae09c207bc06f05e209bc80b80f481d700843a780cd1e5502de4df8493117101be17c8045061201ac00482ff0c3202f4117806f096a38b40a68013051e10bc13980df219a0ea434880810f02394c1b040818cea016c7d28077082e125c316406f808a0c2403580812192025c00986750a4e02dc0378a80816f011400482ff0612020404b90c90026370414780df090602dc1c2859f0e260e6483440b7808a020404b867505f20c2403580b7070e0d8422a863305de0a0a05bc045061201ac04080970cea29f42588ad4810302f411782f9008a0c241d480b7019e020400940b78752002417f8619062e1a24861811d051d011607b8013016e09d402240b7816e0bd4075804505da03f414e4045808a0be209ec2ed06b503de0228009164e25da075c0eb016f00244bb80458012011407b82ff016e05aa07bc04501d72c9c0a18158808b011407580fd001202f44be8131002610bc13a831081d70114593801304ea10bc17a80fd05da319a05bc131017a25f2022c0450a4a151c068801300da10b42b580b7017a148c25484830d561abc6ca870f0cae0eec2fd8385070e11541b040b7808a14940688547002602f4291856b095210b4036800905fe02dc3858d950cae2194207828e816f120c1dd845f070a0e1c07b8e4106c10116254804500da120c00482ff05ea186416c8b27017a004c291863b0ad617ec32b877b0d621cc423f836101d6181c14780df01ee033407e8457016e0b22022c00905fe0bd430c863b0bf612a459380bd0026148c217856b0cae1dc43bd82290e36025c02d8fe3028d002600490c3017a011414782b7014601140048689219206a417c83a9013e0e72022c00905ce04c405e8689218643240d488bd0d3a26ea004c2b7002600240d580bd04ea41e445e8e27029a12d402283e5027a03f20d5c00900260b64147874f017a0cbc1178e0f0f06365438682f88013004c05e8009045e33e438a83270912124433e82f88353033c25941a785da124a0d2c2bb08ae40ac22a417d8c4220020b9c12708f901be037843102e61a42081c62d08fa01f40914101804e0e2416e40b18a4a05f204ec39b1c12016a034c05b028d00ce137826a80130cdc13a82e706de1bc46a49047013a187c15186f50efe1bcc38b901d02060404248848916d62a8c0198ddd0dd2120403480b1034a0fc41f684ed06fa0022019c1a5085e0fc41f684ed06fa00cc34686ff052e0e2a0d2c0bd136d068602d841a833f03440cbc05b00cd05f61c2817a82cb0b9c070806b04de2d7a09bc0671dd60502050c1370e75004e009814d014205f405e8d5b02ca03843d389f302f9028600d8013029a00840be874f065e03340cb807901ae05b4050419785da09a400180650dd105f628e80130e9e05f410d835f1b820984372816482fb004c28e873a82eb016c20b404b809602fa05ac0b515ad05be371820e82db004426a4167875a0e420a9c3ad0725019e1eb8066828f0f44033414187a6019a09ac38f00cd04ce1e4806682530f2c0334127878a019a091c3c100cd04861df8066822f0ef4033407580ea019a084c53900cd03ce2a0806681370f3403340918746019a043c3a100cd004e05e80870026129c4f9844d0c06037c39688e50eee353a043c2611066004a00ac32719f2124438a83ec80270054166828104c2004c1a0806b0136086c0868595088214746fa80871d2a393417980910abe005a048c0f302ca055c04882c1024a0a2415040f3821a0a4c32c841c810f10141a0806b0b2a147403385450442021c35188f302ca0fd42958267098d026e6aa845d0cdd004e00a82610c860b3406f8013043615b40828f3b1eae355435b86a908ba11a4375866f10da0194033854b080a365c3eb83b08027043400a82610c860b3406f801302ca0dec19388f3058238bc244877f0512026404f87b508b20ec40338d2d0abe127406e4013802a0b34140810d069a07fc28e86190d4e0c0c17a8383002611e46a2860708423b740bf85870762026c7528771021a0d340ff851d002617ec2028f7d044d026e1d8842508090056079801510e221bc07d8a02802b005460f89c1103a208407d40158136037c1768109002a026c08b82ed08660e7c0f9836b0b0e1bc44a1841a822f005409182ed022e) (ReplayFast.packedGroup 6 0x1d14015806f008a0864164825b02460b3a02fc02b008a0b24023800b032211e402f8e0100cd011e021802b008a0b240158049011e011400d81090656084c25a8605006b0494642400b8056002c042825b006a086403740358092023c0158045010a30d485480470056042401a80a6810b002c01580450092023c042835f06a601e405784410086011c0518f7b04ba17b40d080890ac615d2051c13f014a028a042c085015f00ac0228e48810b002c0158049011e01e40428bd900de30ac10c825d1e62432405640a38036131a042c02b008a011c01a90e90882012404780a3096a12cc05780bb0af6173c04282a0815f07dc12581a10aea19c47d340a3805600d4874863109650226092811b21d217c4868400b80560114021800b0092023c12280bb00c7008c2bd400b8056002c01ac1250969002e01580450092002c04790e900c6061c01a4063805601148748047001601240478029006b108407840298a2e3cf40a1400b82ba00ac0228049011e0cbc014800b030e0cac0ae8079020e057c02190e9029217cc071400b80520cbc0ae802b008a01240478079020e057c0058615006a002403180890656063c22290a10ae90226197851f03161a0400f8331067e0cb2031c15d093243a402185f1091e34441954035809201e430a802b008a023c0fb80250176097c2bd84990ca204ec3f1402980c6062c0c3801f005200d40044063865e057401580450092023c19580630112060c0c280a303ee0c741b3829502610226197819d00f70d9c012406386ea1ffa022c50109f601ba01ac2bd011100ae0228063096200d401580cf002604cc026404580c612c403d8079006a00ac04b80cf0266045c0948049018e017405780fd048608dc4b480450086058440280d501960024086879509ca19cc3288b810cb20d3a06acb8717a22f3c5bb90dd15e1032e17d819d00523aec00f80ed021502be024803500ba031c03184b100f601e40158133022e04a428a80bb03ca010c3a781f7049e002440280af0052067400f80ed02f90176120805c80f700d401581330252012403d875b018f08f4089407b8056033c0098063096200d4099812900920d1c03184b1006a00ac06780130266045c094804900f602ec341802f03ee09140a281510bae02f4051407b80c612c429b8063047201240c8802b0266045c094841f00f60afc0658cb880f7018c2588239009208c40218111005604cc08b8129017a01ec051831d02d611f431583cf060a06b40dc407b82ba00ac08b810e80c700d401580cf002604cc094804900c607b403d823d01a901ee00984d9017609243a2406380c600d401580cf0026025c0998049096e01ec04784d9017615d408d81f7017a162469d407b8056033c0098035026607b407e82650056389c04b841f0b0e090411b807b0f1a38d43e4407b8056045c25b809700c61c84067811b0ce62e0432c80bd0ce62e0469d84cd00f621cc0aa800880f7031c18e81b280c701ec015844708ea00d406780130266045c09480491c4e05fc28a84d901760604127824900c505fe24c844108e611d401a802b019e004c0998117025203f40bf804300f2392410784c9100a08fc121853b036a14a40ce417f893211cc7ac8239046208f429d81b5033901ee01a802b019e004c0998129009209cc03d817f047a07b20bfc02b009204a409980d482b708fc2b8865900c500d60158501019e012410c822502b612dc01a8ade82df11047a2416b80be0b5c6e8415b9e8a046c6fa40ed81da37e2026c6fd009a005a0aac29f05f904b6223905101b614fa08fc29b108104562aa9090821f19646fc40af973229ec0578af081833d1405d40a78c8a0caa044c2a50b3901ee5198a1f03622812015c02b0a02011a015c02b0a0a011e02182c8805700ac02181528057006c6428047059213140158089062e381c06b8441009204940c083a7025a06ac03d4089850a177c2ee81148057012405d80430592054c261850508823214092811f096e00ac864868721a212ac096402b8086054c1648505190a049425b811f08823b54009802b0092010c0a982c90a0a3214092811f1daa004c26280bb03ee158c41e80310d4102160a18420809b16ac36d404980921424164800d03521a24006402b81121a82006c1c50026087410a822b0a1201241648c1b05760644424815b017a05ac77a8117012e003425b84d9021e049408d8721038632142ae87d509be3e9c0c38d410a16348417d80a702aa095c0b7817f185a2acc6248aff1672318c34f8ea1010a00ac06084bd009a42e20bfcb01185e436c625416f82de16e46228c5f21b62c4a0b7cb15015e2b8a006c50900920b2442482bb1836004c0e2816b012e3bd410e822b02b612c426386a1096202f40098079043a0854115819102b606140f486310c563214006811f1a76142c0b78b7f15d62e7c86d8b6e82df0f3c0578af30b722bd20b5c0bd00f20874115815b00de12d42598587024a046c642855d0faa164c2fd863106fe1f445d5865902d605fc3208fa7014e0cbc0b78275045a0c34217856b0fca1e0c334417f82fe1c820e2c0491c8a0aea0e1c55d0a320caa0ddc351001105e60bc8008836f14b41d9879882bf057c09283ff02c201120afc15f07fd06ce17e80088357134414d416f8542087443a416b8036031c1c48a6c82b3)) (q (ReplayFast.packedGroup 6 0x3da065c1cd001a176c25885bc809b013408984b1028901be280806f021e05c2009c0cb00250136026801282a30564009414f8cfa004a011c023002502fe05f80128293178400940018002004a0a2c1ed0025007600e8012818f031c009413f8b42004a041c083002504ee2cf8012826f0fcc00941358eb2004a099c211002502960528012813f027c00941319c6e004a044c0890025048e86a801282432e0c009411d8ed6004a042c0850025045e86680128227209c009411186f2004a03dc07b002501be037801280c30184009405f80be004a02bc0570025043e7808012821b09cc00940ff84da004a06ac275002502ee2c68012815f16e400940a98ad6004a04cc42f0025010e0218012812310c400940818b86004a02ec06500da067a006c00d006706f4009400d817a004c086801b085210bc0a6803308ca130421f800d00ba1864009843100b6107c087405d802610bc257842908ca10c420f843505d20aac64e83271c3e0b04240809901fe0a240a581a10152069404f805c801b004c2188429085e00cc232805b021a053421f84c1083e006c0688197028e01d40068091086a327470f809901fa02cc0ba806f017500ce009841f086204340a6801b085210bc13a803313ea236c02d846701be00d404080d1032e051c03280750122265c173833716be1ba424080cd0016052c2d187d48103004c2178033021a053446d8275083e10c42598467085227d400d892b05e201ac0578997066e05943748481019a052c2d28c8508ae04d406a8625010102be009843100b6186422580ae821f025432c80811a8204da048c61905ea043c6af4033802609d420f8431021a053400d8429085e00cc46a907900b6229c30c8091110a034417a8197028e357c03a810f8da639e432c81628123004c217827520f2229c30c84310852235402d8643083e0bc40358b5d066a02bc071849d17020b1c1758175048605c2019c01304ea10bc01980910f8e1f1410b4091802609d420f8431085210bc0688091021e186417a863b0da6051c02d885510a6085a087caa30ff21fdc10b40918036004c21880d1083e09d4551810d029a10a421780950236044408784cb0122004c218841f028e084c3ea800a82230344551833b029a2f6c0a5809100ce01940fc409188f2016c04884031322088c014410f821e11e4238805b010e024420185750bee0caa087c06700ca069a086c41f096904262b987dd002d00a601481808207134c2fb90d081e307442c082b103cd038e00c80a880ab07ac0f180551cd9037619a83330b8101de33a80770122051a06ac2f100d60a0a067c09100fd032e2d48530801b16a400640238b520c5a009c0230025002606e8008807b00f400440a181420022027c04f0011032616f8008818f16a42cc40c38b360022060c4ad0011020e2d48082816b1e5400440af8e6e0022054c7c30011029e17d8342814b16a42af40a385f6032204fc5a91be9026e17d8298811316a46c740858b52438203ec303001101ee2d48faa80df16a47d740618b523e5202fc5a91f2d015e2d48d3a804b0094004404795a60022022c6530011010e2d485a6806b0434004402f862a0022014c291001100661a68008802300640088e6c804f06dc3e7401f8c5a39b2005c0430056002c16481530a0a00d425a400b8016007c02180fd0056009c4d884b31f4a00a4033813708823bfc3148aa88053024477f40278016007c015805b096a12cc054804301fa01dc033811d024a18bc642401f808600ac00f841b083206841d383e102a60b2426485050919007e01589b1004e002c00f820f04c5007e014800b04fa004c07e8265065e007c02283ab005e0ce200fc01f008b0124015800b01fa010c0138029016a1a44259804500ee011c02f819514aa015a02fc1af033228a461980578c5618b2023cc1914462fac0d1862d0c56300a022c09b072e18a402b807c803f002c07e8265003e002c07e832f005209f40098265005e011437886ed017a2232022c32f203500be1fe809f1fc1007e44380bd125e266c5518009069a007a014c027001609f400980fd04ca00ac218842f085206840148263065e26c4017800906aa0d34232899111aa2a8c4fa402f802610a42178465085200bc2338886805f01ac178836f0de2352435a80bd11be19245ae4029841e002a013c0290012002c11d802b04fa004c0178431034208e402180fd008a0624009843102ba011c0908079004e0e242238df8808f10c4214842f0312057479e802b00ce11e41ae822308c9011679e80610056004c2188067005612d4259862f024a43aa014c00b005609f4009802f0862010c07e8029001608e4118831d005609f4009802f0862057402180fd1e7a011403384fb00f50116218815d01220184148883e805f002c112827d002600ac41384fb0086084c01584b5096601240928c850c62030a005c0430056011c0378b030092011c005802f033606440428156805f00ac023806f005e011400581910092023c0ae805500be13340c580891f8215ec2f3814f0301017e0158045001606440178049011e057430d80a30656111402f847c814711e42388102805f00ac022804700de002c0c88049011e00bc3a2815d1e8a08642cb852100c20cac3f086050c7e11b2044c049088e11040c680c0810b0124023800b0336) (ReplayFast.packedGroup 6 0x1d40398013005a00a40a3847701fa024c085808909fe0014776401380060034039807501a2007400084b10032018c1b684d702160222006c01d00f6159c00180010cc2003425880970252004c00a8643005e001c32184a9000601940008099029a02ec08b90cb19fa043406386a90ee20ce4240865701be21ea006c0070002198400e802d001a03cc08780850ab205c429280150ace190c09f802f81a60f7a016c07b010601bc009800a801b00740148083001a000a014c47102de051a00ec007001f02a400b400d828e11dc07b4003800e0004006806d01323c140038001001a01b42598a09001e00ac56a838701522b8c00a80190112000c01a4019800a1b9a00ac4570232027a007c083014a2b8a006c007001e0004258801d005602a404b800d013200a400a852501a203cc1d5810d00d602045048ae30ebe02247ab8034802b01fc7fa81131c71003e003800d013202a425486430032003c348806b07560344002817b00ce0e1423c84770c7617ec32b80150ee20e047ab807c801f016c0a0806f002d0036003800101320534099800d001e00641c6805b0b8e0504068806f067201ac56c4019800e12a405d8151016204fa007c4b1012e00a41c6400d800e0264036813880071924000814d0586029c06f8733020a1adc35c81210dd61dfc1ef886d012d000600080a10002003c0558cbf01d211ec23a80e5001a042400c8003030100660778149002d003e0008d5b005a1b941c04001801e00b4281838d005e3d5c67c8035070200ec30c8019007e0004060803300f20402017c0070c8612a405480990e2a1dc41f78657070a17ec22a858a805b001c32184a907ba04dc38a814e8053001c32184a901520f7409f81370a4a1c543b883eb0cae0e142fd8ff500fd0086003838d0176047409882c2801f0084099800d096e00a401682c3088205b400f8625001d00b6321813301a500a6321800d00da04cc01480d3058500a626e8441000200cc14184c705ca0e9c07682c48043003400380df096a01b40108029019a284c35486af1eae33e43528035025e099407f809300f200ac0168441096e11541fd809f0c4a18bc3168a81015e2a0a016c0ff069200b4063402980da120c01d866f00690086003806d01be112425283871c66023458780cd143600ec01a803714e2007a006c0970969001e002800d027a001c21f8dc1086a08b4003843f004203341fb874f065e02f40a684b50982038470787850f0e1dfc3b1845901ea03e404b806500d6120423284af029604d406884c70056033a003c007001a00041ad4007817a130411682e1001a0fdc30c803305de001c25780fd005e038c0608028805f3d5c09583110ee2048a016c65900f9001e2fd86030002052c2208455190a18ec06c8e45000d009e08a86e700c50076054808301fe32640258be0800b00cc002862b003a044c22a8635190a00ac31f8441003604940c080e70122064a00ec02f003600140008033005a14dc31a80bd004e0074084803902e5007600d8005000200cc017802d0c6a02f4013802b003a016403f401d80560254702853701aa006c08980db021603140658049012e021c02b804309720e5400e82a90642114a024c0d50046014c205804380be0132013c0d50056008401d80b5012a042c06e885b019e009c01180530ae20b2c1d3815a807300e440f402f800a12c4016c001000a18d4016800d0066044c038879f0fb216140a5862d0152005c06a8437043e421c2138039056615f2016c00102260b84019802b070a035400683710f3e1bcc0a580a90fb5003e22a8c8501b20c6400b40018226001405e862b00021304016800f017a130432182e1087e037c6c1800d0296110422a8c8501b2033400382f5086a38bc47983b70efe025c02e80f4800f12bc405806b000600ac003402d800202f4260811305c2120c007843f01be22446c186a90d5e052c67c870f08aa10d41c282f5027612ba007cdc101421b9421a4001800a18ac000800f096a14dc04b8109000600ac000800f096a025c002863500b1003e0008113000a02640548635096200b40178069001e041c0e98674801f044c00280a9013212c400b8061005a18ac083867505ea010c0078039023d010e096801e805f005c280816700dd00b60548113005e3212000c0a90226000422a8c85005a12d4017c119013e005a016c023005604a400140018152044c002802d0002005c0308e8d017100060898005005a026405e862b0c6a12c40938001000605ec03381430092002c23888410086015c051803480030014258811300020264054862b0c6a006c0178037101601dc0b78a56805f0bd40e981d9038e01d403988410e4e042c09680ff020601e4047809b015a15d4059802f04b1049e08981070cea0bd40e9884120a2042601b801e820f01b4003402d824a3ac40008e05015a02a425a8023007e14dc758862b103e11f43848127020e0bd40168016820f055c07e8394800318ac31a801b029a1d3c010803f096a14dc6e08157020e207c35d8eb108fa1034384802301fa09440938000820f041c22a8109037d044e318800481e313fc03185590aae11bc7da8176811713fc0314041813e018482a4031808205a40248457042a01e425b80f10c4e19e40bb84b303820f8c018840904b9010602080830e12022c36f40f78c5a))) (q (q (ReplayFast.packedGroup 4 0x6ec05b862f0c6a03ac2b080a90192021427e8818801b02f4003803500020032001c007006a000400180fb001b0c3426d80051d1202a404c8369013e32f2001c619000600f4003803500020014054863b0132010465e82ef01fa0cb2001c619006a001431e863b0962010405f40018006000400680130962008c1f48011012a39b41d38051000a009a008c0130002000c00684b107d2008c33a80110236049404a8e6d074e014400a8a63003e14cc00280fd0c2600c41c18054802b02a40034013801a000c1f480030002003433a80130966005407e80be802b19d431a862f03ae049413c40138006003433a80110106018400981dd0706075c0474013800e159c0068483000601940008099029a001425486430026008400a82c50c32357c2fd808b0cae15542ac877b082a1c44238809d003e1e0416140158c86020c001800d0cea019430880151b663794332858701fa02cc33180951cd9005624186a91c75004e00380050c8612a4041856700060034008848301be004c00a863b08ee182c08880190ee2197200ccd551b6633e433286670702161c1978415093a009200ac0070c8612a42b385fb0cae1dc47ab80350081004e0038643095201ec2b38d5f0bf6022c27f86570ab2156c3b88f57009e05e2006c0030cc20074041800d01a2) (ReplayFast.packedGroup 2 0x2a400280350036190402280d306d2027c22a84c71772150c32c830c8013001c01980350006000404a8079007614dc25480a91f6a0f6c1f887190e5a11341b4845501ae030c0044003806a000c0068011000a004c020801c8027001c04c800101522f8c2588017013e13dc1b480890c06296a008c007008e)) (q (ReplayFast.packedGroup 1 0x2f40018001000a3af41b44005800e02a40198017204e043c00580f108a9000e01980fb0066000c25a802b083e001400480070066000400184b50056) (ReplayFast.packedGroup 0 0x1c04c8007001e000401980d50006089416d40038002017c06a83e48003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26343 : (runProg 6 (evenMask 217) (s26343,get4 s26343 0) p26343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h30 h62 h64 h70 h76 h78 h87 h90 h102 h112 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4487,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1093,Z5849,Z1093,Z1093⟩,⟨Z2021,(R Z7444 u30 30),Z2021,Z2021⟩,(R u62 (R u26 Z2964 26) 62)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z5198,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u87 Z1234 87),(R Z6774 u16 16),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7663,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u45 Z631 45),Z5356,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1487 u30 30),(R Z7117 u64 64),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2554 113),Z7834,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩,⟨⟨(R Z962 u23 23),(R Z5664 u102 102),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7321 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2784 u102 102) u126 126),Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4539,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1135 70),(R Z6314 u30 30),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2050,(R Z7482 u64 64),Z2050,Z2050⟩,(R u107 Z3044 107)⟩,⟨⟨(R u87 Z340 87),Z5247,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1309 26),Z6802,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 Z2327 109),(R Z7699 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3392⟩,⟨⟨(R u78 Z703 78),Z5384,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1515,(R Z7178 u16 16),Z1515,Z1515⟩,(R u113 Z2617 113),Z3682⟩,⟨⟨Z997,(R Z5709 u102 102),Z997,Z997⟩,⟨(R u107 Z1818 107),(R Z7340 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u87 Z2831 87),Z4220⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4593,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1183 87),(R Z6582 u30 30),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7556 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3105⟩,⟨⟨(R u1 Z414 1),(R Z5269 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1383,(R Z6849 u30 30),Z1383,Z1383⟩,⟨(R u113 Z2506 113),(R Z7765 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨(R Z772 u111 111),Z5453,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1588,(R Z7258 u30 30),Z1588,Z1588⟩,(R u124 Z2668 124),Z3763⟩,⟨⟨Z1019,Z5749,Z1019,Z1019⟩,⟨Z1867,(R (R Z7363 u16 16) u30 30),Z1867,Z1867⟩,(R Z2864 u64 64),Z4274⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4636 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1199 87),Z6690,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2216 43),(R Z7634 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3211⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z5299,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1413,(R Z6877 u64 64),Z1413,Z1413⟩,⟨Z2522,(R Z7788 u30 30),Z2522,Z2522⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5481 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1621,(R Z7301 u16 16),Z1621,Z1621⟩,(R u113 Z2720 113),Z3827⟩,⟨⟨Z1036,(R Z5789 u102 102),Z1036,Z1036⟩,⟨(R u109 Z1931 109),(R (R Z7394 u16 16) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2888,Z4353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4510,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,(R Z6026 u64 64),Z1102,Z1102⟩,⟨Z2026,(R Z7454 u30 30),Z2026,Z2026⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z5202,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1254,Z6781,Z1254,Z1254⟩,⟨(R u45 Z2301 45),Z7674,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 (R u112 Z3307 112) 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5364,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1493,(R Z7141 u30 30),Z1493,Z1493⟩,⟨(R u113 Z2558 113),(R Z7847 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3652⟩,⟨⟨(R u87 Z979 87),Z5671,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1754,(R Z7325 u16 16),Z1754,Z1754⟩,Z2789,Z3885⟩⟩,⟨⟨⟨Z35,Z4554,Z35,Z35⟩,⟨Z1139,Z6378,Z1139,Z1139⟩,⟨(R u8 Z2059 8),(R Z7503 u30 30),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u87 Z345 87),Z5251,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1316 26),Z6812,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7729 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3432⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R Z5393 u102 102),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R u78 Z1548 78),(R Z7184 u16 16),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R Z2649 u60 60),Z3707⟩,⟨⟨Z1001,Z5716,Z1001,Z1001⟩,⟨(R u107 Z1830 107),(R (R Z7344 u16 16) u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2840,Z4230⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4608,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1187 87),(R (R Z6598 u30 30) u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2155,Z7574,Z2155,Z2155⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z449 65),Z5276,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,(R Z6853 u30 30),Z1390,Z1390⟩,⟨(R u113 Z2510 113),(R Z7772 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3496⟩,⟨⟨(R Z776 u111 111),Z5458,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1604,(R Z7263 u30 30),Z1604,Z1604⟩,Z2673,Z3774⟩,⟨⟨Z1024,Z5757,Z1024,Z1024⟩,⟨Z1875,(R (R Z7367 u16 16) u30 30),Z1875,Z1875⟩,Z2872,Z4286⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4659,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1215 8),(R Z6748 u16 16),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2222 43),Z7647,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u107 Z556 107),Z5316,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u12 Z1421 12),(R Z7055 u16 16),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2526 49),(R (R Z7793 u30 30) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3589⟩,⟨⟨Z922,Z5490,Z922,Z922⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z7305 u16 16),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u62 Z2736 62),Z3854⟩,⟨⟨Z1040,Z5798,Z1040,Z1040⟩,⟨Z1960,(R Z7402 u30 30),Z1960,Z1960⟩,Z2892,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R Z6234 u16 16),Z1125,Z1125⟩,⟨Z2038,(R Z7458 u30 30),Z2038,Z2038⟩,(R u43 Z3018 43)⟩,⟨⟨(R u65 Z239 65),Z5211,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1292,Z6787,Z1292,Z1292⟩,⟨(R u45 Z2310 45),Z7678,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3320⟩,⟨⟨(R u109 Z659 109),Z5373,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1499,Z7160,Z1499,Z1499⟩,(R u49 Z2588 49),Z3658⟩,⟨⟨Z989,(R Z5680 u102 102),Z989,Z989⟩,⟨(R Z1778 u102 102),(R (R Z7331 u16 16) u64 64),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R Z2810 u23 23),Z4194⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4562,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1175 87),Z6466,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u8 Z2068 8),(R Z7522 u30 30),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u8 Z360 8),Z5258,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1323 26),Z6824,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u112 Z2481 112),(R Z7736 u30 30),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3437⟩,⟨⟨(R Z746 u16 16),Z5404,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,(R Z7206 u30 30),Z1573,Z1573⟩,(R Z2653 u60 60),Z3713⟩,⟨⟨Z1005,(R Z5725 u102 102),Z1005,Z1005⟩,⟨Z1850,(R (R Z7353 u16 16) u30 30),Z1850,Z1850⟩,Z2846,Z4250⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1191 87),Z6618,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2178,(R Z7598 u30 30),Z2178,Z2178⟩,(R u109 Z3150 109)⟩,⟨⟨(R u26 Z469 26),Z5281,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1394,Z6858,Z1394,Z1394⟩,⟨(R u113 Z2514 113),(R Z7778 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3506⟩,⟨⟨(R u112 (R u78 Z819 78) 112),Z5466,(R u112 (R u78 Z819 78) 112),(R u112 (R u78 Z819 78) 112)⟩,⟨Z1611,(R Z7293 u16 16),Z1611,Z1611⟩,(R u49 Z2688 49),Z3799⟩,⟨⟨Z1028,(R Z5764 u102 102),Z1028,Z1028⟩,⟨(R Z1884 u108 108),(R Z7373 u16 16),(R Z1884 u108 108),(R Z1884 u108 108)⟩,Z2878,Z4326⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4679,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1219,(R Z6765 u16 16),Z1219,Z1219⟩,⟨(R u107 Z2232 107),(R Z7653 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3241⟩,⟨⟨(R u12 Z567 12),Z5320,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1430 12),(R Z7060 u16 16),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u49 Z2530 49),Z7808,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩,⟨⟨Z932,Z5505,Z932,Z932⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7309 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u62 Z2751 62),Z3873⟩,⟨⟨(R Z1064 u23 23),(R Z5817 u102 102),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1967 u6 6),(R Z7410 u64 64),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u113 Z2924 113),Z4477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4527,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1131 70),(R (R Z6258 u16 16) u30 30),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2046 u111 111),Z7474,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z300,Z5215,Z300,Z300⟩,⟨(R Z1302 u90 90),Z6794,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 Z2323 109),(R Z7684 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3327⟩,⟨⟨(R u78 Z698 78),Z5378,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1507,(R Z7173 u16 16),Z1507,Z1507⟩,(R u113 Z2612 113),Z3674⟩,⟨⟨Z993,Z5687,Z993,Z993⟩,⟨(R Z1782 u102 102),(R Z7335 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u87 Z2820 87),Z4212⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4576,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1179 87),(R Z6490 u64 64),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u112 Z2092 112),(R Z7534 u30 30),(R u112 Z2092 112),(R u112 Z2092 112)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z5262,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1365,(R Z6839 u30 30),Z1365,Z1365⟩,⟨(R u49 Z2490 49),Z7742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3463⟩,⟨⟨Z750,(R Z5446 u102 102),Z750,Z750⟩,⟨Z1579,Z7234,Z1579,Z1579⟩,(R u124 Z2662 124),Z3735⟩,⟨⟨Z1009,Z5734,Z1009,Z1009⟩,⟨Z1862,(R Z7358 u16 16),Z1862,Z1862⟩,Z2853,Z4266⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4626 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1195 87),Z6662,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R (R Z2204 u108 108) u110 110),(R Z7602 u30 30),(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨(R u78 Z503 78),(R Z5288 u102 102),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1407,Z6870,Z1407,Z1407⟩,⟨(R u113 Z2518 113),(R Z7784 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5473 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1615 87),(R Z7297 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2713 113),Z3820⟩,⟨⟨Z1032,Z5773,Z1032,Z1032⟩,⟨(R Z1889 u108 108),(R Z7389 u16 16),(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z2882,(R Z4340 u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4720,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u87 Z1228 87),(R (R Z6770 u16 16) u30 30),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2239 107),(R Z7657 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3258 u111 111)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5352,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z7073 u30 30),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u113 Z2550 113),Z7819,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩,⟨⟨(R Z957 u23 23),Z5656,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1675,(R Z7315 u16 16),Z1675,Z1675⟩,Z2773,Z3877⟩,⟨⟨(R u87 Z1071 87),(R Z5827 u102 102),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2006,Z7428,Z2006,Z2006⟩,Z2942,(R Z4483 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,Z5859,Z1095,Z1095⟩,⟨Z2022,Z7447,Z2022,Z2022⟩,(R u62 (R u26 Z2965 26) 62)⟩,⟨⟨Z194,Z5199,Z194,Z194⟩,⟨(R u87 Z1236 87),(R Z6775 u16 16),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7664,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u45 Z633 45),Z5359,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1488 u30 30),(R Z7128 u30 30),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2555 113),Z7837,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩,⟨⟨(R u87 Z967 87),Z5665,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7322 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R Z2785 u102 102) u126 126),Z3882⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1136,Z6326,Z1136,Z1136⟩,⟨Z2052,Z7490,Z2052,Z2052⟩,(R u107 Z3045 107)⟩,⟨⟨(R u87 Z342 87),Z5248,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1310 26),Z6803,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7701 u30 30),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3394⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z5386,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1516,(R (R Z7179 u16 16) u30 30),Z1516,Z1516⟩,Z2626,Z3683⟩,⟨⟨Z998,Z5710,Z998,Z998⟩,⟨(R u107 Z1819 107),(R Z7341 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u87 Z2832 87),(R Z4222 u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4595,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1184 87),(R Z6586 u30 30),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7558,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u65 Z434 65),Z5270,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,(R Z6850 u30 30),Z1387,Z1387⟩,⟨(R u113 Z2507 113),(R Z7769 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩,⟨⟨(R Z773 u111 111),Z5454,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1591,(R Z7259 u30 30),Z1591,Z1591⟩,(R u124 Z2669 124),Z3765⟩,⟨⟨Z1020,(R Z5753 u102 102),Z1020,Z1020⟩,⟨Z1869,(R (R Z7364 u16 16) u30 30),Z1869,Z1869⟩,(R Z2866 u64 64),Z4280⟩⟩,⟨⟨⟨Z139,(R Z4648 u102 102),Z139,Z139⟩,⟨(R u87 Z1200 87),(R Z6698 u64 64),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2217 43),Z7639,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3229⟩,⟨⟨(R u43 Z531 43),Z5302,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1414 26),(R Z6880 u64 64),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u49 Z2523 49),(R (R Z7790 u30 30) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3572⟩,⟨⟨Z883,(R Z5484 u102 102),Z883,Z883⟩,⟨Z1625,(R Z7302 u16 16),Z1625,Z1625⟩,(R u113 Z2725 113),Z3829⟩,⟨⟨Z1037,(R Z5790 u102 102),Z1037,Z1037⟩,⟨(R Z1939 u102 102),(R (R Z7397 u16 16) u64 64),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2889,Z4355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4512,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R Z6027 u64 64),Z1108,Z1108⟩,⟨Z2028,(R Z7455 u30 30),Z2028,Z2028⟩,Z2999⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z5204,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1255 26),Z6783,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 Z2307 45),Z7675,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u124 (R u112 Z3309 112) 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5367,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1494,(R (R Z7144 u30 30) u64 64),Z1494,Z1494⟩,⟨Z2575,(R Z7850 u64 64),Z2575,Z2575⟩,Z3653⟩,⟨⟨(R u87 Z980 87),(R Z5672 u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1755,(R Z7327 u16 16),Z1755,Z1755⟩,Z2792,Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4556,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u70 Z1140 70),(R Z6414 u30 30),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2061,Z7507,Z2061,Z2061⟩,(R u124 Z3085 124)⟩,⟨⟨(R u87 Z346 87),Z5252,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1317 26),Z6819,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7733 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3433⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z5396 u102 102),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u78 Z1553 78),(R Z7186 u16 16),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R Z2650 u60 60),Z3708⟩,⟨⟨Z1002,(R Z5717 u102 102),Z1002,Z1002⟩,⟨Z1833,(R Z7348 u16 16),Z1833,Z1833⟩,Z2841,Z4232⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4617,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1188 87),(R (R Z6599 u30 30) u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2175,(R Z7577 u64 64),Z2175,Z2175⟩,(R u109 Z3143 109)⟩,⟨⟨Z455,(R Z5277 u102 102),Z455,Z455⟩,⟨Z1391,(R Z6854 u30 30),Z1391,Z1391⟩,⟨(R u113 Z2511 113),(R (R Z7775 u30 30) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨(R u78 Z806 78),Z5463,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1607 87),(R (R Z7264 u30 30) u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u124 Z2674 124),Z3793⟩,⟨⟨Z1025,Z5760,Z1025,Z1025⟩,⟨Z1876,(R (R Z7368 u16 16) u30 30),Z1876,Z1876⟩,Z2873,Z4312⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4670,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1216,(R Z6755 u30 30),Z1216,Z1216⟩,⟨(R u43 Z2223 43),Z7648,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z557 107),Z5317,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1424 26),(R Z7056 u16 16),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u49 Z2527 49),(R (R Z7795 u30 30) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3591⟩,⟨⟨Z925,Z5493,Z925,Z925⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7306 u16 16) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u62 Z2748 62),Z3861⟩,⟨⟨Z1041,Z5801,Z1041,Z1041⟩,⟨Z1964,Z7405,Z1964,Z1964⟩,Z2893,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,(R Z6235 u16 16),Z1126,Z1126⟩,⟨Z2041,(R Z7459 u30 30),Z2041,Z2041⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z5212,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1293,Z6788,Z1293,Z1293⟩,⟨(R u45 Z2311 45),Z7679,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3321⟩,⟨⟨(R u109 Z660 109),(R Z5374 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1503,(R Z7166 u64 64),Z1503,Z1503⟩,(R u113 Z2602 113),Z3660⟩,⟨⟨Z990,(R Z5681 u102 102),Z990,Z990⟩,⟨(R Z1779 u102 102),(R Z7332 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2815,Z4206⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1176 87),Z6474,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u112 Z2080 112),Z7525,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u8 Z363 8),Z5259,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1327 26),Z6825,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),(R Z7737 u30 30),(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112)⟩,Z3439⟩,⟨⟨(R Z747 u16 16),Z5414,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,(R Z7218 u30 30),Z1575,Z1575⟩,(R Z2654 u60 60),Z3715⟩,⟨⟨Z1006,(R Z5726 u102 102),Z1006,Z1006⟩,⟨Z1853,(R Z7354 u16 16),Z1853,Z1853⟩,Z2847,Z4252⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4621 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1192 87),Z6630,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2201,(R Z7599 u30 30),Z2201,Z2201⟩,(R u109 Z3151 109)⟩,⟨⟨(R u12 Z474 12),Z5284,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1395,Z6863,Z1395,Z1395⟩,⟨(R u113 Z2515 113),(R (R Z7781 u30 30) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5467,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1612 87),(R Z7294 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2694 49),Z3800⟩,⟨⟨Z1029,(R Z5767 u102 102),Z1029,Z1029⟩,⟨(R Z1885 u108 108),(R (R Z7376 u16 16) u64 64),(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2879,Z4328⟩⟩,⟨⟨⟨Z177,Z4680,Z177,Z177⟩,⟨(R u8 Z1220 8),(R Z6766 u16 16),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2233 107),(R Z7654 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3248⟩,⟨⟨(R u12 Z579 12),Z5321,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1444,(R Z7063 u16 16),Z1444,Z1444⟩,⟨(R u49 Z2531 49),Z7809,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩,⟨⟨(R Z933 u90 90),Z5653,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1662,(R Z7310 u16 16),Z1662,Z1662⟩,(R u62 Z2754 62),Z3874⟩,⟨⟨(R Z1065 u23 23),(R Z5819 u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1968 u6 6),(R Z7414 u30 30),(R Z1968 u6 6),(R Z1968 u6 6)⟩,(R u113 Z2928 113),Z4479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4528,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,(R Z6266 u16 16),Z1132,Z1132⟩,⟨(R Z2047 u111 111),Z7475,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u8 Z304 8),Z5216,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1304 u90 90),(R Z6797 u30 30),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2324 109),(R Z7686 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5381,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1510,(R Z7174 u16 16),Z1510,Z1510⟩,(R u113 Z2613 113),Z3677⟩,⟨⟨Z994,Z5694,Z994,Z994⟩,⟨Z1784,(R Z7336 u16 16),Z1784,Z1784⟩,(R u87 Z2822 87),Z4214⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4586,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1180 87),(R Z6498 u30 30),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z7535 u30 30),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5264,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1371,Z6842,Z1371,Z1371⟩,⟨(R u49 Z2495 49),Z7754,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3464⟩,⟨⟨Z755,Z5447,Z755,Z755⟩,⟨Z1582,(R Z7239 u30 30),Z1582,Z1582⟩,(R u124 Z2663 124),Z3737⟩,⟨⟨Z1016,Z5737,Z1016,Z1016⟩,⟨Z1863,(R Z7359 u16 16),Z1863,Z1863⟩,Z2856,Z4269⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4628 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1196 87),Z6666,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2212 43),(R Z7603 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5291 u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1408,Z6871,Z1408,Z1408⟩,⟨(R u113 Z2519 113),(R Z7785 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5475,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1616 87),(R (R Z7298 u16 16) u30 30),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2714 113),Z3821⟩,⟨⟨Z1033,Z5775,Z1033,Z1033⟩,⟨Z1890,(R Z7390 u16 16),Z1890,Z1890⟩,Z2884,Z4341⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5193,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1229 87),(R Z6771 u16 16),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2240 107),(R Z7658 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3260 u111 111)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5353,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1466,(R Z7098 u30 30),Z1466,Z1466⟩,⟨(R u113 Z2551 113),(R Z7829 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩,⟨⟨(R Z958 u23 23),Z5659,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1677,(R Z7316 u16 16),Z1677,Z1677⟩,(R (R Z2781 u102 102) u126 126),Z3878⟩,⟨⟨(R u87 Z1072 87),(R Z5834 u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2017,Z7429,Z2017,Z2017⟩,Z2946,(R Z4484 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,Z5982,Z1096,Z1096⟩,⟨Z2023,Z7448,Z2023,Z2023⟩,(R u124 Z2975 124)⟩,⟨⟨(R u1 Z206 1),(R Z5200 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1240,(R Z6777 u16 16),Z1240,Z1240⟩,⟨(R u45 Z2299 45),(R Z7666 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 (R u112 Z3296 112) 124)⟩,⟨⟨(R u45 Z634 45),Z5362,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1489 u30 30),(R Z7139 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2556 113),Z7843,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩,⟨⟨(R u87 Z968 87),Z5666,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1731,(R (R Z7323 u16 16) u30 30),Z1731,Z1731⟩,(R (R Z2786 u102 102) u126 126),Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1137 70),Z6354,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u8 Z2053 8),(R Z7492 u30 30),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u87 Z343 87),Z5249,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1311 26),(R Z6805 u64 64),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 Z2334 45),(R Z7703 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3395⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5389,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1517,(R Z7181 u16 16),Z1517,Z1517⟩,Z2628,Z3684⟩,⟨⟨Z999,Z5711,Z999,Z999⟩,⟨(R u107 Z1827 107),(R (R Z7342 u16 16) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u87 Z2833 87),(R Z4224 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4605,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1185 87),(R Z6594 u30 30),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7560 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u65 Z440 65),Z5271,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z6851 u30 30),Z1388,Z1388⟩,⟨(R u113 Z2508 113),(R Z7770 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩,⟨⟨(R Z774 u111 111),Z5455,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u87 Z1600 87),(R Z7260 u30 30),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u124 Z2671 124),Z3767⟩,⟨⟨Z1021,Z5754,Z1021,Z1021⟩,⟨Z1870,(R (R Z7365 u16 16) u30 30),Z1870,Z1870⟩,Z2868,(R Z4281 u102 102)⟩⟩,⟨⟨⟨Z141,Z4652,Z141,Z141⟩,⟨Z1201,(R Z6739 u30 30),Z1201,Z1201⟩,⟨(R u43 Z2218 43),(R Z7643 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z551 107),Z5309,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R Z7053 u16 16),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u49 Z2524 49),(R Z7791 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨(R u26 Z894 26),(R Z5487 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1630,(R Z7303 u16 16),Z1630,Z1630⟩,(R u113 Z2726 113),Z3830⟩,⟨⟨Z1038,(R Z5792 u102 102),Z1038,Z1038⟩,⟨Z1949,Z7399,Z1949,Z1949⟩,Z2890,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4514,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1119 u6 6) u30 30),(R Z6198 u30 30),(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,⟨Z2029,(R Z7456 u30 30),Z2029,Z2029⟩,(R u43 Z3011 43)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z5207,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1258 26),(R Z6784 u30 30),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u45 Z2308 45),Z7676,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3317⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5369,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1496,(R Z7157 u64 64),Z1496,Z1496⟩,(R u49 Z2576 49),Z3654⟩,⟨⟨(R u87 Z981 87),Z5674,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1771,(R Z7328 u16 16),Z1771,Z1771⟩,Z2795,Z4190⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4558 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1141 70),Z6454,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u8 Z2062 8),Z7508,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z348 u72 72),Z5254,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1321 26),(R Z6820 u30 30),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7734 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3434⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z5399,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z7187 u16 16) u64 64),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,Z2651,Z3710⟩,⟨⟨Z1003,Z5721,Z1003,Z1003⟩,⟨Z1837,(R Z7349 u16 16),Z1837,Z1837⟩,Z2843,Z4238⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1189 87),Z6610,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2176,(R Z7588 u30 30),Z2176,Z2176⟩,(R u109 Z3145 109)⟩,⟨⟨Z459,Z5278,Z459,Z459⟩,⟨Z1392,(R (R Z6855 u30 30) u64 64),Z1392,Z1392⟩,⟨(R u113 Z2512 113),(R Z7776 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩,⟨⟨(R u112 (R u78 Z807 78) 112),Z5464,(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,⟨(R u87 Z1609 87),Z7279,(R u87 Z1609 87),(R u87 Z1609 87)⟩,Z2677,Z3794⟩,⟨⟨Z1026,(R Z5761 u102 102),Z1026,Z1026⟩,⟨Z1879,(R (R (R Z7369 u16 16) u30 30) u64 64),Z1879,Z1879⟩,Z2876,Z4322⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4672,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1217 8),Z6758,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2224 43),(R Z7651 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3237⟩,⟨⟨(R u107 Z558 107),Z5318,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z7058 u16 16),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u49 Z2528 49),(R (R Z7796 u30 30) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3595⟩,⟨⟨(R Z930 u90 90),Z5495,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7307 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u62 Z2749 62),Z3866⟩,⟨⟨Z1042,Z5806,Z1042,Z1042⟩,⟨(R Z1965 u6 6),Z7406,(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u49 Z2902 49),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4520,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1127 70),(R Z6242 u16 16),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2043 u111 111),(R (R Z7460 u30 30) u64 64),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z5213,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1299,Z6790,Z1299,Z1299⟩,⟨(R u45 Z2312 45),(R Z7681 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3322⟩,⟨⟨(R u109 Z663 109),Z5375,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1505,(R Z7169 u64 64),Z1505,Z1505⟩,(R u113 Z2604 113),Z3671⟩,⟨⟨Z991,(R Z5683 u102 102),Z991,Z991⟩,⟨(R Z1780 u102 102),(R Z7333 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u87 Z2817 87),Z4208⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4568,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1177 87),Z6478,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2081,Z7526,Z2081,Z2081⟩,(R u124 Z3096 124)⟩,⟨⟨(R u8 Z372 8),(R Z5260 u102 102),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z6828 u64 64),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112),(R Z7739 u30 30),(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u108 108) u110 110) u111 111) 112)⟩,Z3460⟩,⟨⟨(R Z748 u16 16),Z5444,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1576,(R Z7229 u30 30),Z1576,Z1576⟩,(R u124 Z2659 124),Z3719⟩,⟨⟨Z1007,(R Z5728 u102 102),Z1007,Z1007⟩,⟨Z1856,(R Z7355 u16 16),Z1856,Z1856⟩,Z2850,Z4254⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4623 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1193 87),Z6654,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R (R Z2202 u108 108) u110 110),(R Z7600 u30 30),(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z5285 u102 102),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1397,(R Z6868 u64 64),Z1397,Z1397⟩,⟨(R u113 Z2516 113),(R Z7782 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5469,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1613 87),(R Z7295 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2708 113),Z3817⟩,⟨⟨Z1030,Z5768,Z1030,Z1030⟩,⟨(R Z1887 u108 108),(R Z7381 u16 16),(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2880,Z4330⟩⟩,⟨⟨⟨Z183,Z4692,Z183,Z183⟩,⟨(R u8 Z1221 8),(R Z6767 u16 16),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2234 107),(R Z7655 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3250⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5323,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u124 Z1448 124),(R Z7064 u16 16),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2532 49),(R Z7811 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩,⟨⟨(R Z934 u90 90),Z5654,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1666,(R (R Z7311 u16 16) u30 30),Z1666,Z1666⟩,Z2757,Z3875⟩,⟨⟨(R Z1068 u23 23),(R Z5822 u102 102),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1969 u6 6),Z7424,(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u113 Z2934 113),Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4537,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1133 70),(R Z6278 u16 16),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2048 u111 111),(R Z7478 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u8 Z305 8),Z5218,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1305 u90 90),Z6800,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 Z2325 109),(R Z7688 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩,⟨⟨(R u78 Z700 78),(R Z5382 u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1513,(R Z7175 u16 16),Z1513,Z1513⟩,(R u113 Z2614 113),Z3679⟩,⟨⟨Z995,Z5704,Z995,Z995⟩,⟨(R u43 Z1789 43),(R Z7338 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u87 Z2823 87),Z4216⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4588,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1181 87),(R Z6574 u30 30),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2102,(R (R Z7538 u30 30) u64 64),Z2102,Z2102⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z5267,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1381,Z6843,Z1381,Z1381⟩,⟨(R u49 Z2500 49),Z7755,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3465⟩,⟨⟨Z756,Z5448,Z756,Z756⟩,⟨Z1584,(R Z7248 u30 30),Z1584,Z1584⟩,(R u124 Z2665 124),Z3739⟩,⟨⟨Z1017,Z5739,Z1017,Z1017⟩,⟨Z1864,(R Z7360 u16 16),Z1864,Z1864⟩,Z2859,Z4271⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4633 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1197 87),Z6674,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2213 43),(R (R Z7604 u30 30) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z512,Z5294,Z512,Z512⟩,⟨Z1409,Z6872,Z1409,Z1409⟩,⟨(R u113 Z2520 113),(R (R Z7786 u30 30) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3533⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5477,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1617,(R Z7299 u16 16),Z1617,Z1617⟩,(R u113 Z2718 113),Z3825⟩,⟨⟨Z1034,Z5778,Z1034,Z1034⟩,⟨(R u45 Z1892 45),(R Z7392 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2885,Z4343⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5196,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u87 Z1231 87),(R Z6772 u16 16),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R Z7659 u30 30) u64 64),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,(R Z3261 u111 111)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5354,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1477,(R Z7109 u30 30),Z1477,Z1477⟩,⟨(R u113 Z2552 113),(R Z7831 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩,⟨⟨(R Z959 u23 23),Z5662,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7318 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2782 u126 126),Z3879⟩,⟨⟨(R u87 Z1082 87),Z5839,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2018,(R Z7433 u64 64),Z2018,Z2018⟩,(R u62 (R u26 Z2953 26) 62),Z4485⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4500,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1099,(R Z6025 u64 64),Z1099,Z1099⟩,⟨Z2025,(R Z7453 u30 30),Z2025,Z2025⟩,(R u124 Z2986 124)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z5201,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1253 u72 72),Z6779,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u45 Z2300 45),Z7673,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5363,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1490 u30 30),(R Z7140 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2557 113),(R Z7845 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩,⟨⟨(R u87 Z969 87),Z5668,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1742,(R Z7324 u16 16),Z1742,Z1742⟩,Z2787,Z3884⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4552,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1138 70),(R Z6366 u30 30),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u8 Z2056 8),Z7502,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u124 Z3082 124)⟩,⟨⟨Z344,(R Z5250 u102 102),Z344,Z344⟩,⟨(R u26 Z1315 26),(R Z6809 u30 30),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7704 u30 30) u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3397⟩,⟨⟨(R u78 Z709 78),(R Z5391 u102 102),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1518,(R Z7183 u16 16),Z1518,Z1518⟩,Z2647,Z3686⟩,⟨⟨Z1000,Z5713,Z1000,Z1000⟩,⟨(R u107 Z1828 107),(R Z7343 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2834,Z4228⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4607,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1186 87),(R (R Z6597 u30 30) u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7569 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z446 65),Z5273,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R Z6852 u30 30),Z1389,Z1389⟩,⟨(R u113 Z2509 113),(R Z7771 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩,⟨⟨(R Z775 u111 111),Z5457,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1601,(R Z7261 u30 30),Z1601,Z1601⟩,(R u124 Z2672 124),Z3773⟩,⟨⟨Z1023,Z5755,Z1023,Z1023⟩,⟨Z1873,(R (R Z7366 u16 16) u30 30),Z1873,Z1873⟩,Z2869,(R Z4283 u102 102)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z4657,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u8 Z1213 8),Z6742,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2221 43),Z7646,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u107 Z554 107),Z5315,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u12 Z1419 12),(R Z7054 u16 16),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2525 49),(R Z7792 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3578⟩,⟨⟨Z906,Z5488,Z906,Z906⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z7304 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,Z2734,Z3837⟩,⟨⟨Z1039,(R Z5795 u102 102),Z1039,Z1039⟩,⟨Z1955,Z7401,Z1955,Z1955⟩,Z2891,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4516,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1124 70),(R Z6233 u16 16),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2032,(R Z7457 u30 30),Z2032,Z2032⟩,(R u43 Z3016 43)⟩,⟨⟨(R u65 Z233 65),Z5210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1261 26),Z6785,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u45 Z2309 45),(R Z7677 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3318⟩,⟨⟨(R u109 Z657 109),Z5372,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1497,Z7159,Z1497,Z1497⟩,(R u49 Z2579 49),Z3656⟩,⟨⟨Z986,Z5679,Z986,Z986⟩,⟨Z1772,(R Z7330 u16 16),Z1772,Z1772⟩,(R Z2809 u23 23),Z4192⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4560 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1143,(R Z6458 u30 30),Z1143,Z1143⟩,⟨(R u8 Z2065 8),(R Z7511 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u8 Z359 8),Z5257,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1322 26),Z6823,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7735 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3436⟩,⟨⟨Z724,Z5402,Z724,Z724⟩,⟨Z1572,(R Z7193 u30 30),Z1572,Z1572⟩,(R Z2652 u60 60),Z3712⟩,⟨⟨Z1004,Z5724,Z1004,Z1004⟩,⟨Z1849,(R (R Z7352 u16 16) u64 64),Z1849,Z1849⟩,Z2844,Z4240⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1190 87),Z6614,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2177,(R Z7597 u30 30),Z2177,Z2177⟩,(R u109 Z3147 109)⟩,⟨⟨(R u12 Z463 12),Z5279,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1393,Z6857,Z1393,Z1393⟩,⟨(R u113 Z2513 113),(R Z7777 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩,⟨⟨(R u112 Z813 112),(R Z5465 u102 102),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1610,Z7288,Z1610,Z1610⟩,(R u49 Z2682 49),Z3795⟩,⟨⟨Z1027,(R Z5762 u102 102),Z1027,Z1027⟩,⟨Z1882,(R Z7372 u16 16),Z1882,Z1882⟩,Z2877,Z4324⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4677,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1218 8),(R Z6764 u16 16),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2225 43),(R Z7652 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3239⟩,⟨⟨(R Z559 u76 76),(R Z5319 u102 102),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R (R Z7059 u16 16) u30 30),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u49 Z2529 49),Z7803,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩,⟨⟨(R Z931 u90 90),Z5498,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7308 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2750,Z3868⟩,⟨⟨(R Z1063 u23 23),Z5813,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1966 u6 6),Z7408,(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2916,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R Z6246 u16 16),Z1128,Z1128⟩,⟨(R Z2044 u111 111),Z7463,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R Z5214 u102 102),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R Z1301 u90 90),(R Z6792 u64 64),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 Z2322 109),Z7682,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩,⟨⟨(R u109 Z664 109),Z5376,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1506,(R Z7171 u64 64),Z1506,Z1506⟩,(R u113 Z2605 113),Z3672⟩,⟨⟨Z992,(R Z5686 u102 102),Z992,Z992⟩,⟨Z1781,(R (R Z7334 u16 16) u30 30),Z1781,Z1781⟩,Z2818,Z4210⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4574,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1178 87),Z6482,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u112 Z2083 112),(R Z7531 u30 30),(R u112 Z2083 112),(R u112 Z2083 112)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z5261,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1360,Z6833,Z1360,Z1360⟩,⟨(R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112),(R (R Z7740 u30 30) u64 64),(R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112)⟩,Z3462⟩,⟨⟨(R Z749 u16 16),Z5445,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,Z7232,Z1578,Z1578⟩,Z2661,Z3733⟩,⟨⟨Z1008,(R Z5731 u102 102),Z1008,Z1008⟩,⟨Z1859,(R Z7357 u16 16),Z1859,Z1859⟩,Z2852,Z4256⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4624 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1194 87),Z6658,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R (R Z2203 u108 108) u110 110),(R Z7601 u30 30),(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u78 Z492 78),(R Z5286 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1400,Z6869,Z1400,Z1400⟩,⟨(R u113 Z2517 113),(R Z7783 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5472,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1614,(R Z7296 u16 16),Z1614,Z1614⟩,(R u113 Z2712 113),Z3818⟩,⟨⟨Z1031,Z5770,Z1031,Z1031⟩,⟨(R Z1888 u108 108),(R Z7388 u16 16),(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z2881,Z4332⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4718,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1223 u23 23),(R Z6769 u16 16),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2238 107),(R Z7656 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3252⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5326,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u124 Z1457 124),(R Z7065 u16 16),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2549 113),Z7812,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3617⟩,⟨⟨Z936,(R Z5655 u102 102),Z936,Z936⟩,⟨Z1668,(R Z7312 u16 16),Z1668,Z1668⟩,Z2764,Z3876⟩,⟨⟨(R u87 Z1070 87),(R Z5824 u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1996,(R Z7425 u30 30),Z1996,Z1996⟩,(R u113 Z2937 113),(R Z4481 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4538,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z6302,Z1134,Z1134⟩,⟨Z2049,Z7480,Z2049,Z2049⟩,(R u107 Z3042 107)⟩,⟨⟨(R u8 Z309 8),Z5221,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1306,Z6801,Z1306,Z1306⟩,⟨(R u109 Z2326 109),(R Z7697 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5383,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1514,(R Z7176 u16 16),Z1514,Z1514⟩,(R u113 Z2616 113),Z3680⟩,⟨⟨Z996,Z5708,Z996,Z996⟩,⟨(R u107 Z1815 107),(R Z7339 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u87 Z2828 87),Z4218⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4592 u102 102),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u87 Z1182 87),(R Z6578 u30 30),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7552,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z406,Z5268,Z406,Z406⟩,⟨Z1382,(R Z6848 u30 30),Z1382,Z1382⟩,⟨(R u49 Z2505 49),Z7759,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩,⟨⟨Z758,Z5450,Z758,Z758⟩,⟨Z1585,(R Z7257 u30 30),Z1585,Z1585⟩,Z2667,Z3756⟩,⟨⟨Z1018,Z5742,Z1018,Z1018⟩,⟨Z1866,(R (R Z7362 u16 16) u30 30),Z1866,Z1866⟩,(R Z2861 u64 64),Z4272⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4635 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1198 87),Z6678,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2214 43),(R Z7626 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z5297,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1411,Z6875,Z1411,Z1411⟩,⟨(R u113 Z2521 113),(R Z7787 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5480,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1618 87),(R Z7300 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2719 113),Z3826⟩,⟨⟨Z1035,Z5785,Z1035,Z1035⟩,⟨(R u109 Z1930 109),(R Z7393 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2886,Z4346⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5197,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u87 Z1232 87),(R Z6773 u16 16),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2244 43),Z7662,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3262 u111 111)⟩,⟨⟨Z618,(R Z5355 u102 102),Z618,Z618⟩,⟨Z1480,Z7114,Z1480,Z1480⟩,⟨(R u113 Z2553 113),Z7833,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩,⟨⟨Z960,Z5663,Z960,Z960⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7320 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2783 u102 102),Z3880⟩,⟨⟨(R u87 Z1083 87),Z5842,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2020,(R Z7435 u30 30),Z2020,Z2020⟩,(R u26 Z2956 26),Z4486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26343 ok26343)
