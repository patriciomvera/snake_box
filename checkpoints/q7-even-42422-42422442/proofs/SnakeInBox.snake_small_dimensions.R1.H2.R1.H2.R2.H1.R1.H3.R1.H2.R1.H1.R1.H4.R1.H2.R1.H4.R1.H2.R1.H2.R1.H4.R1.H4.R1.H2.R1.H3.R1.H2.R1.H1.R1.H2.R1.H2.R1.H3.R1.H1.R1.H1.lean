import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s26329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600815242275805528080) (lf 57349) (lf 57349)) (node (lf 88521357598865) (lf 1098966279136378888) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325151) (lf 846770193803214890) (lf 17114325151) (lf 17114325151)) (lf 1892559)) (node (node (lf 110511187370119) (lf 100066161770526) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128485) (lf 6936723446222775697420) (lf 57727649128485) (lf 57727649128485)) (lf 100344237589254090412032012) (lf 2089211)) (node (node (lf 113811198713999) (lf 113263120072776) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189365801) (lf 6567779561946705330196) (lf 26941189365801) (lf 26941189365801)) (lf 2023647) (lf 3178801)) (node (node (lf 1237015) (lf 14161281072) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 882808891795603516) (lf 34638441930791) (lf 34638441930791)) (lf 14832804045) (lf 3285391))) (node (node (node (lf 1335435) (lf 8265042144118633463824) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 765686708812726280) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 103359462211632) (lf 125907840344261) (lf 125907840344261)) (lf 8121131093)) (node (node (lf 7379454317793767399558) (lf 109962437656616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884478223274941366282) (lf 76972793659404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13893197967) (lf 3219847)) (node (node (lf 26939175854089) (lf 139652204838996) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602945179827) (lf 801722102901522452) (lf 133602945179827) (lf 133602945179827)) (lf 15101272277) (lf 3162431)) (node (node (lf 31337759301641) (lf 122606553006116) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136297) (lf 6936741473815424745508) (lf 66524279136297) (lf 66524279136297)) (lf 123709958095008) (lf 3408255))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1098953083654373384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 1098981670956531768) (lf 15503794375) (lf 15503794375)) (lf 1103514964915290292)) (node (node (lf 24740957921293) (lf 116559775957036) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350157) (lf 1098955282677628940) (lf 33538393350157) (lf 33538393350157)) (lf 1990867) (lf 3277077)) (node (node (lf 79724123619464) (lf 122604674154504) (lf 79724123619464) (lf 79724123619464)) (node (lf 29140480991253) (lf 90170691289124) (lf 29140480991253) (lf 29140480991253)) (lf 679963) (lf 3440973)) (node (node (lf 2080612379) (lf 14965735472) (lf 2080612379) (lf 2080612379)) (node (lf 12819259563) (lf 1098968476816965668) (lf 12819259563) (lf 12819259563)) (lf 1089997568963264674) (lf 11544059948))) (node (node (node (lf 13355835527) (lf 12080021532) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 765699906978791436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 118760746303684) (lf 8121147449)) (node (node (lf 1171471) (lf 109963242962996) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 1098956382188994574) (lf 34637904994343) (lf 34637904994343)) (lf 974937) (lf 3522847)) (node (node (lf 83417800140907063963435012) (lf 1099000914021089292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 882798996190953514) (lf 99517816152213) (lf 99517816152213)) (lf 1663131) (lf 3359067)) (node (node (lf 10551960965571011592206) (lf 630578717843881992) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 91266444886054) (lf 4094009373) (lf 4094009373)) (lf 2023655) (lf 15033983072)))) (node (node (node (node (lf 548875) (lf 95667175669776) (lf 548875) (lf 548875)) (node (lf 88521290481808) (lf 738665109437841416) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019320927797406) (lf 882798992432857130) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1695919)) (node (node (lf 110510650499205) (lf 116558836432926) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339370061833) (lf 6567806579146423091212) (lf 31339370061833) (lf 31339370061833)) (lf 13758980293) (lf 958525)) (node (node (lf 113810124955783) (lf 139651399532616) (lf 113810124955783) (lf 113810124955783)) (node (lf 11215841098488869093392) (lf 738671708118220820) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 2023575) (lf 3195187)) (node (node (lf 10268893331) (lf 122608164274236) (lf 10268893331) (lf 10268893331)) (node (lf 105015642742935) (lf 104464342908990) (lf 105015642742935) (lf 105015642742935)) (lf 1040479) (lf 3252619))) (node (node (node (lf 1089541) (lf 1116976278524887064) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 74772159791112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 107759119401008) (lf 125908377247941) (lf 125908377247941)) (lf 112434528969722038816768052)) (node (node (lf 2885787659) (lf 123156577386536) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 9002812825677532119052) (lf 11611234443) (lf 11611234443)) (lf 53331750412365) (lf 3547567)) (node (node (lf 44531361882121) (lf 9372063005305799114848) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 882786895388934164) (lf 12282388627) (lf 12282388627)) (lf 15101272265) (lf 3178821)) (node (node (lf 10330573028832560988180) (lf 122606686961702) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279021593) (lf 90163711967268) (lf 66524279021593) (lf 66524279021593)) (lf 876647) (lf 3539327))) (node (node (node (lf 11074183301) (lf 819741997224149020) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 639588116121894924) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 134148204068920) (lf 1646665) (lf 1646665)) (lf 8523800631)) (node (node (lf 80999653353768227677749252) (lf 98967723868206) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234469) (lf 87970460139534) (lf 11611234469) (lf 11611234469)) (lf 102762974726248130400632900) (lf 3473689)) (node (node (lf 3422724115) (lf 122606285062156) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 882795697656070180) (lf 33538930286613) (lf 33538930286613)) (lf 1827037) (lf 3440975)) (node (node (lf 1269907) (lf 122608297689136) (lf 1269907) (lf 1269907)) (node (lf 12013887643) (lf 9002857874867945439268) (lf 12013887643) (lf 12013887643)) (lf 7047258149) (lf 13087703092))) (node (node (node (lf 1122313) (lf 13422362652) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 882793497290637324) (lf 26940786663461) (lf 26940786663461)) (lf 118760746303624) (lf 66528306077753)) (node (node (lf 43432789811215) (lf 123157382692916) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142112670088899641358) (lf 846754802251038734) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 581655) (lf 3260709)) (node (node (lf 117108257235091) (lf 1004396184921784334) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460773) (lf 10737877040) (lf 134702859460773) (lf 134702859460773)) (lf 6510321749) (lf 3375457)) (node (node (lf 86441664369572064459407374) (lf 630578719991365640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 9002866883166711824422) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 17047249022)))) (node (node (node (node (lf 1204357) (lf 9150404794865009737744) (lf 1204357) (lf 1204357)) (node (lf 123156108083344) (lf 738665112659066888) (lf 123156108083344) (lf 123156108083344)) (node (lf 1663171) (lf 97861903990832) (lf 1663171) (lf 1663171)) (lf 1990771)) (node (node (lf 92919001391241) (lf 94569274638376) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 765688909446594572) (lf 92919941079177) (lf 92919941079177)) (lf 14832738445) (lf 8523800639)) (node (node (lf 7600842263877932630150) (lf 136353133035596) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1369121227842846736) (lf 765693303735009300) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 5973385289) (lf 3424567)) (node (node (lf 10671546515) (lf 14966587496) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161174) (lf 134151156957288) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 2089183) (lf 3187075))) (node (node (node (lf 2483134469) (lf 95667712540696) (lf 2483134469) (lf 2483134469)) (node (lf 125905692598437) (lf 74772159856648) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 97863514652722) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136905641205973)) (node (node (lf 11476770955) (lf 6641611587432091074604) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 1098955282677432332) (lf 26941055131685) (lf 26941055131685)) (lf 53331750412305) (lf 3293453)) (node (node (lf 10035389073414974177288) (lf 1004393985495842824) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 846758099175309332) (lf 1482805) (lf 1482805)) (lf 14564270233) (lf 3342661)) (node (node (lf 88520954929289) (lf 116009885696042) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819341491) (lf 1098968476816900132) (lf 12819341491) (lf 12819341491)) (lf 1892581) (lf 10939990040))) (node (node (node (lf 1105927) (lf 954849988058529820) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 639588118269378572) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874309) (lf 103361072988220) (lf 57729796874309) (lf 57729796874309)) (lf 16712130743)) (node (node (lf 112709673787525) (lf 112161863598126) (lf 112709673787525) (lf 112709673787525)) (node (lf 12684992677) (lf 6936714440123032567822) (lf 12684992677) (lf 12684992677)) (lf 134705007206549) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 950352989259120652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 91270202916902) (lf 64325255864341) (lf 64325255864341)) (lf 1810587) (lf 3391829)) (node (node (lf 33537050976269) (lf 14965932080) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004373065187482) (lf 6936741474914936373286) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 2007269) (lf 13423370312))) (node (node (node (lf 40134926082057) (lf 15033171996) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 738667307924226060) (lf 31339370061863) (lf 31339370061863)) (lf 13893214411) (lf 136905708437720)) (node (node (lf 87420906365067) (lf 109963377180726) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105904783) (lf 87970862727188) (lf 105015105904783) (lf 105015105904783)) (lf 1827033) (lf 3211559)) (node (node (lf 117110136316053) (lf 122606285127700) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098981675319574692) (lf 134151156957232) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 6241820749) (lf 3514795)) (node (node (lf 105014166282383) (lf 6936615357632695353352) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216607263) (lf 846770192460939306) (lf 69823216607263) (lf 69823216607263)) (lf 108807751456828358694338600) (lf 9663905808)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 747672310303211528) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 5369167920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443662515)) (node (node (lf 6198790635083801870468) (lf 7600842277067709333544) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342758024) (lf 846753699786522636) (lf 11342758024) (lf 11342758024)) (lf 100948774286038799349235726) (lf 1040481)) (node (node (lf 1187857) (lf 136353267253326) (lf 1187857) (lf 1187857)) (node (lf 11289920813158069854242) (lf 846758097833033748) (lf 11289920813158069854242) (lf 11289920813158069854242)) (lf 6510288921) (lf 3277113)) (node (node (lf 12282159239) (lf 122606552743972) (lf 12282159239) (lf 12282159239)) (node (lf 31339772813353) (lf 747687705076613156) (lf 31339772813353) (lf 31339772813353)) (lf 123709890961569) (lf 3441021))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 846751503716155400) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198343) (lf 97863514849330) (lf 5302198343) (lf 5302198343)) (lf 1117027414004498644)) (node (node (lf 13624270987) (lf 100067101294636) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 9002857861673805905932) (lf 24741897609229) (lf 24741897609229)) (lf 53331750363153) (lf 3457297)) (node (node (lf 88520417992841) (lf 122604673761288) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325255864371) (lf 882786896194338836) (lf 64325255864371) (lf 64325255864371)) (lf 1007709) (lf 3457353)) (node (node (lf 972865490711134356) (lf 116009885892650) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12685041819) (lf 9002812838871671652388) (lf 12685041819) (lf 12685041819)) (lf 1990887) (lf 139651063988252))) (node (node (node (lf 9597689991) (lf 1144006672784883740) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 666609713886167052) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877828) (lf 107759119499332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 17114783927)) (node (node (lf 7527046280383705464964) (lf 136351119769646) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 765690007347609614) (lf 1433647) (lf 1433647)) (lf 9003002018649834406036) (lf 3408159)) (node (node (lf 46731190542357) (lf 1004406080392364044) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 91270203375654) (lf 64324987297813) (lf 64324987297813)) (lf 1728715) (lf 3539285)) (node (node (lf 10478164998020038606860) (lf 122608163618876) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 91266444820518) (lf 1548349) (lf 1548349)) (lf 16443547813) (lf 13826023502))) (node (node (node (lf 79791760605869320014209028) (lf 92369580261406) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 738667310071709708) (lf 57728185999399) (lf 57728185999399)) (lf 1679437) (lf 16712122584)) (node (node (lf 96216999387271) (lf 123157516910646) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819226791) (lf 87970862989332) (lf 12819226791) (lf 12819226791)) (lf 1728711) (lf 3162411)) (node (node (lf 954862087250813074) (lf 122606553661476) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499191) (lf 103364830920760) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3211625)) (node (node (lf 8191210140627843104918) (lf 87970057486344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 1098971775351783466) (lf 12819292319) (lf 12819292319)) (lf 1876141) (lf 6420223621556246741008))))) (node (node (node (node (node (lf 90119) (lf 8264898028930557345808) (lf 90119) (lf 90119)) (node (lf 123705863954585) (lf 6125057697579801018376) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015642808479) (lf 846770195413827626) (lf 105015642808479) (lf 105015642808479)) (lf 1892527)) (node (node (lf 110512261111943) (lf 109961766567966) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833158153) (lf 7231871351402665394188) (lf 31338833158153) (lf 31338833158153)) (lf 12248998395249496195084) (lf 2056435)) (node (node (lf 96217938911371) (lf 116561655005256) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189365777) (lf 738671706507608084) (lf 26941189365777) (lf 26941189365777)) (lf 1826967) (lf 3211569)) (node (node (lf 2080579607) (lf 14966587440) (lf 2080579607) (lf 2080579607)) (node (lf 65425170178103) (lf 103364831084604) (lf 65425170178103) (lf 65425170178103)) (lf 123160135106764) (lf 3482023))) (node (node (node (lf 1597579) (lf 9150539902853831098384) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 74770549178376) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 103361072824368) (lf 125908377215173) (lf 125908377215173)) (lf 8121131061)) (node (node (lf 7379454317793767399556) (lf 112161460944936) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10994736873683535806474) (lf 1098955282677366796) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 13893165199) (lf 3252619)) (node (node (lf 44531361898505) (lf 136354475212896) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 9002812830075578630164) (lf 12148170899) (lf 12148170899)) (lf 14564368585) (lf 3211583)) (node (node (lf 31337759285257) (lf 122606553202724) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 765702101975515172) (lf 66524279136281) (lf 66524279136281)) (lf 123709958062240) (lf 3441023))) (node (node (node (lf 10000375941) (lf 136349643374616) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 720654015100207116) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 1098982770468175928) (lf 13490512007) (lf 13490512007)) (lf 1117027413064843444)) (node (node (lf 42333143965709) (lf 123156845821996) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124849165) (lf 6936642382528994508814) (lf 33538124849165) (lf 33538124849165)) (lf 1728659) (lf 3375385)) (node (node (lf 87970662170764) (lf 639588118470705164) (lf 87970662170764) (lf 87970662170764)) (node (lf 64324987412517) (lf 801730904363253796) (lf 64324987412517) (lf 64324987412517)) (lf 614427) (lf 3457357)) (node (node (lf 10671579283) (lf 103359663538224) (lf 10671579283) (lf 10671579283)) (node (lf 12819259547) (lf 7231970443788607258660) (lf 12819259547) (lf 12819259547)) (lf 1876069) (lf 13087637548))) (node (node (node (lf 11208417415) (lf 1116991671687872540) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 87970325856268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 972888033719779464) (lf 66528440295481)) (node (node (lf 17043571204107) (lf 112162266251316) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189316623) (lf 78070694739982) (lf 26941189316623) (lf 26941189316623)) (lf 729111) (lf 3178789)) (node (node (lf 83418980840614172431630340) (lf 122606285078542) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 93469226434602) (lf 134702322573477) (lf 134702322573477)) (lf 2056347) (lf 3391835)) (node (node (lf 10551960982613777399830) (lf 630578718380752904) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1423171020843745308) (lf 7231970444888118886438) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 1892551) (lf 16644333688)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965710602256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123156108132504) (lf 6936714436824497684488) (lf 123156108132504) (lf 123156108132504)) (node (lf 565315) (lf 93465468338218) (lf 565315) (lf 565315)) (lf 17114652847)) (node (node (lf 92919001325701) (lf 123155906297886) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728186064937) (lf 765688906225369100) (lf 57728186064937) (lf 57728186064937)) (lf 13758980237) (lf 761917)) (node (node (lf 113811198828687) (lf 113263388508236) (lf 113811198828687) (lf 113811198828687)) (node (lf 1369121227842879528) (lf 9002749779680795328532) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9076798002143725928598) (lf 3227955)) (node (node (lf 10671562903) (lf 122608298491966) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322663) (lf 107762877595716) (lf 135802505322663) (lf 135802505322663)) (lf 778271) (lf 3408249))) (node (node (node (lf 2483101701) (lf 86871619387416) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 74773770403848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 6979977264) (lf 125908377182341) (lf 125908377182341)) (lf 136905641320661)) (node (node (lf 2885804043) (lf 136350717116456) (lf 2885804043) (lf 2885804043)) (node (lf 11745452171) (lf 846753699786588172) (lf 11745452171) (lf 11745452171)) (lf 44535523155985) (lf 3293449)) (node (node (lf 44533509398541) (lf 1004379691844468744) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308953267) (lf 81369229623316) (lf 16308953267) (lf 16308953267)) (lf 16711950553) (lf 3195205)) (node (node (lf 84628054252196339615170568) (lf 116009885630506) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11511025036863824265240) (lf 846766893926055972) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 942183) (lf 756694357259911184))) (node (node (node (lf 13221666949) (lf 10603446300) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 6567680478356856487948) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 9002866895261339729980) (lf 40136939708425) (lf 40136939708425)) (lf 16712130803)) (node (node (lf 81000834017446539126980612) (lf 100067235512366) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12684992683) (lf 846764700405825550) (lf 12684992683) (lf 12684992683)) (lf 102762089264516544363790356) (lf 3522841)) (node (node (lf 10134659219) (lf 950349690724188172) (lf 10134659219) (lf 10134659219)) (node (lf 64325524332597) (lf 90170691551268) (lf 64325524332597) (lf 64325524332597)) (lf 1810643) (lf 3457359)) (node (node (lf 1269899) (lf 116011630624816) (lf 1269899) (lf 1269899)) (node (lf 16845791403) (lf 882795692287361060) (lf 16845791403) (lf 16845791403)) (lf 7852564549) (lf 12215148598))) (node (node (node (lf 22541666230281) (lf 13690830876) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 87970326118412) (lf 31338833174565) (lf 31338833174565)) (lf 118760746287240) (lf 8121032761)) (node (node (lf 43433863553039) (lf 136351522422836) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105904807) (lf 855761999895183374) (lf 105015105904807) (lf 105015105904807)) (lf 974871) (lf 3309861)) (node (node (lf 117110136283283) (lf 122605076348942) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 103364830920752) (lf 134702859460757) (lf 134702859460757)) (lf 6510321741) (lf 3408225)) (node (node (lf 88521357615247) (lf 720654014831771656) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638307647519) (lf 91266445082662) (lf 34638307647519) (lf 34638307647519)) (lf 66527500509225) (lf 1008919577168183374)))) (node (node (node (node (lf 1335429) (lf 109960827043856) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 747672308155727880) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 97863514603568) (lf 1613893) (lf 1613893)) (lf 7852679219)) (node (node (lf 110511187435657) (lf 7822194198753371848744) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919873962120) (lf 9002776796880513089548) (lf 92919873962120) (lf 92919873962120)) (lf 990904631520952460) (lf 14093884496544902398014)) (node (node (lf 7600842271574581174410) (lf 139651667968076) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1369121227708629008) (lf 6936741465019331723284) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 8120901717) (lf 3522871)) (node (node (lf 12282159251) (lf 134155385176180) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 747687701318516772) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1826975) (lf 3219847))) (node (node (node (lf 4630618117) (lf 98966247473176) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 74773770469384) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 1098976173398360114) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136905641205941)) (node (node (lf 13624254603) (lf 95669054717996) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350187) (lf 7231970430594467725324) (lf 33538393350187) (lf 33538393350187)) (lf 53331750395977) (lf 3293455)) (node (node (lf 10035389090457605750796) (lf 950352988990685192) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 33538930286643) (lf 9002857866071852417044) (lf 33538930286643) (lf 33538930286643)) (lf 16711884953) (lf 3375433)) (node (node (lf 88520954912905) (lf 950362886877184042) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819341483) (lf 801730897383931940) (lf 12819341483) (lf 12819341483)) (lf 1990885) (lf 13087473688))) (node (node (node (lf 1006706695) (lf 1116979577059786780) (lf 1006706695) (lf 1006706695)) (node (lf 127005338443943) (lf 639588119879991308) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120437257) (lf 1098981670956695612) (lf 44535120437257) (lf 44535120437257)) (lf 17114783987)) (node (node (lf 112711552868493) (lf 113261375242286) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185293) (lf 6936723447322287325198) (lf 11611185293) (lf 11611185293)) (lf 134704470204565) (lf 3473693)) (node (node (lf 1220629) (lf 116007872364556) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 91270202982438) (lf 33538661720085) (lf 33538661720085)) (lf 1827019) (lf 3424597)) (node (node (lf 10478020865789331144716) (lf 14966128688) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126004373065121946) (lf 91263223595046) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 1876165) (lf 13691543628))) (node (node (node (lf 79790579942186610048679940) (lf 16643981340) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 6567779557548658819084) (lf 26940786663433) (lf 26940786663433)) (lf 13758980235) (lf 16712122612)) (node (node (lf 96216999387275) (lf 112162400469046) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819226795) (lf 801728704534691860) (lf 12819226795) (lf 12819226795)) (lf 1777863) (lf 3227943)) (node (node (lf 117110136283269) (lf 950352989795991572) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319574676) (lf 97867272749106) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 761941) (lf 3539297)) (node (node (lf 105014032031887) (lf 639585919246123016) (lf 105014032031887) (lf 105014032031887)) (node (lf 1432179319744348190) (lf 882798990016774186) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 13282196222757367775272) (lf 927820693310242832)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 747672311913824264) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 6979780656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577880243)) (node (node (lf 7379382255801213173892) (lf 8264925063722461151272) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342741640) (lf 855760899175481356) (lf 11342741640) (lf 11342741640)) (lf 12322848423588720623630) (lf 8523817057)) (node (node (lf 9346855575561) (lf 139651802185806) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 801722101290909716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8120901705) (lf 3178813)) (node (node (lf 6715326495144419672198) (lf 122606552809508) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 765702099828031524) (lf 31339772813337) (lf 31339772813337)) (lf 123709958095064) (lf 3506557))) (node (node (node (lf 9463472261) (lf 112160387203096) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 855758701360300040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6912811079) (lf 1098976173398753330) (lf 6912811079) (lf 6912811079)) (lf 1117027414004498612)) (node (node (lf 13624500363) (lf 109962706092076) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898317) (lf 855760900383555596) (lf 33538124898317) (lf 33538124898317)) (lf 696403) (lf 3522833)) (node (node (lf 88520417976457) (lf 116007604191240) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538661834789) (lf 1098959680724140052) (lf 33538661834789) (lf 33538661834789)) (lf 761883) (lf 3539273)) (node (node (lf 972861642219094152) (lf 116009886089258) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845873331) (lf 846766893926121508) (lf 16845873331) (lf 16845873331)) (lf 1892547) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 11543085084) (lf 11208302727) (lf 11208302727)) (node (lf 127005875298439) (lf 6936642381429482881036) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135164195684672269221896) (lf 1098986069003206724) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577781943)) (node (node (lf 918828891648401546) (lf 139649654702126) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189349415) (lf 78069084061710) (lf 26941189349415) (lf 26941189349415)) (lf 9002984002601856041108) (lf 3440927)) (node (node (lf 46730922074117) (lf 116007872626700) (lf 46730922074117) (lf 46730922074117)) (node (lf 103915996995749) (lf 93469226172458) (lf 103915996995749) (lf 103915996995749)) (lf 2056403) (lf 3359063)) (node (node (lf 85837127663780156267462668) (lf 5239505895649074839560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33538661785629) (lf 1098969576328527910) (lf 33538661785629) (lf 33538661785629)) (lf 15369543845) (lf 14228414548))) (node (node (node (lf 84122371432583) (lf 94568603549726) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 738667311682322444) (lf 57727112241161) (lf 57727112241161)) (lf 42336231399437) (lf 16712106200)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (node (lf 11745419407) (lf 87970863185940) (lf 11745419407) (lf 11745419407)) (lf 2023635) (lf 3195179)) (node (node (lf 7822230218758660702340) (lf 122606687879206) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638441930803) (lf 10738073656) (lf 34638441930803) (lf 34638441930803)) (lf 761885) (lf 3228009)) (node (node (lf 8191210140627843104910) (lf 846764700003172360) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 801734199140040746) (lf 17114325175) (lf 17114325175)) (lf 1679533) (lf 92368640737296))))) (node (node (node (node (node (lf 155655) (lf 6420241635954756255760) (lf 155655) (lf 155655)) (node (lf 123705863954577) (lf 6272631650169745866760) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551833759) (lf 9002857878166480322602) (lf 140200551833759) (lf 140200551833759)) (lf 2089167)) (node (node (lf 84122371432581) (lf 112160789856286) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999397) (lf 747674509326467084) (lf 57728185999397) (lf 57728185999397)) (lf 12249052440094493458444) (lf 1007677)) (node (node (lf 113810124955787) (lf 123158724870216) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189333009) (lf 6936714443421567451156) (lf 26941189333009) (lf 26941189333009)) (lf 2023623) (lf 3244337)) (node (node (lf 3691192343) (lf 14966587448) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 103364831281212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 794719) (lf 3178869))) (node (node (node (lf 1597587) (lf 711652306021744664) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 846751500763267080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853765) (lf 1098981670956531760) (lf 117111478853765) (lf 117111478853765)) (lf 66528305913909)) (node (node (lf 1138699) (lf 113260972589096) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 801717703244398604) (lf 11745468587) (lf 11745468587)) (lf 999912930287337614) (lf 3260675)) (node (node (lf 44533509398543) (lf 139653010145376) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308936883) (lf 846758097833099284) (lf 16308936883) (lf 16308936883)) (lf 16711885013) (lf 3350935)) (node (node (lf 10330428896601853558792) (lf 950352991003951142) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638497305) (lf 765702103586127908) (lf 31339638497305) (lf 31339638497305)) (lf 843877) (lf 3473791))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 6051171644292049518604) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165191) (lf 107759119401016) (lf 13893165191) (lf 13893165191)) (lf 2023543)) (node (node (lf 42334217707533) (lf 136350985551916) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059301) (lf 666610815545278478) (lf 103915460059301) (lf 103915460059301)) (lf 1744981) (lf 3408153)) (node (node (lf 87970662170760) (lf 1004380791624548364) (lf 87970662170760) (lf 87970662170760)) (node (lf 64324987412501) (lf 90170691354660) (lf 64324987412501) (lf 64324987412501)) (lf 1007643) (lf 3359055)) (node (node (lf 10671579275) (lf 116011093688368) (lf 10671579275) (lf 10671579275)) (node (lf 12819194011) (lf 846766895268331556) (lf 12819194011) (lf 12819194011)) (lf 7852597349) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 12214255644) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 87970325921804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 110514207752328) (lf 8121131113)) (node (node (lf 17043571204103) (lf 113261777895476) (lf 17043571204103) (lf 17043571204103)) (node (lf 34637904994319) (lf 7231970431693979353102) (lf 34637904994319) (lf 34637904994319)) (lf 680007) (lf 3195173)) (node (node (lf 83418980840616371454885892) (lf 1004393985898496014) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 93469226631210) (lf 134702322573461) (lf 134702322573461)) (lf 9224371956932425629850) (lf 3440987)) (node (node (lf 10551960982613777399822) (lf 6936606350433440595976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 846767994779959334) (lf 12685058221) (lf 12685058221)) (lf 1892519) (lf 16644595832)))) (node (node (node (node (lf 1106053) (lf 9150395787665754980368) (lf 1106053) (lf 1106053)) (node (lf 123156108132496) (lf 7231862342004387381256) (lf 123156108132496) (lf 123156108132496)) (node (lf 1614019) (lf 1098971775352242218) (lf 1614019) (lf 1614019)) (lf 17114456239)) (node (node (lf 110511187370117) (lf 136350046027806) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128457) (lf 6936741460621285212172) (lf 57727649128457) (lf 57727649128457)) (lf 14832738501) (lf 1711434936395464764)) (node (node (lf 6420178585566483398790) (lf 116561923440716) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215841098488869093392) (lf 747678905762365460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1777753) (lf 3277107)) (node (node (lf 10268893319) (lf 122608701145156) (lf 10268893319) (lf 10268893319)) (node (lf 855784546461073558) (lf 10738270288) (lf 855784546461073558) (lf 855784546461073558)) (lf 1843423) (lf 3424633))) (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 801715505831755784) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 846774590507515954) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136905641320629)) (node (node (lf 9597722763) (lf 139649252048936) (lf 9597722763) (lf 9597722763)) (node (lf 783720904639398026) (lf 76971183112204) (lf 783720904639398026) (lf 783720904639398026)) (lf 53331750412361) (lf 3326217)) (node (node (lf 44533509398537) (lf 122606285029384) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308920467) (lf 1098959680723943444) (lf 16308920467) (lf 16308920467)) (lf 15101272217) (lf 3260741)) (node (node (lf 10330573028832560988168) (lf 122606955397162) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511308765289750364200) (lf 90165322580004) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 942187) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 900806791724777500) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 639588116658765836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 882808886426894396) (lf 44535120453641) (lf 44535120453641)) (lf 17114800375)) (node (node (lf 95117487743115) (lf 7822239238048180518958) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234445) (lf 87970460336142) (lf 11611234445) (lf 11611234445)) (lf 102762974726248130400632852) (lf 3375389)) (node (node (lf 10403094675) (lf 1004392886252634124) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 90170691747876) (lf 31339638464533) (lf 31339638464533)) (lf 1810635) (lf 3539279)) (node (node (lf 15944730714125) (lf 122608700391472) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295240175770) (lf 882795693897973796) (lf 855787295240175770) (lf 855787295240175770)) (lf 7852564517) (lf 13087719478))) (node (node (node (lf 40133852274697) (lf 13825064988) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 87970326315020) (lf 22542605918217) (lf 22542605918217)) (lf 1663051) (lf 8120901689)) (node (node (lf 43433863667727) (lf 139650057355316) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218744414351) (lf 1098956382189256718) (lf 96218744414351) (lf 96218744414351)) (lf 103367511432038938879508502) (lf 3326245)) (node (node (lf 99516071190661) (lf 78070896263182) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 10738073648) (lf 134702322458773) (lf 134702322458773)) (lf 794717) (lf 3440993)) (node (node (lf 105014166282395) (lf 6272532570977943535624) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216672815) (lf 801734195516145706) (lf 69823216672815) (lf 69823216672815)) (lf 13282196222757368004648) (lf 83572547584016)))) (node (node (node (node (lf 1597573) (lf 112159850332176) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 747672308692598792) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1098976173398310960) (lf 46734412161093) (lf 46734412161093)) (lf 16577896691)) (node (node (lf 110512261177481) (lf 9150359772062875484200) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342758052) (lf 801717702841729036) (lf 11342758052) (lf 11342758052)) (lf 1695823) (lf 1148555360443547838)) (node (node (lf 7600842271574581174406) (lf 116562057658446) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466419) (lf 801722100888240148) (lf 1466419) (lf 1466419)) (lf 5973385241) (lf 3178809)) (node (node (lf 10671546503) (lf 950352990869733412) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220062870) (lf 747687701855387684) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1843297) (lf 3375485))) (node (node (node (lf 2483200005) (lf 7379508360984463310872) (lf 2483200005) (lf 2483200005)) (node (lf 125906229469349) (lf 7231970428395444469768) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 9002857882564526833714) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905641074869)) (node (node (lf 10403045515) (lf 9150368781461153497132) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131661) (lf 846753701128798220) (lf 26941055131661) (lf 26941055131661)) (lf 44535388905489) (lf 3375377)) (node (node (lf 79724190736521) (lf 1004396184519131144) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579237) (lf 855765298430066708) (lf 31339638579237) (lf 31339638579237)) (lf 9150593986187708924056) (lf 3408201)) (node (node (lf 119307817394313) (lf 950363986388828202) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819341467) (lf 6936777502612443775012) (lf 12819341467) (lf 12819341467)) (lf 1876163) (lf 1335324))) (node (node (node (lf 2617319431) (lf 11274616860) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 9002650696090946486284) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 1098981670956892220) (lf 57729259970569) (lf 57729259970569)) (lf 16577880247)) (node (node (lf 774698310208405636) (lf 116559910174766) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12684992653) (lf 765690005200125966) (lf 12684992653) (lf 12684992653)) (lf 9003002018649834406084) (lf 3522845)) (node (node (lf 15944596496389) (lf 122604942131212) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325524299813) (lf 846768000148668454) (lf 64325524299813) (lf 64325524299813)) (lf 2056415) (lf 3473749)) (node (node (lf 10478164980977407000588) (lf 134155384815664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126003272882405530) (lf 846767993437683750) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 1876133) (lf 13691805772))) (node (node (node (lf 79791760605864921497911300) (lf 17046683676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 738667308461096972) (lf 57727649128487) (lf 57727649128487)) (lf 13893197963) (lf 136905708437720)) (node (node (lf 113809185431691) (lf 113261912113206) (lf 113809185431691) (lf 113809185431691)) (node (lf 11745452175) (lf 87970862792724) (lf 11745452175) (lf 11745452175)) (lf 2023641) (lf 3309863)) (node (node (lf 810731505810817156) (lf 122605479002132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 97867272945714) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6241820701) (lf 3162467)) (node (node (lf 105014031999119) (lf 666607517010395144) (lf 105014031999119) (lf 105014031999119)) (node (lf 1432213954964668446) (lf 93463857463338) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 13282196222757233557544) (lf 6198817656675055681552)))) (node (node (node (node (lf 1597575) (lf 136349106503696) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 765686706665242632) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 134148203675696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9224480056519836713138)) (node (node (lf 7379454313395251101828) (lf 98967321215016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994466657705893576714) (lf 882782497342357516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 12322848423588720590862) (lf 991329)) (node (node (lf 26939175854093) (lf 123159530176596) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289920812058490978322) (lf 6936777493816350752788) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 5973286937) (lf 3244349)) (node (node (lf 1253401) (lf 950362886474530852) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 6567806592340562624548) (lf 66524279136309) (lf 66524279136309)) (lf 1013431976714764448) (lf 3359103))) (node (node (node (lf 10000343173) (lf 113259898847256) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 882780299124572168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528711) (lf 882808885621522488) (lf 4899528711) (lf 4899528711)) (lf 1117027414004367540)) (node (node (lf 7453250302387237781643) (lf 112161729380396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 882782498147827724) (lf 33538393350181) (lf 33538393350181)) (lf 1745107) (lf 3178773)) (node (node (lf 720655664502898824) (lf 74773166686216) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661834773) (lf 747687708834709540) (lf 33538661834773) (lf 33538661834773)) (lf 778267) (lf 3375437)) (node (node (lf 972865490711134344) (lf 122606955855914) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12684976283) (lf 90165322645540) (lf 12684976283) (lf 12684976283)) (lf 1990851) (lf 13087522846))) (node (node (node (lf 13355786375) (lf 11677319196) (lf 13355786375) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 666609716033650700) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 99135754527527676485877768) (lf 9372063017957968363702)) (node (node (lf 918828891447050372) (lf 8265069182209072152622) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994347) (lf 846754799298150414) (lf 34637904994347) (lf 34637904994347)) (lf 9003002017000365523092) (lf 3473695)) (node (node (lf 46732801155093) (lf 122604942393356) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995733) (lf 93469226237994) (lf 103915996995733) (lf 103915996995733)) (lf 1728667) (lf 3408215)) (node (node (lf 10478164998020038557708) (lf 720652915320127496) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094074925) (lf 801731996895559718) (lf 4094074925) (lf 4094074925)) (lf 1892455) (lf 14228676692))) (node (node (node (lf 92918464454791) (lf 95668115193886) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061861) (lf 9002749775282748817420) (lf 31339370061861) (lf 31339370061861)) (lf 44535388872717) (lf 1040507)) (node (node (lf 96217938927759) (lf 139650191573046) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819226767) (lf 1098966279941685268) (lf 12819226767) (lf 12819226767)) (lf 1728663) (lf 3244331)) (node (node (lf 954862087049461892) (lf 116009886548010) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796967) (lf 10738270264) (lf 31339772796967) (lf 31339772796967)) (lf 15101305045) (lf 3309929)) (node (node (lf 8191210140627843072142) (lf 87970057682952) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 846770192461004842) (lf 12819226783) (lf 12819226783)) (lf 15302492332) (lf 7379454313390888255504))))) (node (node (node (node (node (lf 155659) (lf 94567664025616) (lf 155659) (lf 155659)) (node (lf 123705863905425) (lf 738665108900970504) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551768223) (lf 882798990822244394) (lf 140200551768223) (lf 140200551768223)) (lf 2089135)) (node (node (lf 92918464454789) (lf 113260301500446) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112224777) (lf 765688905688498188) (lf 57727112224777) (lf 57727112224777)) (lf 12249052440094493409292) (lf 8255348797)) (node (node (lf 96217938911367) (lf 136352864600136) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941055115281) (lf 7231862348601457147924) (lf 26941055115281) (lf 26941055115281)) (lf 1630359) (lf 3162419)) (node (node (lf 3691241495) (lf 116011094507580) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 104464342712382) (lf 105015642841255) (lf 105015642841255)) (lf 778319) (lf 3277173))) (node (node (node (lf 7158066364012550996100) (lf 10200776728) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 882780298319101960) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125907571875973) (lf 107757508788272) (lf 125907571875973) (lf 125907571875973)) (lf 7852433461)) (node (node (lf 1006739467) (lf 116559507521576) (lf 1006739467) (lf 1006739467)) (node (lf 96218878664843) (lf 801717706465624076) (lf 96218878664843) (lf 96218878664843)) (lf 44535523156041) (lf 3285391)) (node (node (lf 26939175837705) (lf 139654620758136) (lf 26939175837705) (lf 26939175837705)) (node (lf 133602810945683) (lf 855765297222058004) (lf 133602810945683) (lf 133602810945683)) (lf 14564368537) (lf 3547567)) (node (node (lf 10330573011789929414664) (lf 1004396186532397094) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279119897) (lf 801730896981262372) (lf 66524279119897) (lf 66524279119897)) (lf 876645) (lf 3506559))) (node (node (node (lf 13221601413) (lf 9150539907251877609496) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 6272532573176966791180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 6979977272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121147447)) (node (node (lf 42334217805837) (lf 139649520484396) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 87970460073998) (lf 95119232770189) (lf 95119232770189)) (lf 64327135043605) (lf 3424537)) (node (node (lf 87970662154376) (lf 116009215295500) (lf 87970662154376) (lf 87970662154376)) (node (lf 33538930286629) (lf 846766900637040676) (lf 33538930286629) (lf 33538930286629)) (lf 104576584825608356753915930) (lf 3408207)) (node (node (lf 1302683) (lf 122608163455024) (lf 1302683) (lf 1302683)) (node (lf 16845889707) (lf 846766896878944292) (lf 16845889707) (lf 16845889707)) (lf 7047258181) (lf 13087653934))) (node (node (node (lf 7305658333200028598407) (lf 1116992771199516700) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 846764700271607820) (lf 1384489) (lf 1384489)) (lf 972888033719779464) (lf 8121131065)) (node (node (lf 25840603766799) (lf 116560312827956) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 846754800640425998) (lf 25841409253391) (lf 25841409253391)) (lf 974919) (lf 3227941)) (node (node (lf 99516071190675) (lf 950352989393338382) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 97867272699952) (lf 103915996881045) (lf 103915996881045)) (lf 1810525) (lf 3318163)) (node (node (lf 10551960982613777367054) (lf 7231754255613330292744) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12685050028) (lf 846767996390572070) (lf 12685050028) (lf 12685050028)) (lf 16577781927) (lf 17046986878)))) (node (node (node (node (lf 1138821) (lf 100065222246416) (lf 1138821) (lf 1138821)) (node (lf 1008894837821472912) (lf 738665111048454152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630403) (lf 97860293378096) (lf 1630403) (lf 1630403)) (lf 139653413453998)) (node (node (lf 110512261111941) (lf 139648580960286) (lf 110512261111941) (lf 110512261111941)) (node (lf 57728185999369) (lf 7231889365801174908940) (lf 57728185999369) (lf 57728185999369)) (lf 13758931085) (lf 2089087)) (node (node (lf 7600770206283894702214) (lf 123158993305676) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369121227842879504) (lf 6936723450620822208532) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6510288981) (lf 3359031)) (node (node (lf 12282175639) (lf 10738098256) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161190) (lf 134151156957264) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1827023) (lf 3449251))) (node (node (node (lf 1409392645) (lf 94568200896536) (lf 1409392645) (lf 1409392645)) (node (lf 95119098552453) (lf 846751500763332616) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 97861904039986) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 134706483601589)) (node (node (lf 10403029131) (lf 9150485872852442087464) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 76972793724940) (lf 1417261) (lf 1417261)) (lf 44535523123217) (lf 3178765)) (node (node (lf 10035244958226898321416) (lf 1004392885984198664) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8929043885775664726162) (lf 7231970434992514236436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16711885001) (lf 3293509)) (node (node (lf 10330573028832560971784) (lf 950357389318963242) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11511308765289616048152) (lf 90166933192740) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 106994141370981130044981282) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 927828389891653660) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 6936615359831718608908) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 882808888037507132) (lf 57729259986953) (lf 57729259986953)) (lf 16712130791)) (node (node (lf 95117487743109) (lf 109962840309806) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 87970460532750) (lf 103915460010125) (lf 103915460010125)) (lf 134704738771093) (lf 3391773)) (node (node (lf 12013707411) (lf 1004393985764278284) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 1098968479770247204) (lf 64325255864357) (lf 64325255864357)) (lf 2056413) (lf 3375445)) (node (node (lf 33537051025429) (lf 5570691120) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004373065187498) (lf 90166933454884) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 6778560549) (lf 13423108168))) (node (node (node (lf 40134926016521) (lf 14227767324) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 6272631652368769122316) (lf 57727112241189) (lf 57727112241189)) (lf 5302231115) (lf 113643491687329514818043960)) (node (node (lf 81605370723237347941498886) (lf 9150539922645040398388) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11745452199) (lf 738678309751390228) (lf 11745452199) (lf 11745452199)) (lf 1777875) (lf 3162407)) (node (node (lf 117108257235077) (lf 122605076807694) (lf 117108257235077) (lf 117108257235077)) (node (lf 846776247694688404) (lf 10738270256) (lf 846776247694688404) (lf 846776247694688404)) (lf 6510321693) (lf 3473761)) (node (node (lf 88521357582479) (lf 639585917098639368) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216672799) (lf 93462246850602) (lf 69823216672799) (lf 69823216672799)) (lf 13282128667113555558440) (lf 783705503086903312)))) (node (node (node (node (lf 1138823) (lf 113259361976336) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 6936723444023752441864) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 103358120001584) (lf 55531042086981) (lf 55531042086981)) (lf 16846332147)) (node (node (lf 110512261243017) (lf 95668786282536) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919873962120) (lf 76969572433932) (lf 92919873962120) (lf 92919873962120)) (lf 12322848423588720623686) (lf 1040505)) (node (node (lf 7600842271574514024582) (lf 123159127523406) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11289650596080848748562) (lf 81367618945044) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 6510288969) (lf 3211577)) (node (node (lf 12282224791) (lf 116009482977316) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 6936723459416915230756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12986944728738600517712) (lf 3416479))) (node (node (node (lf 4630683653) (lf 100065759117336) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 846751502105542664) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 882803390479368242) (lf 1630279) (lf 1630279)) (lf 134705544077493)) (node (node (lf 11476787339) (lf 98967589650476) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898341) (lf 846753702739410956) (lf 33538124898341) (lf 33538124898341)) (lf 53331750395921) (lf 3408145)) (node (node (lf 88520417992845) (lf 122604673695752) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339638579221) (lf 9002866873271107174420) (lf 31339638579221) (lf 31339638579221)) (lf 761931) (lf 3424585)) (node (node (lf 7969714099905612644488) (lf 950367284923760682) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685041835) (lf 801730898994544676) (lf 12685041835) (lf 12685041835)) (lf 1876131) (lf 1597468))) (node (node (node (lf 2617368583) (lf 1008898681950502940) (lf 2617368583) (lf 2617368583)) (node (lf 127005875314855) (lf 6272559594774731063308) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 882809985938522174) (lf 57729796874249) (lf 57729796874249)) (lf 17114783975)) (node (node (lf 918813498284261508) (lf 123156980039726) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846771849111306380) (lf 6936741461720796839950) (lf 846771849111306380) (lf 846771849111306380)) (lf 8117540287063797563540) (lf 3359007)) (node (node (lf 29139004497941) (lf 950362884863918092) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299797) (lf 91270203179046) (lf 64325524299797) (lf 64325524299797)) (lf 1826971) (lf 3490133)) (node (node (lf 10478164998020038606868) (lf 14966128696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1126004372394033306) (lf 91264834207782) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 16443547845) (lf 13825761358))) (node (node (node (lf 79791760605869320014209030) (lf 1117009263874179100) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 6936714439023520940044) (lf 31338833174537) (lf 31338833174537)) (lf 927853687049044106) (lf 136905708437720)) (node (node (lf 87420906365063) (lf 116560447045686) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105872015) (lf 846764700808478740) (lf 105015105872015) (lf 105015105872015)) (lf 1777815) (lf 3326247)) (node (node (lf 954846693886673028) (lf 116009483894820) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098981675319459988) (lf 1098976176351641650) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 761933) (lf 3178857)) (node (node (lf 8191075032088930599054) (lf 87970057420808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292335) (lf 93465468076074) (lf 12819292335) (lf 12819292335)) (lf 1876173) (lf 86871082516496)))) (node (node (node (node (lf 1204363) (lf 139647641436176) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 6936741458422261956616) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 882808885621522480) (lf 117111747322053) (lf 117111747322053)) (lf 2007157)) (node (node (lf 7379454317793297612932) (lf 100066832859176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736874783114616866) (lf 76971183046668) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12322848423038629232654) (lf 3187075)) (node (node (lf 44531361898509) (lf 136353669906516) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282405043) (lf 7231925398996240449556) (lf 12282405043) (lf 12282405043)) (lf 8120901657) (lf 3277117)) (node (node (lf 31337759301653) (lf 1004406082002976804) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772715033) (lf 765702100364902436) (lf 31339772715033) (lf 31339772715033)) (lf 1013431976714764448) (lf 3383707))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 74773770665992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893181639) (lf 103361072824376) (lf 13893181639) (lf 13893181639)) (lf 9150688575524852891828)) (node (node (lf 1155085) (lf 113261241024556) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 76972793921548) (lf 26941055082509) (lf 26941055082509)) (lf 1728707) (lf 3227925)) (node (node (lf 720655664502898824) (lf 122604673957896) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299827) (lf 765702107344224292) (lf 64325524299827) (lf 64325524299827)) (lf 680011) (lf 3391821)) (node (node (lf 1269787) (lf 1098994318964588586) (lf 1269787) (lf 1269787)) (node (lf 16845873323) (lf 90166933258276) (lf 16845873323) (lf 16845873323)) (lf 1990819) (lf 11275624488))) (node (node (node (lf 11208351879) (lf 927837185984806940) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 738678309214519308) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 99135754527527676485861384) (lf 2039929)) (node (node (lf 918828891648401540) (lf 100067638165556) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189349391) (lf 78070694674446) (lf 26941189349391) (lf 26941189349391)) (lf 729159) (lf 3490079)) (node (node (lf 46732801187861) (lf 122604942589964) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460787) (lf 846770199171924010) (lf 134702859460787) (lf 134702859460787)) (lf 2056395) (lf 3424599)) (node (node (lf 1302559) (lf 6272523563778688778248) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 801732000116785190) (lf 4094074909) (lf 4094074909)) (lf 7047274535) (lf 15033720928))) (node (node (node (lf 92919001325703) (lf 98966650126366) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 747674507715854348) (lf 26940786647049) (lf 26940786647049)) (lf 12249052440094493458500) (lf 17114816755)) (node (node (lf 113810124972175) (lf 112163608428616) (lf 113810124972175) (lf 113810124972175)) (node (lf 855780147877691534) (lf 738671705970737172) (lf 855780147877691534) (lf 855780147877691534)) (lf 1827015) (lf 3457327)) (node (node (lf 954862087250813060) (lf 122606956314666) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772796951) (lf 134151156957240) (lf 31339772796951) (lf 31339772796951)) (lf 15101305037) (lf 3342697)) (node (node (lf 8191210140077751713934) (lf 87970057879560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 7231970447087142141994) (lf 17114325167) (lf 17114325167)) (lf 2089191) (lf 7527028265980833103888))))))
set_option maxRecDepth 524288 in
private def p26329 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c66c400b8baa0abc0b08267195228a410d8165146e0b0415989e9144201140588241055a0b6411d8a3d196a102c1e58a4106da0d8c4fa8a31145a08640a48ce314320bac1768a3b13e60dec18b87070e121c3434f86a10d4e1c0439186a506220fcc07180e50015338e10c816104ce32a41be83170e121a843788cab99ca0bcc51d43cb855e059451b8a290566288416089e9146224ec058821b055a0114120816104ce32a449f8ce30d3e1bbc3838cab145a0f2c1e48323078228ec6728a1904a2009c2088565092217f2672c2d9042a0e04123805705ea27ca655c2190c2632ac18c4ce3945202c410d8045055a0b640b082670e02035408c8310996b00dc4fa836d196908ee022848f01b90596157823b13ea0594017803713d228f424785fc99570dec1be8a3b05d628620b2c2af047627d4654821b02ca27a4022824106d20d6c5208a2d146232ac2fe8479091e28f42e58163079d32ae26284c7147a1226206841d891e10d21e7c40b0b96131c20e4165855e08ec4fa816514820da41f3423b843601241b3824082cb0abc51482b51442086c654893b127e0594120835b145a28c411d8a3d0bfa123424483ce8e53123424485648d7b1a7c383831a84770abc2058ce282cb28a415a8a21195201346558a3d145a102c2e584c70432184c0a4831d0e0e1a7c35e872902ca031c20e4161995228a410d8161055e32bc51e840b0baa08f411d8029008a01244f489f5056a0b045108a3719560da45168a411462338e2fe85cb098e11e40b1841c99931e4438346a98d521b2a449ccb5146d05864498a3702c232d63448a40912b103421a478780ca142a396c72d0f021e1a449c161148228a449d8cc906ce27d45188ce3059e32bc51e8a3f098e0a2c3348893196a2252671ccc914620d6c516836713ea05845208ca913d200bc1688caf147a102c2e584c702c6107423c86c18baa17f20b1c1490c260864394872d0d3e1a9c38386c10f0e0c6c31483a302c533262ea821b05a208ea0b0c21b0bb233240b08a3706d20b1411d416199920b240b04cd780be098235fc7930e0505862ec8ca9043608ec11e836d06c600a402289f5146228b44f481d1043205241f1871b0e3a1a7c35187070d7e33040b0839f112133262ec8ca90436288410b8cc919ae08ec11e836d06d201144fa8a37197e27a266bc2d313d20b4451b8cc91442085c6548cd706da32fc4fa4cc9944228a463d82df1992017c4f94cd785a627a41688a371442085c2ec8ca9043608fc006804913ea32fc664c21b05b231ec2f28260995332a46644cd38f221bba654c331042e08645108a2d19a628c46548231058a28dc1a4834b13ea290430c82a907820f2c1e48cd6995328c410c8a2d042e2884198821b195227d402482410bb229041db834b146d334e10b8a210662086c2ea82c9047533261988cc90436175411d823f05a2012451b8cd313e91bce35186f299b3086c66c4cc9999228b4198821b14620ccc19b8339146e27d452080490bb20b441204ce1899e134c28584651997103c03084a30bc6111a664c3310436332c4fa8049199233662ea8240999328c466c8a21055e332c4fa8267066228a410d8ce118be1864520834b146e0b3c1d889e9147602a46644ce199b2288466d8cd10df21a7c38082af04ce0c2c5144cd199a228a266dca21145231ec16e83871475336666589f5058a28dc11883c107960f241548cdb0c32336266fc30b19bb1bbc3c8870099b728dc1988cd719b329041a58a3099af086c62f814f009224ec49f825b08221594268817c84b71704013825b0b82009c32d8cd583320e52665cccb19522882669c349146132ae02289e914520b046554ccf8c3218ea665cccb199e28c2668cccd05a627a2667c34905a228da665ca3106920d4451b8ccb1481333605482b50539332e13383311452086c2ec8241008a27a41d880a9056a28ec664c2dd053a331e37c869f0e020c2a662c6f119871e4c37d4cc182920c5a65fc1d101520aec1f1829d19661c6a65ec7910e2932ee206804d0bb610c265cc4c5098e28f465bc40d009a176c2194cb58a4a136a659c7910df132c600b82ac8d631d9c3584caf843601342ed823c995b1e243734ca9995228c2655c3b7146d32a61a48337146e0edc5164ca7816e0ab2652c57d0a421672651c21700ae0b9c1254ca18d6a327e3cf86d6822b13b436d878f0ebd044e08980170229327630c83630c7d208e1d083a9106d203640686271045326e02a85df0495326605d8564992f179430747398f061ce263dca1914520b6c51049cd8b1a31ea4e5c9cd1396142a64ac3d519271a0c2e04c9198d207fc647c1c5004d11ae220844304c9119623584f308c9323620684d30bae10d2645c5310375322629881bc8beb1e5c3a845f38bea16942f94c87838a02f2642c5750996320e0ea8c818ea61e3c3684c7f8ade07542cb86cf0f2e1daa63ec46f090131e6294858d18f215342cd4c7b88e2129263cc43f0b1a129263bc58d0afe166a63ac68105ea0f4a639ca13144609e45154c71835a31be36b879f0d8531b629981bc98d71b7c3b887a6879f0ef41df8564879b0f3c2b183cc98d306440e181fe98cf0bec1324c65838e07e2631c50509ea025c2334c61908623ec1cd88ea8167061c0f140af815e02cc2b24c5f829e0cba62ec2130451) (q (ReplayFast.packedGroup 6 0x7e2114c03904510ede2c0841f09ad0eae05882ef05590c762f485e70a150a7e34081498cb21a52071c003145a00245078213127624fc51480e3055e0ac415f82bd144227a451b80b1077a0efc308829f13ea00d41a0814907560edc11586e30f221c1c18e86130b5229021dbc93f127628a40048a0f01c60ac451082bd146e0abc1de82bf13d20efc30885c30bf90eae5148009141e0a0451f429f80860372071c0e314520b640048a0f146209f42d7829e81c7000c0718a2c853f00245078213044a089c0148039006a00c42e68a3d13ea27a4520848f1919037e35f86e4800728c40048a0f145209f4110800314760a7c51083b7146e0d1c15e80df0dc61b9437387910f261e2439087170e3a0f8c1dc82d905c20b9450c89f30bca02dc02f8c6706f20eac1d6851f07761a5c1fa43bb93fa27cc49e81df0382060c08681e1026e1b5c4f4879f03a21b0c0d343b98012283c514829f14420edc51b82bd01be1b943c98703146209f4185429f946228a40018a3b0012283c13e82b105ba0a7c51b85af01bd0a7e0018a3b14520b740048a0f056228c413e8213127624fc1dd83b907960a7c37186e50f221e4c37c8703199a0c244f481190c220b5406d43cb9452002450782b1146209f4109893b127e0cc41a6834f13ea290420e83cb04521b8c3c886f9199a27a430882d50b5317442fe43cb8012283c49d893f0e150a7e06f8a37146200245078a2904fa1bbc38440df946200245078a2904fa0d1c1e5400387820ec45188009141e28a413e8a37068e288415883cb0dc61e4410980df05b20be40018a1881bf28c40048a0f146e0d1c5148a21056209f41e586e50f261de437187910df20a7c2d385a9146200245078a2904fa037c51f429f945200245078a210562088410982a3053e02ac63d8cdb0d41037e33585ec81b7036c00780de8e1b14cc0dd470b8b9e28f4025872919191c260048a0f0426089c11285cd083a290237dc5e519620992377c009141e084c1af835d148227d42e6803504551af630d850a8d4317944f9805f04c90eae5188009141e0d1c1bc83aa8797002450782130795169602b82e704261bbc12585a50b52089c35086bc8ddf084c37786f10f221e4c37186fb044e169c35e43cb871608941e58a408dfb1e0438f46bd81560b9c15046a58afa1362351c52f0ced1a8665986e28d3f003408646738ece1cba308c48b09221592221c443004d17c620584c708350bae16f80ab05d516be37286bf061510760048a0f005200e401a8a3d13ea134c0a7817c879717440048a0f005200e401a8031147a27d44f4840d09a610721c5c2130b9a0d54113437b814e047406440038df21bbc14f829d0b52000c12542eb84260ac414e41618a46142a071c009141e0cd4518400b80963232004ca2902c2038c0058267198e038c175800881c7038c3508cdb145a0f2c5108a2905ba28ec1c5838906f20b7c4f98161001208b41188a3f1462085c0058267195224ec49f837b0b5a0c6438382d105a61a7c51b89e90e2a1c6c1d683e30cbe19a40e88a4113ea3384321437b81c61a8466d8a2d06f20584004822d046228fc5188a21042e002c1338ca905a627a405482a30df21bf434f86a30e2a1c2c1d683190cbe19a4308863b148100260058ca9116e00242d480e306f61a841bc8cdb145a16bc384437b801216a42d38161147e28c4005826714520c2c38286a30cd61dec2f640098796002451b8805112628ec1c386a10e45002635280090b5616940b08a3f1462038c510821704ce32a41ad836706d228b44fa8a41029219a41bd86a106f20c6c383869f0eee1e1465c85f286f70f2c5188a3f06d22904334835b145a002c1bd8a3b05f222d42e2c67309ea19ea1bdc1611462038c51082170016099c654837b053e0eb465e86f88013058451480091476038c51082dd0e19002665a8a37076228b400486a106f21a942d7c0e31442085c654836706d227d452081490c261af42f84009879632d451b83b1145a002c654800905f222c2004ca3f01c6288410b800b06ce0da44fa8a410c2617142f8869f0df21dd415080090b5d17c60b08a31147e19a42e2826719521ddc3c285f1197318a42248cb8996b05841e58a3f1462002c1338a290d4a20141b18a410b8a19a44498a3b070e1a8418585ed19571c143c4877a8d430f2c0718a211452086c350489381c6288451482dd0e45201635283d90e121c8e0b08a2901c62884386c2170016099c663829e8e13058411a82330796038c510800b1452086c16f89f30bca017c3e18c950d4f072c0e480268d4b002c65488b68d430b7c4f985e500be319a1f9c217197d0f2e14c816085d7038c510821719a1038e164800b14521a840718a3b07e6286417583ca87e70b240058a2907e61a8605880b713d205044f9811d100d0fce518800b02c2099c51483cb05b2337c65543cb8592086c15640e387961a7c37782c91462002c0b082671452038c05880b713d205044f9811d05ca201467282ef1431038e1e5869f0dde058407182c91462002c133821b055a339450c824f11720dec516835b06c6224a1e5c2c9001605841338a2904361c041e5830b05b20ab21e5c00b02c2099c51480b1016e27a44f982e5023a0c22071c0e302c20bbc14c40e38592086c15682c901c505960e483d081cb08541be831881c7) (ReplayFast.packedGroup 6 0x16142cb44d58a46160426a4d4d8a6634ba1dcc59307710f3e01b83ce99af087466b43ab843e0eaa64ec5d9193911ae10e846a8483086c120423f843608fa216c40d085910ce20684328c3b130430e41518986054211ec21b0479098e10e826284cb0874132459d8b1a1672130c21d04c1097e10e825e84bb087412e44dd897a137226bc4bd09ad136e25e84da88ef104423b442f881a10ba218c40d086112962c784a4888f103c223432f84420cba62fc22118bd352e0c78c6c83fb164c0fe41f78b2607da632c59318c907e62c981f883f7164c0fd46958b221a526a4c529116533f61fc8cfc9443194c5104d478a5231da634c59318d1351649e85c483ff164c0ff4d4383c2150c24c43bb830a14642c281ad145a0eea6a0c03b01311e76202879c9a7f06141c24d3d899634ee2be859a9a6b163c21f850a9a671a644634d2986a20d645dd4a318ea621ea3a8c5250ea10a7e28b864d053d1e460dc81bd02d233923a9c5930f2119ee1cf81850e15132e0d584cb0ea610d629787c318ee19ec33c850508c211a42eb8041086922ce2c68a308b47163429785a28ea706ac26588c30a5e1d4634c878b118d132e46081ab1176132c27a852b118614442bd8699053e231a265c8c1117606ac44888b30ea620bc0ac857b0996105463b88bc899701c428884bb09961d443cb86c5034a0e7c69788b88f37189c69d47458e8a1e6a3a9c8bb03562304459857b1972081c4038c77117a105425a80c30ea61e3c3a047538a2212ec3a984c9198f187c2e247418af61d042434717887231f422d87170e7d22ce46188bb116606aa654c18f037522ce2bd8699118e1934288829e8f17193433c429f8b221614340829f1a521a5445c88b30c0a100445f887b095a03b40e081870b2e1b5c0f041ab9122231469e882f0f1606ac46085211a6906ae0d588bb0a5234d20d5c3a900e217ac0d5478b9a66164414f8ca88357147c0ac8cef0f161d4427587970d8a06aa654cd371122231469e882f075215ec45c8185198e166c2be8ca91181331e46288b90c8e34f469b8d33112220bc1d48591117617ac3c58cc711811e2e28f862119de1e2c3374cef8a3e15ec6774d3d918a34f42968d349a7b231469b88911a661c7c2bf88bd0b220a7c45c83a10b46081c40380db0186181445f84ab155934ee2bd83df1a4534e60c58ca49a6f231469ac69d118534ce4628697118d1cee101872e883b1634101841c8e6f162c0c181e28e4f1e3c39b46cb8d96116c393873a8dab1c9c36a4d318da21b1c0d24d2f8ca219e22d0c58d040a16820a4c593080a0522399c2ad0e6534b625d84ca9a57030c0ec4d2987fe1a52693c43908b9349615686b499f715e467d47078aea1c1a691c15f0e0d348632686749a3f057c0eb4d1d8db61c441c246bf87f61afa68dc0bf028102ce2c583ef016534662c8829e9a2f12ec0a984cc9a1f12c430288be8ee3162c1f580b28eaf15e468747458ee21d5a35dc7270d750ab63cf8744835f087c15641a5835e138c0d24d1587da341229cc5450a72075a270c4e309c20e12689c4bb0a26057c31285750999135625e84d49a23030c2558132876f12f41db4d0f81860772686c64f0ce11a6e34d88c68d7f0c7c35f4d0b8b22193434a4d0981fa084265ec5151979341e0c58593040207dc0de81b901e2341a639cbd9051e31ca683c16719c9341612283849a071e9437fc7830dfd34060ac81d689b312f426c4ca78af6055c52089f3035131d634083fb038e33f41e98c75194d33be25d815919dd33fe0b9816b004d33f62c98197038e07fa67dc0c303a933e62388564871f057c2ba86250e0d0e361c68509071d33de2ba815903061c2a67ac18f0a4e06e2679c54f0aa20f42678c4bb19df1884266472f8b261cba676c57b0a3e188449d459f8b1a167a3cec5510a921e72675c3fb0e6933a60498c8899cf16342d0478b8bea1e2a672c08500f6009a671c4bb082a1322387c79f0e1d167e296859e99c310e43adc79f0eb613b266dc6530cae17022cdc58d0a52166a668c7a50e971e0c3a54cc78afa166a65fc06d0359278e061806d13c532f60ac81a8997316342d14cb5830a0e8c658c57519530564310870a994b164c2008c6489b305c426c4c8d863e0dca63dc4c10ac931be32886749483055c1ef81d6947f13a40d34a3b80da069a352c4bd0d491b8639386e0946315fc2ce47118f1e1c42516c76d0d8f1e3c36348058c9e192c2e046d7900a1b5a514c67f0b812886260867f0c39286625e84d889ab107c26a4a0f897a13524fac1d713e71b3c362493f8382060c35081e2814731bc0d440a181420034051460b8c16170249ec62d0c66170249dc1590e0f12ec38348b5863e0f32458c5ff0b81224e29981b8900b1e7c3b4479d832e07e2377c5330ddd1e460e280f103ed1c2e28a84bb0e151c4e39387128f1319443c2c52f0cf11dee3cf879c8eeb19440cb8735863e0e42397c3f9032e3192391c5250e4315f438fc58d0b350a7e1fd829e8e3b10fc234471b8ea21c5e3cb87348e2b1e3c3a9470b899a06a4384c7510f2e1b12383c4cd0df31d4c3c786d103ad1bbe0c781b88dcf18c42e046df8ee21b7a367c7970d9d1afe0c7865907211a860eb85cd8dae1e7c366441d831631921fac58d19490f2e32683bf8c6a0ef62928674877714642cb43b9838a))) (q (q (ReplayFast.packedGroup 6 0x359406881ab15f2067c46283a3074e22e445b885b18b21da43b68c9f0d8e093443d8183027e01a40d3424d82e61f043e1869a833f0554068882f1186146442d8c590eda1b1c0cf81a7034306140c188b90e5e21ea0cfc0d1118620bc28c81551aca190c460885b034231643b48c9f00d204fc43d858503561cbc45c839b116e149431a8cc1131e067c3ad86450ced067e45d844f1719055641788c30a3216146b280d10356068c0cf89fd012a22ec21d83a3074e216c62c81550ed20934382811904ce0c4c5b6424d931e099c65686f3044a2d2c1488b8d16ae198c126843d0eb510ee0d580d1105e35940d1815313fa025445d80870c862304461851904ce2314292856d0b2e1db4393885b166a055c2c088b70c6a136c2098cbb0862116c22f8b4b0b8610ec6a9c2270dda1c942f647838bae10c2321c8c3105e14646b586431aca15a42cb876b0bea3562321c8c3118a35ac2b48d53105d04fe0e0878303c202fc070813e8c7b190c2d9863c9adb14ac65c4d6b905e056442d40df98ba037c1894d6988de12626b3c543093135960688b7a9ab706440a84d298e36116a66ac5e504c928fe2bc8159197a105451f469b8d36065c202865919aa1e3c0788cfe81a3216c06888c5105e34a46ad820510f6060c6b28d618a3e056467787098e12069a694c82f00d235840d181a11ab634a46b2cd631181335612a8cd49a53216c102887b038215ec06888c5105e33bc3a78759193e1b546944d6190b620bc06888c51ac223046ad8d638afa148438f4d618af6056467786210bea1c2c3b5818318b221ec10288c29ab7230c0688d149ab3199c2664d57809a176c1204d158d3a2312666c46f092d31662b78d4e81a303442928c591aad31fe18f838c98b3216c0688d5b18b220bc2ca85191a9e082c3b4876d055a1b1c68a81a709d2333463f4d15905e216c0688d5b1a9e1db4393851918b214940d5815302ae2cd445b854d0b0218d426d8413198222ec65d845b06ea10dc21c8003117e04e42524cc1812a350c2344c7f9a2a20ba62cc82f18fe230c28c8c5898ff1c8c0684c599982216c0688d5b00d214940d5882f1a9e1dac39f8c7f18b206840c288b90ca22cac14d8677009218d4318824098b306ac42d80d119821654105882f1ab6353c3b5873f18fe1db4363806903520a6c6b088bb19763564225844f18b135666ad8d4f0ed20ab42928d59116e18d433b864d1a6535862928d5f88d2357628286789a47012c2184c7f9ab601a429281ab105e054c0ab88b70c6a136c14d8c7f1975330642d80d11ab601a44178cc1117614746914d5b8a4a15bc6ab4d2381a214946918d578e42230a691c82f01a201a466088bb0b2a353c1058769055a348c6ad81851aad356e0688cc11176216c2ca820b1a4620bc6a7876d0d8e1da41568581166a06a46ac8d55116d35661cd8d579172333467e4d558c6a1712691c437087222fc07f84710949330620f8464966b14940a981571982286251fc7091a590346068885b105e23040ac85750a2a06ac59a88bd1a46025445d84151a5a1d543ac87390d5228fc22d4b35966a216c41788c102b215d46a9c5151a9e1dac2fa8cc709990346460806901a2348c45e4d438a0a19da691c85b105e05642ba85151a4634b43a787590bea327c36a876b0b2e230c102887b0382060c694c1e103aa346e0708d1a9a47104c20a8465117534560c28cfd117103460688b3591860e0e2958c7681a301a442d882f118205642ba8515097616142ca8d4f04161da43b5876d0bea1b1c696841308ca22ec2258d1501a204dc67e88b9030a32f43ad83830c92231c2008c6902ee2cd268ac85b105e056428a85751a9e1dac2fa8d2d00d2104c23288bb0896216c41785751a9e1da4156859504160504666c0e101fe127445f4c85846a08cc44a44cb887e11821ddc39f07750a7e3028d328357321445d885b09960a7c0d54cc18c6a22da14fc57b0a4a1c844618699053e231a64dc03d0082135a648c429141d321642d84cb035614943e087c3190a17f420f84d508c218ac22085c0990b17442e986710a0a118263fc4650e3a104c20f88bf117a11bc254847e8327064c0134c6788fe125c520c2ad0e791b9e31586e6927f161c6a147918a4e1e4249dc5330f151e7e2ba8d228f2f162c49f47938aea24ea0b1c33902c508ee169823a8f1f164c648478d897632123c1c58518fd1e063248d1487e715ec52042dd85ba0fca3bfc3571a5108a62e782288df7087c37d4219843233023b3c27b1935085e10b8ccc8ecb080c42541e58b160792123c215048d106610e8c668637086418d431984320c6218bc219062d092e10a824a8493085412442a1842e0a8214ec21705390a8e10b82a28817102c20c441b8816106a113c213044d12662c38498899b12ec26644c9897613220f4c58b03d107862c581e083cf162c0f346938b121a4a24fc587093d12762c3849c892f161c24b449b8b0e126a115c2130455089610982248e571e4c39546e58f261b923a1c7830e851ae63c186b889db1e3c27647638f1e1e323afc7970ebd1cfe3cb873e8ec31e7c3b047258e4a1dfa398c7250e611ace3b386b28d571d9c35547198f021c622a3c7650a8d1d863b085468ebf1d8c2a344ed8ebe13b23aec75d09d909362ef8215049935460c381e38b16078a6a7c5190b2f) (ReplayFast.packedGroup 6 0x162c074843909da14fc24c4a2d945a1b62714c6190c77174431d4e25941e389450c4e279432283c0a78e25809605d2711c54f0aa20f4a710c00d01ad387e06184b5026138762b081fe876f148c1db4e1b8086011c26b4313887211bc1898692991f38340fe81fb032a323a70cc08700fa009a6f3c0451bcd385e05681108ea31d4465e4e1599b61a52709c1c703f538462eb84669c1f025423246d78dae353a706c1c3032207e26adc1c31ab537fe0ab8dfe9c17172406f4e098bde01d43bec6ab0ef9381e058803b01ad38162548e0388de126a538c15d14e1380615283cc9bff15d43854155832a0552051c1590a2a07040514849830a060c4244dfd8afe339a6fdc0951bf314a42344df783821cda6e3c51f00da19126e2c15d1b892e6e23b8564950f371c0f44a7781da2b72538c5730e15028e0c380a31aa129be5378a7714e22fc41618a8694ef0ac415f82bd151929c615b82b9153129be5378bab14e20aec5cd4a6f94ee29bc1608ba094ef0ad41598a7697f3309455182bb17f137d60248df38bb209026f8c18301461cda6f7c04b112937b62b884cc9bd715a42664de98ae2121412684cc9bcf17546f347138e261d626f3c2d30481379607f81f69bc7105469648cd87de0fc44664dc58ae637126f0c4151b51377e16681ae9bbb0a941e94cc399861c0a6edca4313d6049c5634dd99b8211826ebc39b194d06a60ab81a89bab1b3c0ec417f93ea069a0bcc17f002205e26e9c52f08c137160c286271b8937462958c6e9b9f1d843664dcd808a03526e5c0b7004d372617781ae9b8f27a424e4dc587361c2a0d4c39b0351370e38786c29b83010444a4dbf882215926dec5d90c7136d607681e09ae315a42cb4d3d882a3132462c50903fd230e1f580e703cd23060228240917b17442e048bb863e21ee34083d08cc703a4331849a90b703a4098480781d2078221ac7310dd9034606888c30a5a32e44618d6301a2230c42d8db5117a081c40380c3118210d445d8511082a12d42bc87410e2a35c4264443591860344103880710b636d445e80c3040621ec0e0852d0b3634f404b857d08ca11a446084350826360446281530a261e326ddc5d3086136e628486949b6f10540af878c9b6b03444618db38a5a31da6d2c69507d2369424e40b3838202ca6d8c0e103ed36be0e081e29b5b111c2854dab81d2190a6d4c57118fa09342644da7882a29a26d2c74d0dc207926d1c62702be0f7c5994da18d9a327c15687218e4207826cfc415157936762dc863a9b37175c2164d99815a03526cbc7530f2136560e081d680ff01fc0c6870c9b2711bc3b04d918c9618726c7c047085d231e2eb84329187230c068869d0d32231449d88c6999b10e46664d8d8a6619e207dc0fb004d362e2e984329b1307fc6c3c103020e009a20cc05f0831125e2288455092d361636b85969b070cac30e4d8189e6141c0dd4d7f8bb62252645c09719151dbe3a5876e9afb062c0de482f905e133268acd2d105f17d43b585968e4313a424c46638a860782068c6630e4203441fa88c08343016c14a40d190b620bc06888070e42345445d806d1afa23140d08d609afb198c3908d6c9a2b198c390819e945b1b3c0ea4751945a3162331c8c31a2a230c3318751118135ee0c283a3197935e620281f88cc7216c4178159118615bc28c866318b21dac2fa8d71099935de20984809aeb011c218466381a2198c4034d738d8e1f0a6b8c61f0c4217144624d6f887203a46b787c28e131c242664d6f8e4e11726b5c72708b535962b9815d0c4e13326afc41302a6135a6acc4e9035934de3a186d29a67016404d4d1b8802343a68bc09b003205d2687c6810d29330634a83e903ce126c4f4c74b0db922e60ae870a8f83187c68b47218f820344403882f10b6082466088bd01b6030c6b188c102b222e421a88c50d2e1c8446348b9918222f40688807105e22ec03684b5082a27a452e8abd007a10ba390c57b0a52166c390854f118205240ac8621117206141d1870a9983216c0688807105e15fc2e188c50d2e1c7c2cd88c70a4222ec460806d1ac2061468c88b8966b12ec2348465086e104c3ae85f5099128c60e381fe931f00f404d493f803e05d245fc5b90c71117e22f871b8e36132245bc2ad09391f0e36d8749127d1f0606882108943128423b46f3887e129234dc5d71129198e6878d328c8b06141d181ac8c8710e424c449780120a6a14fc041085d06ae2e886768333141c25240d18cc622f406881ab033220bc14f83f51182190c45d84a7117e35b4462885b19de1d3c64f8497028a050c03480871ac203740c081831461190e04a8147028a119402380ad01b9066614f820510f6216c0e0882f030619142be88c10332190c46241998cc616a42e241938332064a331c29f0afe339c14f857f040a21ec42d8645853e170c46281c1105e060c38f85211182190e6778d610b0a1d3c0348c9f1a3607822e1c52b0e3d16162bd8159190633ba24bc0e101fe21ec227c1830382078214fc29f1a6d10f62e681e0853f230c21e829f117d10f606881ab095a22ec04a843b8a5e357a189ccd1092d09363a1875482ab0644013413f838e07da068c0d1027e0fd44608d6b15f235b446281550afe22f43108b8f00162e2c20a88bb033f14a465c415581a2339c09fc1550c86230441788c30a32)) (q (ReplayFast.packedGroup 6 0x154e2a985a513320a0c49b45a5851209f449745539382266c13f8938821f1a64491405187ca169402885570aaa0a941ea8221064621641b1810f1282258c73089910aa6257a4b1c96300a1028e1cf80a2932316442c689458fd21a643f045538aae154c09d8944930b164c4258889105605644b8497b9112105444145a587ca16924bac5e504bd097602f825c92c726441458984928325d44b1894092eb0a3414489d692df207c34c881a92d3234c074880892570fbc46545a58b4a24ac2ab855507a5258e145828d127124d646d869711b124c646b869911b516962d2892b859221664d1805090af016c13045af80b60972087c10f138d0e2e635869285cb216434c8856821f1a244ea4051926224ac49a83e500a202fc16b810f0716260c18f83c113160b84172897b03ba258a087c3e500a202fc49a82d712620abc198838b0552043a1c5c58d0b26257c105830981220a6a087c58f0b2625e44c18e5d0dca1c0c1848119024e0e2c08785ae925724c449a83e500a202fc2c8858d05ae087c495892512d21a5c49149698b1a1f841b8893d12cb179414a492b8b22163c34c891b07ca24d4495895f0ada259434e892692cb0dbc1b881530c3e18d4490882f053612b404a8908925716442c68593125625764478699111524ae1f285570b1e1554280858d0a06259434c891707aa0f44152895d1256235a4b2c58f0aae155428085910a06246c1ea83d1054a257446d892b872603b4495896292c321d434c887092bf16342c9820c92bb155c2aa85910b26102415283d4929f155c2aa85010b22140c2c983d1072610224a2c13919ca0a9c05e4935845a24c62c8858d125b22b434c88a892570bb472d45af8b1a164c08c820d12590e2e2c6859302320474106896285d71794130405187ca397c4b082af0662163c2c8838b05d600ac11286e30dda1b9466987250e0616bc498895f0b92014416c860f0bba24ac4ae493192c2397c1c582eb06620abc01582250dca1c0c16685ae9257115c2f745af85ae26a42c7859305b2251405681170226017c09b897b05b625fa175c38b1cbe2584198858f0b2624ac16b82eb05b2251405685af022e24d402f82db1261251616c858f0b22325c4a2896905b625924a2c2df05c6269a175c2af05d516be2c7859312890bae2c785930b5e26f44a082eb128a25ba175c30b0e0232cc1754945815a25d22d7c5c90b5e089a495c38b1cbe0abc19882cd1256257c2e482270dc6334c4d6805180a2253c1778e6a80a3163c2c985df0496014402b8945016e0bd408b49ad8b1e16442c982d9192e253c1718945016e016408b49a9855e0c2a4bac135021d25ae08c80d689a7134c6f745a58b22164c73284088717272c72f82af066225544e389c912ea26b41c586ed0e4a39b42c785910b26325c30789d3135217742e485ef13a2169422b896b126e04d40894e6d85f20bf44d485a512d5272e2ab855507d20f4c4bac2cd12a90e2e10984ff0a02140c2788229044a0e2c4e5803513aa123c00589749cbf25844a68e5f053639b4048858d0b2608344bc4e5f8b1e16342c988a9114a25e410680d31cbe228a736c58d0b26082c4bc4e6b8b1e164464b4e5f895226824b0c2c905a6258472f822d0b1e16342c9820b041a024c4ae88a9114a12b445049619cbe1634281859309e225841b38e6892c30b4c73589610d122562735c5570aaa0d8c1ea4e698376082a733c5570aaa0f52732c5570aaa3992728c6351ca135c62878d709ccb0c7c1ea4e639152229425488a28def1c9437b410f80b2043a3ffc4a90ffd39862c685930415397e169894899af179466b4e5d8062089272dc58f0b2602dc02f81169347268c4eb89c10502266a72cc349069a2f224d1c9a313a60a144cc49a384fa0a2c4d14e57978231241408c1c9cab0a041438a229ca714bc299809e9c5f02dc17681ae99bb019402f84a4997700c462e4c2f997610c4020829a8e63015c3984b1b85ea06ba398c5df05c60c3466e824a8d5b1cc435642a181520b6c150433d867a2c6c1a98bb2867b0cf419d8b02916714b410388b28713142434a85e505f20e241324b2b8c320cba584cb0916562ef41a08c2e976f00ec09a8e2e96430d3419b8ba696132c24590834d176d2c2619a8337161139462998c6e90b712ac42d4e4f899a320467d4db9924a222c65284011b7139360a680b5004d392e02f8cd481cb184c0724e499c922efc5cc827714213926724826b0506286a724ca3304da2f82723c0130042035254aca95050209d41468a02952b2a54143826f14252a5654a8a069c8b2ec41618aa29c8702c434fc69f01ad39067208c03178e0ac46114e419c820acc15e8ba49c832ebc15b8bf694f729ec5e38ab7057e308a53dce4115420af453d4e4185860b045d74e3f801a00640bb4e3d84de09d45d54e3b83d602d40864e398baa08f2417c50f105d38de3358aaa9bab19ac5fe47738d761dca5f6c2ef04bd2e7653082b714bd2c8e6ea86d8952b09ec5c94a8995122a545dc835116012a561a7834d16452a266198b1b06b22eca539ca8914e60ac454a438f8a260e3a544c2b9056a2e9a20cca8917da0afc5ce41db8af2031c0ed41dd8bca10620e9c1d30a76077271ac49b0a6e165a29fc53f09d938ce0848105004d38c60238e2f815a035a716c3e103b138ae36e874b0db6) (ReplayFast.packedGroup 6 0x12c2314ec3944222c2760c15909993afe05780dc88f711ec22c4ebd8966233a44ac5d311293aee0a78dc9809205f245dc3fb11760c7c1e681cb1b920e3275cc4f309492a8e0b38aa29d6f03840a24ea1863e3a8275ac221043e0f32759c439094e116a758c9ad116134160c383eb1a093abe2e985d1141d34760c383eb0ee2091468e4ead8e9a1b840f042f389ee13d41c8831f11920bcc44e4eab87e2233a6bbc46f1aed3aa60c381e898e3060c63881e0990b02546428e0e9d4f0164013478d818610543c64ea583821e32551c1c91545362e6c584929d3315e406381d89cf739ec0f244dd87ca3a62214c63708521372751c62f0c393a861fb8e9c9d3f017c0864e9d87ca3802738c4151ce2333274dce1b01ad33362538ccc99e315cc6784d6b9ad61db273fc4131cfd3686074846f1b42076274cc2a51c453a5e2548d689ce339c47494e95882a3a4a743c46f1d0d3a4e289857109913a36746856491bb181430388dc9d23025c38e4e118a62025c1168d81133e38441bb4e8f993606ea216c5d308593a3664c84769d1712ac63e4e8999261592743c4ab093136ae25a846f1b551a9629086a49d0b14a421f84628887103c2214e83874e0e8c46f4df9886e37e2740c6b5026531fe1278c7e9cff054c27f4dd9887e14a46ec8d3c9cfb174c2304e7b994204ca73cc9090de6246a73bc46f08b139d61bb85d1133d258e1ea896307a539ce04a84689ce31d2c3aa4d9d8b6236721a9cc4106a62f0219ec33d177630b41a08b249cdf16ec2de865d19d539b600680d89cd302b47324e67831e0e52732c059021935fe0268d7e9cc3012411f4e5f845a0dda3c1c0ad0219186e2d8865c8a6f186c32e44878a421a943c184fe8653086c10f82d684b70884194825a8907120c29b84869cb708b416b4e5989ea13dc1c94cf18a2633c272ac5d5047d392627a84f7072113c627885649c7303ac70140fb80d2051207ac0f501f537d62558cc09bdf176411f4de3993e230a6efc5d10c7105862c7843f02c106860d0829a9ba718f459641a18342026a6cac0c5090932662c8868119320f4a6bcc21b06dd0bce27a84f705e53596006800f021934f6294871c93d311bc07481e113d2126263fc3f718fd34ae311862111cd3456116829299d7103c25f850a990b321414d4aa3864633aa52ccaa3098e2962675c18902a13396110821d07251c6e60f8c25098e2c6222cc4bb0ae21d7a03cc71b08b101de03b800100f1319e1fe8e1298cb0ff46324bed8cb2194c1974b1b83fa07ec27b85510b392a560cb840303f929c62ce84f309ee12942b081f693b315c46f1473184ea1cc24ebc62714e127562bc8d2a835306140d449938a3e264a495c3f112550a8615a82a0905f0a1472a40e5867203922b4c569105d274e1a88e589187061c46148bb87f622ea322c51f0c8927462b78d94931716444c549cb8bca2fb21c4c063071127262958d20938f065c6bc42298a2a3592109c21304511bee17786fa9383143c2b48d1489ff148427f49bd86da37d24d6c3251441058625e816093531594250c0b90941269e32c8cea934311bc633499f86ee0dbc30c86389327191c1d1866e932308040c581bd0ea633924c6c69d0fc9262e25f840f0a66193428549898a4215f4507498595122cb419a8b0a93072a54724497f878a15924b8c15d165924be32c892e92bf307c57282df17fd25562538d3c929f10342078dd29293149426b49378a6612fc2078651125f063c28548938316224a3c9c19b0a151d9e579834315dd154e3ea84150fb9152607a8475094913fe2be84d685e7093c1fb839485570ffc68742578a2a1e4a033c0b71635014602880d100ce24e412b82ab0ece04ec2a9425780a20344033858d0b26095c106876684af0144068806712720bcc2c688a90b1e229427f84f104ae12b44508549012611a2281c8ad10f20fbc44f4489808e174c24442f380a20344033876700a2034403382f3125e24dc28184f112be06f2497c58d0b26083c3b342f380a2034403382f3053515262c6859304161d9a280c08705350bce09d87668557019c02880d112be1d9a12bc955134108ce30185c080cf267c1798067126e24ba033c3611cce14042aa836106da18744cf82350436155c2c8859307a2019c01182ab0b82253c12b840880cf019c1b085550aae0f44179899f00a206bc178895f126e0502033c3610aaa155c1e882f312be267c119821b0b1a164c09d81370162019c10581671322009a179c05101a2260c4c48949056625fc0588ddf0a920d84179454993060144068898912920acc4bf80b1047626346ef854909e2135c4b8836305e70bcc4d3497189e2140c0dc898512e20144068898313120acc4bf859106e6264c1e0831f098e262c49083ef11ed269e2ab855507a1267e02880d10baa08f40228049007e24bc4a4c98313120b044a4499b915618844534999801a003c08b42558162377a033c4ff0b22140c2c980671332095420449798442087c1ea47679306262415e8978842b08543b3499989fe140c128806692c70c7c204495980b602624aac9d1057a27624a6c0451c7125061498890927324e44aa8959057a253249cc93913320b044cf4939857e0b0c4e349378b1a164c1068091041524be2c685030b2613c47344859807e08f22d2c6eb0d5601ca131c5e504c5)))) (q (q (ReplayFast.packedGroup 6 0x105438b4f81809610ba7bfc2071ad936f60e085151b793b660c28ed88b1f16042c74f7d8af60f7c6884f7b83821e6a22fc06f0ae2117a77ac5751de92a1e0e08a869b4315e46d04ca78382060c6534f7989ea31da458c62b116115ae2b5859692ab112421689548efb014c22a80750efa17ca651c66b0be51bde2ef85ef0dee328a2f8c0370be13dde04d801701a93dd605780d49ee701046dd4b9197222cfc1618b5e97230aec15c8b4696ff3dcc5bf866b17213dce333866516f93dc615a8b5e94c3299c1598a608d830abc3604f6f9d9e17ca7b6c2af01b537ce1b48df298db024463644359b0e1e3a20dc5cf083610d41094f5f9ebe27624e3c9c70ac605227b5c211041a062c5184f6980da12bc0984f6782aa142a7b2c0c509053cbe0c3864907de3cba24ec439095e1272270c7470e9217d438884e1099936562378d949ec71a644764f6187fa1072696c1591a593d7e3a782ad19993d763268d0e9eb7148431a86709eb315d47604d3182ae34c40e9485b81863b2435a885a9eaf0ff45184f558076026c7a9c01701ad07562ba815903a93d4671f898e9e9f15e40618e8a9e9b071c0c5820103f104fe0c58201027d3d2e2998d069e93081c3964f478892105425a8a6b1b1e2e2a6f0c51b0c423782045c08b03753d160738f4289b318d426c4f4387e207927a0c15319f536860e080c30956368279fcec90d9938b60608e2c9e7b02440dd4c6781fa319a79dc52f08d106f60c581bc86db17641b6438d844208741c64ef78b8e3bda79cc1c70d0210041e9453f8dba1d2c36d858b087203b429f849e9913025c6444f05860a3c1279bca6f1e6b0b5c0684f33803600840884f318442087c1eb4f2f9c5607a2766ca63023627da497c591125d20364068621103134ae695891f0c4e23aa62ac1531d991dd61fc8774976719441df4b258b9a347a0e2c1c503ed1dfe3358c5486a72c943bf835286ab0d545d9433f867e0cea616cc2d06720d3c5da4c2d97760d0c6164c558cce315222fc4b5082a117a543c439095e03a45434d1f8aea347a796c2011a713cae101872c9a971bbc6a5803d02f93ca61f08e9889cb1b6436e875f0e96139424f4f27845a0a5277cc58b0e921d3427686e11df106f6101852d037a07f23cec2030a5a1e742ce47358ca21cd2792c06504c13c8e3268d1a9e4314ac3c541bd837a07e278fc31f07ad3c762fb85c09ad7145c21c84ad1ad6165a243c57d1936121a78dc1971a1307e468481fe969f0b6416d82df16a6335c564472d8a5a32e2314c4c70be21cb4314434586820d145a74f1991ae1a7446c4f17895e245a78ac017001e0272789c11f14c53c46788803500722cba788cb05006e2f0a787c5c904553c36135822a9e17158c0ff4f0981da079e0c381e6997f147465f4f078ad612dc6a747a18ebe1e843494eff80b2385a740c1c303ed198e07486631d013b261568c9f03823b2262fc36518bd398600c801f02211dce3b981329c9b0a6c14a805b04c936b66d68efe998b10040e38d0f0a12019c0ff46ad8b8e115403b86ad08150a7614e8cc5049106f60de81b900b200f4726472b898612f40be436d86da398210ac5c7042a102c39586f09d1b344c0af87590daa074a725c00f022130d620081c70d02164474648c593522312337c6210cdd30ce102819e97733354725819503fd136629384d886770cec5dc8c35068e30ca19dc33b17920cd4620433b86660cec5e04f05848a0ba2017c02f03a20322781c05705c6092a780cba9177e09d45ca4eff96822d141458b4c96072c0c1a28bc09b5b36b4140827d16f936b65b7828516d1349618e8dac9a23055c3cb449b88de12ac075849b1a4a34420a6c14d02e93bf625e84c10c813bee101818b027d341632383a11a0929c607f8a71040a15342a884a50a0e07da77cc54103d13b2e0f381e509d213ac2a18545093e33443494d678962359c71a87691d9507f60c5820303f93bde22a840a964b2c9459683551605341e68381c3132136f60ac8df086e736f41b94ef582b21e5a779c7cb19cb063c3288ce49de31a6447e4eef8d322482776c69912113b2e0f381e509c63b2a331c2ad193e198a71ac6dd1c6a1d2c26f849c992318c42928c9094e308145384deb8a1e37aa6c1c6551b05276628889d89c9f15d47274e2b895e38aa189c4a70625375e0c28dd688bf144422f4a3f8a2a28fa6dbc5111b6d1c2628a87088e2f129c38b4eeb89ce1a4a774c3631dcf18643204d5d89e63572756c0e91d5a126a6b3c4b11acd3b9622084609dc705742b44ee18c9e19e2129c25305313b7e2e8864084b70cac12d4adf94a2049c56f4edd898613041974edb8d32249a3c0c39f0f013b660358ed8877701c41dd4ed9873e06b272dc2a51cb53b5e00e8023081e04342524d67855a327c07481e703ca13a46b34e838306079a1cece8310660e7441b4ed582761192769c5e10cb93a260c081ba9b7f12fc6df4dbd9b7a0dba6bcc2211af1163e25e858f08e218047444cf98b1e33e2768c58f08e218042fb8c7a9d9f1cac3bc466381d2198c274849c87ff0ffc70a4ecd80d232a23b7c58f0c0231ea29dc69507d238d40f2853b0a86165c3b7849a9d1317dc7444c7b8b82324c63d4ecb8a76165a764c46f0e4303a43904e358dba327c3a587691c693b1e1f581c11aa131ae63581e89d8b) (q (ReplayFast.packedGroup 6 0x68c2d28f0c8d6708040a140ef8dea1acc0774d9f8ba23bf2494c65f0d2e24a2671c51119c5043e0878926985b12d46cf410d816e043251ec4b514792c2e48f89d38d2e24821a9c69712250cfe1a98b0b13a62c141a78b3286770cfc616833a86ab244434e890e867f0cfc1aa4b0b86a6274c1a3834b161536ee2248dba92ff0f1c4bf4e95829e05da52cca5915390ae675982b917520ad45cf42b9857e0ae45f7487b838e21ea737cd9b0ce139a63108e949c2706cc7a9898e87ff1a041ff4215805a0852356c02d0d5919be289866e8b7b15dc2de441b8072106a696c5151a59121e29084869acf03a46b34dbf826a39a22f8c5151eb1172e2e585f098e71044639494d85a6253205dc0bb08ed365605d81ae992316046484d858c0a008a6c1c30301a127a625589e899af15dc2424c9983963262639ced700452f662e689d497a7193c6c64b938b6216e43278f870c812dce2b78d84950f0704716425984b20e520f1c18703c5286e01d8d98942b1a0c6c147d985f6335a3e4c27304e23e3a13bc2770f9231cc145828914351f2613b8a1517a60a345f0427784ee1f24139827514651f2613b8a2304f6306a13bc27104f209dc51546398f9218e4780827104f22eba3e4c7c91f0a09f41428bd88f932e545c9828b173118e6134826f1f5d16f62558d948b6b0d045b9419b91121884446402581221c32011c19b0cbe26340cd80230f6e1f643f08d630f66329c3e4865f002a16f401285b50c7205dc3ee862113a233dc1ec83a3150d1f663f087d900461edc2968f490f5e3e6c63b87d49ae7144c25d8587087235ca3e6c52d041112061d18cf6804712043f087bd004639bc34081488047066c3de8e130f9a008a658c5091a351f360c087b30f9a1edc1d18cb10fba15f46df86811f81008e3de8023003a39bc2008ca5146208147e24e6f9f82066a709c7bd0b26066c32f818b1c263a74296873b1cdd3a7624087e09c271ef42408401083a1f82675c647030a1d6a646ce9d09ba317c26b4a87991a1f324f3cf6b1c2516ee20081c70556142468444818d3a066a0e6cccd0e8e1cfc2bc846f0b0e10547af8459039a12020cdc9e70f7a1f942dd852b0b1a1f647c487e90c9a3d74675819b07d2253c0c08f7f0f6e1f4454387ae9f1316ec7dc857d0fba12ec2b387b703821f642c3867d0afe1f5423785470e2a1f944a78f890fa23dfc2a985111a5a1eca7dcc7e50b8616ea7c4c7d90f5e16ec3f283830faa3e6c3db4ec18a2a15d436c85f51f723b02534c1c103c90e2e1f78649071602ca4f3cfcd0fca16ec2068015004600741c1894f01ae1ebc3ea87d10f6e030c53482030f663e2404d806d0aa6279a534c7af0faa030c20683f50aa629a22ddc5bb0fc13f362dd87e51f461f827e5c28b050a281a3bdc517199a0ab43bd45bb8b761f927e4c2110e5d14e63438538929316044a445bb8b763f1c3e3c64d055516ee2dd860f0f8e3f242ca864d1b1a082a3e3c0231f92007408b87d9129e3f2c3de8acd01da1f1a7e5c7d9095a1f427e4cf231f8f1a643f44db5830607046da4fc58c0e04427e1cc0117ea0af45d14ce98402062c6744fc18d2e1fa27dfc57f0b413c2e10283f4960713fc4de89889513005420880230afe31dc6a385211b1617ec06a4405880a05240cb8f0a930b2614544833906862c0a3bdc7690ad513ae3bd84eb0d250d5619d8fbf06aa30b27dfc33b069630b26c2cd851b5d2dce1a68b728f731a643dc4fbb84063eea7dec73d08fd3eee2bf859e98db0804636498b8316262a2b5c4a90ad53ee630f89c89f13103400a802509fe3e244c4419b9a32346c0cd4fab8a4e135a6dfc593038e36fa5e0c5271f5526165448985066e0d045e04ceb8b1a14ac675479f8a22189c3cf45558ab6155428547738c4227422cbc7730b2d24a67dc8edb1251329e28f83a7194d3ee634e89249f6f17e42e04fb58a5619c2774c5d91dd138862c3846f0ec23e624eec11d13b9385e0568e211c2d186e30a861b0c71392e0be800d1c953ace54b8a7505622a2a736c0ad1cda385a399c439082a11bc759873309313ece3a184809a5310e420a80711a5131b60c58c6c9f63177c14e4faf84d6306a78fc6511f5131d667e81c70d0231d40338f1f07cd3eb66bf82969f5705c426d4c65831608046324fa98a5619e27d3c6350d4935be0708cfc90b712ac42d4cbf80da146c0c18d6f0cd632fa7d2c1591ebd34a62ba851d1a5234b27d1c2051ad93e8633e83138c920fb41894f9f83821e7a7cec5111e5f03a479745419c5613b42a088069d5b070423784ab1d593cfe0e08f3f19f53496295859b0f0a15f42e285051a4928ee28e8a3a9ae71d6c3a78e94997f03a42578439030635cc65f4f9b8aee11bc2558ec901863e6639e8484947f060c51f40798aee01e2567c66b159d3e5e3108e709f2b087410d82949a0315d46804f9387d23bd26e0c1f1022534962308f3b0bae37021c4c3890f0f1e1c69240798a221054253843900f127460e0825683c707044e885cd03c52f765ca834117b9317e30c8c5e9f23193c32588bc93e727cc0d34781830a1e027c7ca23142a09a45044d17807a345a7c6c56f038236143b84ef7805a3bda7c5c09104193e2631a817483370074012819b19d53e1e29286789f0b2f841408bd29e130fac7844bf197aa2b741738bf09f07) (ReplayFast.packedGroup 6 0x68e1fe8d8882fb0b2c068416385920342087c21f098212fc2ea85c080a709d402940cb87ca034203bc5e505f2099203ac29110ad01ce0f8820a806f08dc068403385a20342002c005132a01dc03a89bf019626dc01b8951006626ec2e389b1021e01cc1b3835b12e626bc263816304d9043e00285d5132901ce002899500ee01cc01f82d1048101d626084bd09f613bc2ec83690cf218fa01bc075000a2654039803f00ee0b3c6f989bf1376032c4db85c706620d9c1ad89b112e626bc33480370c2609ac31440cb937600144ca8073007e01dc4d5821b097a13ec27e84ef196e176c4dc810f059e3a74460823d1be6259c1ad8291012a26fc33b81250195043e25e8005132a32dc03989b90bb626ec01f8077135613ec27e84ef12a204ac1688d57047a37cc1ad8291012a26fc33b80cb936226bc1c989a50cd20df44084073936200144ca84ef097a13e4087893302fa26ec002899500ee032c4b981a309de13f40dd84f9136e119c22a883506a201ca0bec9bb126600144ca8077019625cc0d184ef09fa06ec25e84f909f60da44df86770cd2211c26389b7021f11a465b40cb897a130c024836702f901de002899500ee032c1b189bf0d1226ca072c3e101a1032e2ad855d07a9032611680d080ef00144ca84bd098637244d9807512a226c44b9834903a2218203ac0051bce2652029c5df1e05012e02088948087172413785df0bdd00d622480a0805724a4087402988aa0852002c9b1005225f400289a5005624cc02d89ab04fa091c01a89b3057a26ec2e482270dd61ac410e84bf097a130c0218041112a122401389b908f22544052812b0195010e0158933135600d44d982bd1376088c4db8f35000a269402d89ab04fa091c01a89b3057a172411386e90e3200ec09d86f512e6010c224809b033a01da021c9ab04fa091c01a89b3057a172411386eb0ce600144d2821d098212fc2e589bf0bca22f2015c9bb135609f401a89b3057a088c25e80690536224401582d708aa12244db403592fa26ac13e8247097a010c02580e5027625cc01a8053055e036c23c8489137226dc2e7822b0dd619cc20584511375014e0728973006a09f412382250dda1c9402989bb04fa328a029c0e512e600d4123827d044a1ba438c8005134a016c01d813b0892026c0ce82188097010c4d5827d048e088c499805313760a6c0158457137100ae015824704fa089437586ab000a269402587d912cd014e01584bd055e12244db89b90b9e114c11586eb0ce61aac205804b08f2259c09b80da8097014c0908074808725440188247135609f415f82250dd21c644dd8077137626ac13e8043044612f426184f909f613bc0ce80c912660a6c0d1897306d605dc4df8677009619a44db846708aa22ba064c951000a269410e855d0ab212fc25e84c300b6032417089b70082009c05e813904922062170c95104fa0afc20d826b88a226e2064c0e512e600c4123827d057e089437586b1008600144d2815906f6259c09c80c9008226dc26389bf06be13ec27e81dd05f60e440f88d64819300c4123827d057e089437586b1000a269402d821d097e130c01380a50192092609589b88087091c25e84fb09de010c4b982491376367c4df86770cd223bc0ac88628493010c4d5827d12e600d412389bb1e1e1ba438c8219937601de33583ae8087091c25e8179033a130c0be803d12660a0c02589b70b9e010c4a8803104561bac35589ab024e086403b424786620d3c039cd9f137d010e021872a800b0b840028347066a26cc1d889ae800b00142e489ba800b09ac37886eb0d56231c4db803900e62544002837d135e088418a8e9d1266015412382430446092218ac26b0de2259c170800506fa26bc1d889b30dca1c0c4d582bd05c60c2a002c07312a21bc446389b700721bac35586e31992334c170826b0486088c002893300aa24cc4db8247049326ac1498933136e13e427789b908c6114c09687fc848f046403a821988a626e2002c21913560c5412482470b56001402b831b12ce26bc1108e9c862b0b8c4b38dbf03e225f210cc2d9048e015c17e896680e71bc4374871904d60d944df807306f2199c1d6407392fa01cc17086f10dc6332410c83d904460d9426184c1062a26bc1978377007a12f42d2436585c21bc43718cc900e61ba410c82c3062a26bc37e836512e607441f14365897a130c01e836502f90c561ec855d0ab60c541ea4219936625f40728973076226bc1be821884db0f3c23e89b881cb12f4261803d0b4901ce37888c7136e00e437586ab0dc633241358243097a24cc02a89b504da01cc4b9819d128205e41b5835d137e03944d74941817e088c4d982c305ae25024dac1271355231e463895104d626e44da8041009624cc4b98055025209b24dac6ed0e4a156425e854b1376177c2f784491b1610ba463c6ed0e4a09ac4dd84bd008e177c2f785ed089219a446389be8de33a9c13584bd1cb90b861358243097a13ec27e8395136a0b8437886e51d6639762e789b70912254472e82bf13553ace17086f10dca13ec27e8243072a26d4753cf0d005300a40158035126625cc37a897c936b0cc419a8edd135d0b864da838104d63a9c17082489d4f177c4dd42e185c226aa74ec03b097e130c0568ea68deb12f426185a5836605da278c4ef09e109b6136802b069a))) (q (q (ReplayFast.packedGroup 6 0x366e20085f90b95365e0bc8dd29aef101c36e4d179aee13fa243cd17090d364e2558f3e9b0f00ec70949e9838227a26b4c4ab1d912dce3408b728c7f1a0c31f4a1b826a286a696c5751a59356e2ff860500461702646cea11919255623c895498eb0fe463a4d59898a3d1a675c51f19d5073625381cc8f3f0f7c3cf4d53894e3782543c57b150d27766ed8ecd024227726a1c65b1a85110e22184689a9702bc74d43b7876e0dac26a4d438caa17020e5c1cb08e631ea203c74b19850b8620382e086bb0d741af86a49a730c8c6ad4d258316365a688cd190055330e2378cc299d32d7c16d8b5499c708444b942e185c23852458c20907e9119e1f48f5c846f193423382371161330e2538642997f0fa46884c699cc231a2658c20307e9324664885c089b705a40b78d86884b109426d479199ca24dc3c8489196be2d1c44880d09953087410f82fe8df315d437c41f783ee1672399c511094e1cca651c5871b251f063e08370991f14c47484c7188da16aa635cf8b1951319e0498f3a984b201433c4c1d8c9e192c7db4c159b3617121cacbdd07290f8e06183e2981f080c6b64c058bf603421f1c3e303a52ff61c18d24932303fc09f45598316164c2998201132215640e18de497f32f741c94be9834e04a40ea47c18f820dba5eec50b063a3c924dac3e51cb51bbe0e383fd1bb917a60858b148ab3062c2998651136a1bbc6a58ce90986053c2ac45558d4e063c18f8aa30726009c42b82a90bd215541ea46f98df2276208ac6490b1202cc0c3811497b3071c1fe8d0897a310e425382ad1ad11e36288878c9793080c69c4bc589ea142479e4bbf8b6239323c3c0970f0d022e0b6808a938f08144e34bb1898a189c6e949a7832e269a5d3c1af001e08f25d0c05907592e6e68d84010a1228c25b9c401038e0f5a58bc03b1e2a035a0f9c1f3162d2cb60758f04964339cc707809508d63eb2306c5dd1aa514ee07684ad0a75182e30680230c1507de2a881f6962f160c4d44b0b880e1072165cb17123e2354585888913a60b2c41f81830382147c3028d19122a23dc6da80ed07d6191c1d186d90db634746f88c710d9e1c44453822700d20e1447382431642243468a8f2901a12c8630289151a8e14fc4814b0b85962c2c58b88d50fba1f6c3028915080225cc68785cb040a13d440c8c77121a126c2fc8d82962f181c585449d81d6127258ac18b1ead2c3620089e695ff08146334ad187f23c6a549c22d1c9929f61228be894e712ac575445b8a56116a220c4410c1d2866235829893d700347a949bf8abe15841e849bb9db2370c3c046418b8a192c32049b981d210e42578da4936f0e8468e49b58b26339449b8f4a9367153c2af84929363049c5b449af8076026a2ecc5d90ced1ac6358826d12763bba4d5c7851f221712358c6b11356346449049ab8d1e3bba4d2c10b00451ac62ca86b104163bbc791826c932b331479c46b18d6225cc777497d8182074a358c97d107e09b43ee8eef1eba18142ff83e910de1f6c4448915127a1ac42568467120525f641f851910de23dc44488e70382375a4b9ccb1194912fe34084be92cf12bc65f44bf838e164c20084bf1a3502ee05d897e92a314b4101818b036d0b5e430883311c623a447088e702b21ba2113c2d7044e209a4a0c5c5005524fe44f839b105924ce5ee8b0c9253211434c884091df3bbc48e48c7918e23bc15e82bf157123be7228c24918f2f245d882c114f922be25e8e1b1d7d0ac67e188af056e0ac2457c8af1789197630a865c883329cc20c48c5801a005c06e405580aa177c70448c1944a0adc50e477d95a22eac16f8ba0881f0f542b0840f0d4d00b6016877c8823104420748bf8a9a154405e48af9f860acc5d642b198020ac461048959126225415b82bd16b522565a082b3167d224e5a38b5f11230ac45b541658646059243dc4f31a85211e03386091b2a129241ac57119c520464088bbb17fa0ac460b481190222fbc15e8b9e90230adc1598ba8881f103c25280228467182401182328ffb161c73b471989662dca37ecbf90dfa2ae415a8c048dfb0b041598a928023007c00880dc8deb0b8c5e846f19b0e323a1a0c6f10dea2c5c1a08c0e8deb0d3419a8b148de32ea45908afe8dd706cc01e81748dd3105425989c08dc704b40908ade85a316c445f414d85a205345cd42a5854a0342358c1830a322dca355c31d10ad19ce5a58b7b066a2dd231fc3250c3918c6318828305122eba318cc1b04fe2efa314cbd90165184e2fa85f08b971a0470a45ab894a038463586928b4b3984725455b82a63a222acc787072513f60d78d950396159227dc1c1071d12fe27d88c4867312fc19c8c15066a2ec219cc34f06722e9a25fcc1d17520d0c60744678a5e348222dc5c51f2219e220dc20311250f8e64089d8879f147439386c71ab2116a1d7c40110f50d8e1b18dee875b02dc088437b86f6049409689ea86f727dc0918ac686cf2db44fe812714d50d96416889f074622aa1a8c5250a150c6e661830c862b18dc50c42e18cfe182a16bc15f02ae20fa168c00f127d0b3e34e884285972474136c69d123d09ae34e88fa849323ac34e88e8846f149411b42478c4e274211bc6310ce108ae34e8870844f05744374225874e05743128b2c833306640ff42239ac605e210cca6f01a10856512827b1845) (ReplayFast.packedGroup 6 0x13f400f89950b021e4a207c0430bfe086c6c285d51452336c2e082c904e628e42e283bd1dd2103a398cc2115ce31443988be485cf16442c1897f1eb900a617380288f2714d43c94b5f826a3bfa5aacb5516d60b6c5af4acb841e2e0c5658b6a963333a479e4b0f9e363082546c841074623e251ac20b0285287e6bc893c933b314451b845518990efe7b5899d1edd03660618d3080bb287c5b5405780ba1182021c057077e010c2fc85fb005625144988e9f146a0164587821b05a60b247b38c1d0f0a19e4617852512aa3c0c5f182db17fd010e1df805700ce28d4021821b0baa00fc66c802b128a171461289bd0c6a14cc29788ef1a6604e44b08e0f1251010e0688f371c820ac40568135007603647878479091e2f545d58c1f08a2010a540ca8105b62a321dfc05705fa0bd43048023077e17e40158b19043608cc60e83bd0b8a3ba41e64b1980ae28d41df85fb05ea2edc79b4a35842a0a6449643bf8c12008c301805705ea0b641df8a35043600fc66c8ae59a8a28e251aca1b1e6d0efe30480230c06015c1df821b0baa375c4028d451b1a379c74e896f01fa082c0a349559eb22a6237aca35189e115c62643bf842a0a5c496405788222c3c10d85d5077e0b4c16485fb005609cc74f8805126208cc1de8d7f0f0a015c7818ae4877f2c3c2ea821b082200ac40286f5126209cc0d7800f1b1a33642e283bf137a23bc4b0892902b2255237ac02b161e086c20886030dea00fc6a28cd88deb00ac587821b0822180c6a28de70de92c3e14a8f7892ab2c3c58c405791de3a9c7818955183e2acc5f18c4f1db2015a0c8c1911d013dae7b58a4e9f0304ec4494f79972e24b27bbc607035d3dbe56e811f18413dae54c812515692b2e0928aca933b04ac08e8ae6857f26744e282bf12ad0b5e11382d69d9b3dac7b78c211d9a28da7b7c129025628927b5ca991d9a27927b3c03f0baa086c11e8e530b4f307433c4215842a169c5ea4f59983e11f461045a7842a169a50bc04505a636622d3c5a7142d296e52d8ab3098e2ae256bc2b515ad3a7674e8a25153204a461040d39e6e034c4484f57920a129c48b4f538ba217127a5cb9114cd38f66c187fa972f2e5c5ea8e3d18451e0e09b805f03e21e0a79ac7d9028100b65128add182e307c611866b00593bde4f88a248deb050477b424b84961bd45124ef799be25ba748cd1903b92eee6a68bba9b9335345e9826499bf3a446e442c781620b1c6e647198a2e1c625f8c273147300ac3038f188deb3cd461042e388aa3dbc77b405385c6337c02942738dea2fc206ac2af01a9085610a827504e628e27a3cd8512893c5e292852f196d2f1e1138832888314bc79d871d0881272e68c89ca977719e429780a0963b2c7425c8f16963b24042588904960b2c1458e4bb58c5a356a58ecc4f08ae28d2582c45108a628e2306c5c90cbe0cc4306893c945f282c5da83371609282e19a834d16390a0e1418bc714160a3c5dd4283945e0a0c1428a38945f30fc1438a2e9e7f3b841324351897a0d4279ec20b16d53b3e76787891c9937266e48a989e6b048c56e4b0f95860b8c58741b5836a06c428543bd8c560ef274ececd1d393c96253886c97cf37f43e68c76972f2e5c1348275178d2e5e5cb828117cd3c6e60082db17c93c566c18307112d2e4e5c985c49e1f25bc6c189309e1b23e44748dc512393c162978ee09e073a9c20a88ee9e033a9c4778f5f122e3bf634c891a9dbb202c4078dc50fd93b66559811d15c93b5e2c98f669d9f384c6a68e4c8df7346437d43898c0a008c2ff85911ab6336c51484c107112b4e68d8112943f2e1413a8b548deb1bd456b82db15a51bd616f86f493e327c416f8a1e9d9b04b40938ab49d93207c75fc6971039092e1258a37024a27c2726c2950bca3932709ce130535256601f89589d6722a4755c69d11550a8605b82a09d4f3bb44824e9f92261a64487422b845621ca74ec9e502560022748ce9113ca04744f84e9b90e61a5c43a4e918242049c52745a7851a09cc5f34431903a102e34e881a8087173c01c840b1d9e010a176c44908610a861768e9e849704b40908ae681df169c15040a785b6092a02bc0a700a6015c0774d758ba635d2744c8831d56242273bc8f911ae091445449ad8bfe24f44d68fb68fd7129c3f54e5d855e036272dc0eb10d925a63f6883900de20b23f9c7f312d2039c07688168fe71fdc44380eb10f91fbe42f87f301da1fba42fc0e701d2217a725c7f101d221b2722c8730c4221ba390c46f0e4125ee4bd88848e43162c3af86d90e8e1c8271bc7f7018622125a3c2bf168d385601d8f769c2700ec0d04e0f82b22bda704c5b30bf937ce6d089149be3238c20a88e09bdf030406388148d431a8422742a7854e098c17f4d4b897a352a6f2cda1123101ae03587fb00e2204a035c06d00d62282280c22f0a0137860758cc28cb7030c45142598cb609626eecc17057e2eea67ac4571841070e0c881c31a1131ae2938c6b19e908c611880d09bb7146c29f48dd81ce03a446e4dd78c0e00aa6e9c02301fe10426e4ca2502362b72631c1c703452ade2098c62934b38dc55b4473801e11ca4a8c5750af224321c6cda1121906f6201838d03790a7e14f8f8112a107f60ac86f8837b07f44d281bc9b7f12fc7bc8d1a9b4b08144b94c2d818630b2239c4731b15)) (q (ReplayFast.packedGroup 6 0x1dac4b789291e0e23a2021c02d002e3cdc71782af043a04647488043128a014a164cf031d3d01ce039829b005a285c1644073853617147a98017043a01cc6f3862d0bca356c4a288bc85af34bc79f42c980e60a6c016801703ba3b3421d8d2f10263c5c10acb05133901ce14d8017005a017c05a8dc90b8a07740a38d2f0a4a3ba40398e48816b00b417d8016805b02d410a8017059216bc6888017016a085416488570bce16bc0168bba859302d400b8291042a00b472682c908623c6401583bf0c0a101412a8acb012e2c746108c0105be2b9a164c017016a08541488e4d005a3b3c1df8d1912dd06ae2d885fc816b00b40d58017042a0b242f2826100ca25d40168d4d04963cec17188091026272c2028ef7016a115c1078b82859300b40d580170bca0b2410a802d043a10446a28de71d9d0b2666f8215005a005c10e85e5086220242088d4505c60b2406886fb14de17546ab85fd08f20b5a164ccdf005a10c4171864d0822005c2f2821d1f6e0ef414d802d0bf6104410a88090862005c10e82c91afe26ac05a895f092e204a171c411002e179410a802d08823a9c1718f0f144a33d461142e39d4e005c10e85fb183a3edc74f83bd1e0610b437a42d79dee02d4133846512be125c171869d104102d605a8c22842b08546eb42838baa0b4c2fe425185a6036a10ac017042a0944016805b05de098c6a68d4112b23cda128c02d002e08542e2829104a2087417784111f223cdc6c68785135d09ce2fc80da842b00b4303824b12dd06ae1258430805b00b410a894d002e17940d5885705063acc01680170bca06ac42b814512ea35341398405041509ce10a802d002e17940d58857129a0a0c49641ab85b228e400b82f905de181c2f28411005a08544a6821d125a0a0c02d803b04c6394c32881ab0ce2170430c83cc848300fc0a04215805a005c2f284110282016c42b860705de3cdc7b3802a81a73d5c25984a912010176482869d120d014e2fd802b1d3e30747c38f0280872acc5e18c4f01a6307a016c267002e010c303802d1c9a0a6c04a809100a628e410a80d10df63e0402e4215880a181c00b84110232087415785f90bf6172c1c48f73070e14d451a8ec3099e0954788877d12be3cf403ec5cf01bd014e016829b0122025402186071c9a101400b85e5082208746a285c5117a18ac03e80d10df6014a03ec5fb146a04ec0bc82d715ed00b600b80430b2217942088267023208742ea829100fa356c2e58a29028205141168d4509820eac2fe8a3908f2123c308895f005a07b44f8820b033a1ab405acae905be300a021c0170bca104410e80b5192e00ac6a285c51ea620146ae86791b1a01f445e86190c5612942a484f7053615840218e1881a700c470540b5802e1794208821d05b218241778a391a8a3d4c40286791b1a1e14292807d05363cdc09d80d31d3e0b5c780407d8522379c0a0405d94de0a440a0401f801e007c31a817680a7082c449404382f2054200bc0430c0e181400b805d00a601f42fc85f71cd901f602186050c0e01740298b5f002e0a64799807d172e09546c285cb1b822d5444b405380fa2e5c021860700ba095400b860504e602d43fc889b113212c46108ae718a20ac40298be4816b0a5403ec04300ba005c6c285ff0b22086c2ea804505a6356c51485fd098212447ba405d802e010c302860700fa017479b8ba100ba2e5c1df8295016901760218605002e181c10d8d850baa017466d8ad283e712ac25b891680bb0efc021821b0baa17fc6c2807d007e005c303805d04823514218407d802e010c6c286050c0e3b3410a807d052e3cdc3d580b515a6019c2fc8cda816b010c30380170ff218144008803016a265471e8a770fe902d615785fb0ffe1cc203ec0170086361430286070436175466d8ad30baa085476680170086181c14c87f904e60b245d3405d859209cc40440178086181c03e80b5002e253412a8135172e0b9a00bc0b500861814303801700b204e402e81f31e6d017603e80b50086361400b80591ece04e402e8eb2802f02d403e8043064e3cdc5cb840f1eee005c0078eb31ca61e2a207c327172e01f408c80430c0a0abc2fd8e630e610c9e05a807d008636142ff821b0baa00fc11e823f059209cc57240b580fa010c3028607042a02d44a68255064e04dc44b8b0f112217ec73143278086181c05a8255042a01f4173c273112d02d610a807d008636142ff86050c0e05040a380b51e6e087c03380b70bf217ec7db847719b6130475983bd05cd02d610d85d50b9607c44cc823d047e26b4759407d8086181c03e8255053204d404a813b016a224412a827302320abc2fd87930e6102d6021860700fa095414c813504e636142ff821b15ca379a03ec0430c0a181c20780b5052e3cdc03e813903e702dc4b98116816b103c0218d850bfe086c2ea8cdb1452356c2608299012a024403e80870272332c05a806719b2351451c8b1901e2386476b83271d4614d205ac5d50bf60b2461780b514720d54587895508fa2a0205ac5d50bf60b24021821b1ab613046c285cb0bfe28a466d86050c0e16442e283bd1dd207cc05a447d88fa2e023c9c8d11d7a235a05ac117016a0f52207c295008618142ff8141012a01f42238087012236143038591043617542e08cdb145213042078cd90bfa35145f88d191eee) (ReplayFast.packedGroup 6 0x18a66f9881888db2ff447f88e3110a07043cf845a81b33cac08a880305ce3e8c0d6810907b21f0c2368629021211b41ec8d6301b119a667087aa81b323dc473883f1032240c1cd806d01b118a63fc84c51dba0f8c41c88e10c4e19a2236c8e3107623cc6e2845b9ac6243208ac1ad05ce200c22d8f2b092e04241ec8f7f17fa208c08a87ff08b319f40e084bb0b122084324818707de18a405988130db21b6c28887fd08b213b440b846d086e16aa410c1c1101e23c406189d5082a12d4369874309051ffe0848f7f17fa0f6424b8823022a3dfc3fb8bfd110612d40848e37092e25ec2e2861f106a1d7e38a8740822b12ec2c4857b102a23fc47988850a2219f432480b3030e07041f781150db238ac21b875f18e2242a22dc803035a0b9c410810907b2358c5fe845b105620dc3ddc67d0715116e3dd87db0fba116a3ddc15911221ffc42487bb0f7a116a3ffc8810ffe23c2448c8f3110a21261f78ef49047222440c890d0efa23da410c1ad05ce14ac41087b10f6617143198c249043358c7d1852b1042171433c87db0fba3e42410c1090b8a187c2f887590daa05641ec81d31bde032a401cf1f05cd20062bd87998be2095c38a85450f321a320d6c2e70f6a1edc22d4071873e01c43c08dc303590b8e28882e28feb08246b647c397fa0b9a3adc10910d50b9e3fa82e70897358c48f42e79d361fd4173881d021224447a4884307b2131428a875b120e30cc225888d1a563e7c475475b82b21d6c5388f5f12311d6e37c81c11119112e28a84bb0fea3a6c493858902122444173881d07b230cc294888d03823bd40c185351a021a441f280690d9a1d6c068844b0f851ffe0e086f88ff313140ac8bc68feb3a6c173810907b20d4c7648f491ac6010c34b88450c4233bc4e8874f111e0ab45388c33040a168448d89091972154466184f71b6108960bc863d04491f0e0ac8d2d1902076a3a2c68d0e8a08a21acc43913410b9e08483d906b20b9c493887312223cac4468da1038224644ea86cd193e3d1430488d885cf0d6434b82e70da3358c49042e78212244c1ec82e71e56223a173c8750a5a36840e0871f0a9a246c06189d50da21b4c38a86b91cd20b9c4848e7900d2025c30480e1025e22b418288da8f57030c366873d03a639fc7a74793921a238c27d88848efb070431443598efa210c084891107b221cc061879307ca23ac1ac8157120e074c2cd86d10afa1c5411480428f271cc4378c0d1122221cc061884302b20f8c0e989070da21b4c29487150e8634b4378841309950d6606188eb02ae074c36986b90da21b1c28e806d1476387c0d48d310306038447d8cfd06b11df629e810907b21a5c74d89130186042c398cd63008515063288393831e0e4a179c4390a36162c0c386470a821f0a084cdb318ee14ac179884305e6042463b84f509de37f4102857f1a8e209c4158839038214f468c86810556343c41b883107d20ed40c386471aa2376c67c883c8a7b1a5c42242f3821231dc2958dfd040a358c1ec82f30a7a15944398d2b13a22232179c10918ee14ac6b1853d0aca0cc41794565859621da179cc770a5613d46fe820507b20bcc68783e910e63bd444642f398ee14ac6fe82051a8e0f644398907124e223429a8ef500e20fa41f883ef05e623ea29ec7310c0a1cc40848c770a56143427a84ef1bfa08146b1857f1a8e16341ec8d190d020aac68783e9076a1594236804309761df477a8cef19da220c44388810e9e14f421c8cea8efb212442e886d1096219443480ed0872191c77c849e8e63042463b852b1bfa08146b183d90086188437d89d11d351bee34b888e8deb211434b884282130e0c084466991e223844818185073637fa29ac1c1030614d2085c15903a61b4438a8cee821304246fe8c77041213d468d41098afe19a463b8ce7041213cc4e68109021638ec54486f50fce3b4237ac669151215fc63b8ce7041213cc4e68109021638ec76886970fc519a66b180431bfa08246a383d90cd221d440f8927108a242448d85750c4233b4677815900da12bc21c87090a861d3c0c282ad11fa35bc24c46699ac6010c6fe820918ee351c74d8ec90d2e210c483891902b212bc37d890700da0f641f286f501a219a447d46fb9a5618f40bc8b3a8deb0fe418f8e488de324442de891885af15cc16b46ad99461d3a334c1850182183628a815913e6074a2f3c51502b2069a29ac5151a0205644f944d999f22462153cca9054e009a24bc57d09b111f6074888088c72dc43348b6e8897104c21b844b08c6241a207c39d18c10e9e0ce8823073e23ea1acc88d074e21fa1a2c34516ee0d645a1440593f226c453243ab9a56365a0aec863105205745d84391869a223a1c3ce0d0de10d360c181c10aea05644fa8cbc864f191c69f42ef86420e42029c20300a50b9e3108e93106a104c742890885c715c47c142df971e2dc40968a0085af15dc48640b5824a04ac4ed40738252292202fc82306c9014e2968d7c80870b2c437402d903a241c25a8910802f005c01687d9008600b400b8e910055010e05a8017005a017c03982911b920b5c2978043026a384a021c017005a01cc2e2805f016a0b5c292852f09ea187c6e4829104ce087479b8e2f055e17ec02580431a66263c15080151a363a7c75388ef059220d46278c3d17862cbc2fa860d069a))))) (q (q (q (ReplayFast.packedGroup 6 0x42448385cb095a0ed426c41e9908620741088d1911f606140f48973111907a60e08a870d9a327c4038605123106b634e82af0af603643ef81ad03d2222c63a8a8d01b2222c34082af0d1e36e45cd8cc5026e2dcc1ad82b883d3036442083d903be07041058d190c0e23e446b8ec70db21b6c36786c703b2191405f8069028d06b642086810d1e084440d8db9150e1b3464f88dd089d0576145827116b1045629184248213160421440db8a9e26e206cc15d01b2036c30283d903d23d241128327021204546b181ac822b067408a8f490c0a0d7c1ae8f5d0f8e0fa43f981c11a3e1734534435f92762232084c32703d20364084893b12210c9e06d81e9044a03647a4815d0c0a04241ec832706be06b469d837f0c0a346430387f3071e205c409880f1012146c21c8cc3030e191c1f2438f838236844ea88f511a6378c366437f9a76181444387f711061eac1568cc30c0e1fca1afcd630f250c9e06d81e9044a03647a4819d02ba04241ec84c50f2604540af8d130eb21b5427d8e3703a508965e480d883d3036c0ae80d907b20c9c2bc822506be358c0f48565107e22244738cbf1eb907a60ae835f1ac6089419380db01b218141ec837f0a563d743e383e91a32348430f838f1056045441e8837106207040c380ed164a07a21c7c9d110fe3714440437f911a210c69589d086bf0894193815d01b2036c34081090b1a05241bf884306be103c2b285210afa34ec7858d4b120e207424389e286ff3c8c06c42258cbe1cc432f832702ba036c06c83d906be08940e08773071e0452112c0d902ba036c32f835f10fe0894415435f898a1fe43408149081e0eaa193c0db01b2057408488e310760c9c488864d1eba0fa47be8d1b11090c9e084883b08b6036c08488e3044b197c11240db81b6032a112c19d098a089206dc0db06bd045630281151066076e7a4880a81b7036c0ae839d01b218141ec81db064e3d245e4837f1e420d766f2881c864f0c9c42141db81b606746b181db064e15920edc19d01b2181c06d839d055e18140ae810907b205641ae837f038227440ed861f0d9a272464f89191b6a23621aecda506b90dfe193888c86bb3c8c378881c835b18a444440db87c605741ce80d90c0a0f6406d81ad06ba3d246b1862886bb358c41f41ad873a0f8c06d80d90c0e1a0468c815d018e0abc30281090b1a0f640d68881110e20ac44486470b0e14b47a4857d06ba34ec45787f702261fcc5258a4d1106250c1bf866d0cd1036e06c86071a32057406382af0c0a04241ec856703be18842b88f4901b6044c3f985a914a915c60e08579106220f441b80ed07d6061c59181e88acf181c1578605035a221c4158f4901b61fdc08987f30da506b65e48da5173620f43f680e1095606b21f1c19d0cbe0e740ae83d91ac6010c063810a873b057406c8109064e346448888f307c620ec1ce845a87c7181c4688f491792205444283e311850e7668c8cb511e50c9e79080d882bb15c419380d91a3236947a48d6302ba14ac2e18d210ace187c4328861073a061c413839b117221ba1cec8891b8a20920aec1791a320e74630815d10ed0e7668c839c8ae31fc42b886230212036434086050c0e21ac2de87ef030e21cc436864d0d4116f606c8327021216f442546a188de37d2311c0d91a3221922decd1917923c8c25f8c611052218c433857d030a275c2b245718ae21fc21cec65f10c20e7411383aa8ae30c9c1f380d91a32197c08486050c0e21ac2b881131096217c430886510da217432381870c4612ac1f585bd10d2146c21c8ef91b5516f669d863d15d915c606c86811a3610040e386531e6217e46ad43e587d63be21afc2af07cd0d6620a857106b10c9e1af8d6d07ca3d24193435f81b20f941038f21064f358c08c80d90c0a181c1af875b01b234642bb832710e621b4413886f1c8a21940c185bc864f0d7c06c8d1910e62174436882710de39144328f09030614541d183eb0db21b6c38585f50ec61b1c388815b0992264c3228d05064e171c02a43e581b218141af81df0eb604241f2860701b6044c72587f110da1a8406846d389562942350c4ab018a29421afc35f1ada0d7c1fa875b01b218140cf86a110a2214c4278f9710991b4620a84a717151a864b980d88b7b191c6b9435f86be0814425435f81b23c8408483e501b6036468c875b0eca1fc441380d1109621cc43280c5198a12fc1d18b730afa0d7c7228ab088db031c0e98d3719ad07f60e081fc88b32f4439e43e38b9a2a1a114c1d3190208a2173c1c10d41091e3aa85431f6506b62de8a411c0504564728da110fd03660d682e702120f6406c8913022a23b4123888f17fa24240e0879f0da1091e4768f2b0da221140ab82290eb21b547d18757103d04560d680d90212244c17383d91ac6248408a824717fa24241f18f49103d0f8e20a888f03820f644ea84b50da61d0c7b280ca848f223c4228cc713a1045608481ad01b2244c17383d91f46358c40f89211e5621140ac83e30f86242206cc0d9035a04541ec810905ce11647a48d630f86091c41f888911ce3df41f78f1f11ed091e23687f50ff2070437c8839048e23823fac82b10fe189c400446d91c6221441d82471219116608483d908da1fd422c8d631a9a208a22ccbfd1a9a1ffc22c87f68fff11643ff815f10fd1ffe1f184591105) (q (ReplayFast.packedGroup 6 0x34942fd892d11fa03841f48efd12623bbc74f8399048a057c31384a908de37ac270874f09321c3c27484e707090ae60828fc70b8a2e4c373408d820a3d8c7e3804f0a66062c2ca815f05723a9c04684cb0986104c69a89c1100a12dc2108e9e857312e46638568820b013c34c82b8811b14cc38e808d0102009c08284750de50b3e2998dd31a0d09ae6aa802a847312c407583050b2d068e0d18d0301c907460e885688293062c10087530b260bbc49b82e8809f013c2ca814919c5013e1678149009e0c8c1d981570b2a25bc11c86c50d8e1b3c3b6826b1e0e03442fd8e9e864716540a48fc8859f16540a4821112e6013c7b1426b87b625f20a4c595073a1a041da8149059e146479184011a1e2e6c0ec86570ca6038407f8023064609ac0d486c3055a381478e8354859f0e7479182ce876b013c1da83b98d3a23aa1dacf23073b0ed4027856f0b2a24a40158fc7076e14641dd8efd07723bbc11c86c70eda353c2b584ad1d3e0e7475342398a321a6411c43b98b2a24a41dc8f628777013c7b185951252055c1db8fc700560ed430083bd07960f7c00b83bb06d50f2e2ca8e9f005623bc3748ea70a5e1c7426585c501121a6a1dec1c7076e3f1c2ca858f11de0ee634c8dc511f90e7626a841f0c560e7464843b5809e16540cb83b317b233f439780e101fe04e42ca802b1ec63bf41da84411d4d0ed62568c590ed21dac15686cf0c86150c1f943238d3a246211cc8ed035223f2072c64907da1a4a027c0e5009e165410889730b2a00ac2ca83b312de17ec74f8f070ed617d411c85f11aaa3bba11cc08b0b2a08963448016809f03941dc83b50b2a0ef41658d85011610041d78f391a362e6c4b982a903b20c8c28480f7026e04e42e5822519fe08e4215804e877b16542fd84c50b0612fa1dcc3b50b2a00aa1dacf23076a03947e383b707723bbc31a85251a1a0eee1bb8fb687730edc7e3859502b217ec74f86e91d4e14bc2d343b78d321f9a1dac2cf1e460ece2ca892881cb165404580e483a703041f081d281cb039400b4359894e0d621a3c34714150eae1578f14873f022c72f439d8a5e3b921c7c13b1b0d0dfe04588ba86fb0bdc3c143778c960ef21bac08b11690dce045837686e3022c1b8436f81160dba1b5c08b07cd0da62478d7486bf022c6cf4051811601421aecea10aa90536395814c839700840e5435b8116258a193c08b1c210c0604587c085df063c3c842e999ca156202ac27b00a90a6623c8d588487022c1b94235811639d20f4c08b133d068e1f68b2c82db090c3e440a387c2005a045c08b0532028c06c89248117022c05180cb81b200aa045c29901b2022c0f480a312c20bbc3dd88f881170ba414c80cb154603643ef87e10a66028c0e3818b1a0e25844b7857b018208d458a85e90346038448b816d011606ec4548069011a0c1c09783011d4d08d606c80a305320ba406582af05de258429987df0fc2341c4b780c111ae0c0c11a836b0b8908d606c88f911ae0fb42998ee1046a1f7c3f0818b038e06ec19383b1127a0dd2193c18b03fe286c54d4301895e1ad435b82ad0d9e190c2a18e2c85df3534174c2e9014603644b042e981b20a6442082e911f206142bd80a30b8a187c31a836911de056433d870905de22a2174c0d9053221042bd80a307b22ecc3c488ef120a0ba44b7806d0a6a1dd444542e981b221043ba888b04160ba2177c06905350ba61ec853502b201a475b82e685330a6434c80a301b200ac15cc5331dc21fa43f38d448533028c06c802b01461a6414c8d5512410a660518699108a21d41ec8cc70ada1e62138c4b1121508d61b485c4845b195417741e981b2222a099c6330b89028e051893b02650766110821f16e5028e68c81e90266028c0ec80d9111623e442088a9073e0f64438834d07962472051c1330c9a028c41b882707961e1441f88390a1e3c8c4158607106218147c684ad1079028e099864d03d215b41e587850146219442a8869077612b4302886c81473c8c32683d9045a343c30283e9014623dc77a888081471ac41cf818501461d4444184ad110d08b643c88a71f26343a112c78f004e03c410883b883d304cc2e2862d0c663e546ad41d99e4604ca0ebc52303ad04ce09980ca83af0254739846b1a2906b60b8822d19162efc6174133826603641154133855e03642bd81ad03ae248c0ec888d1e5a207458680c101c2181c46c86051b06246425881330b2e1ad426f88b683b306b435f81d711f607042bd83d90c0e236476386d90dba1b3c37f8e9903b2244405f88fb01b2181c46c83eb0fca1f8c2fb85cb1d620ecc1d8860506d2106448c82b91c9a0df40768eb306020ba20ebc69d03ae06b479680d910361f8434081c708023cc415786070b96235c3028d83122e126c2fb890e83af1a740d686bf01b223e444581e9035a15ec06c860711ae070435f88f90fc21f7c1ec8ec70db21b6c367871103ae34140a98eb301222f14687829b07620da411a8ec283d3036444581c110362a1c3668c9f0ee2181c46b410982e204220d6c0d9035a210c0f48d19044a223420081c70b762ee415780d912e62e6c6628139026e2dcc14c835b1d660e9c15c4225835a346447d857b0382036449188430a321f943f1868107b2181c46c8ec71f1a0fac36c8ef50f2e1b3c2b281531d3212f44888581076e) (ReplayFast.packedGroup 6 0xcba05cc60907fa11dc00780b9054e39cc4f3432f8066022c0b2832f130919de3048567038e164c1f98b15020611dc272c60308f5034e30480d2837f161c27240d38c0e30140be83f30c06159c25f843107e6036401589611d3e126c1bb80d311de14bc25d86710c3e18640df84a91df906fe2bc80d907b2245c492867d0d1a1e5465181bf03820f5c1fe888a8a1f0364454416982d2009a0b2c08b01b2059447441d382b217c464081d2846f3d8c7ae860507d2359c47241658d36022c353816511ce143c34e88eb000619dc04587c70c0a34641b588c911ca237c3508f8c82cb022c1dc86a70d36000c33b808b1a32237c1b5818707e61f1c11b8c05119223840b288e28d4f022c7b146a189523014471469b8116218233bc08b10fd046e3718adf02362a7a1cdc82710c20e6c43246759e1a21021a8c49b06a1090602282408cdb0dac334423d8baa08f4602466981462582321c55f0a9e011402684928c1f06ac30746419d5e15a22d3c1830e1110462d38f3883270dd41548192855f0abc70440d1882203421d9c2af0765140628080d083af075c06846339c02034206bc0d701a106ae15781aa8c530abc70a42a7854e0342311c2af1c8d17f615788588a87150c06845fb9a2a03421cfc39f01a117e64da80d089d713ac06845f3952603421aec35d01a113a627480d08bb31bbc0684011855e00422e6c2af1189172e15788468b830abc58145bd855e373227ec2af09f916ee64680d0897f12fc06845b5855e355a2d4cf2701a1169e1578cc48b4b0abc6ca437f855e0dfa26ec4dd01a1165e75080d0864f0c9c068458f855e3362033c2af00cd16061578d988ae30abc4de456d855e32ba169c2d301a108be11780d085ab0b5406842cd859a034211ec2af047915a615785fc81bb0abc06e41af855e06ba2b3c5f901a10dae157836a819b033406840cf819e0342154c2a901a107160e280268acb126c33b43bd877a0b0415989de898f2a8415d8bf6877b278415d8a1c87771bf41dd871b14b60ad458984c717fd0eee1dd83bd14b1005600a8e32870f00541c342a7802a0a9a2acc0151355155600a8a1e8aa700546124543802a26b227dc0151a8913c600a8d4285c3005417041cb802a072a275c0151b3508de00a823689b7005426d4435802a10d21aec01506b913a600a8c1c89cf005476144e1802a3c7226cc0151b11135600a8c62898700542e544bf802a3eda25cc0151c31126e00a88048933005445e40f5802a03d20aac01502a90ffe00a83fe890f0054768447b802a31ea23ac0150edd096e00a825a832700540c9446b802a1a9a22dc0151279110600a86e688630054649442b802a3252142c0150b81009e00a802684df0a141378a7e88530acc50243a58a1213dc33a802a873324fc1cc83a5106d109600a850b1dae07bc643413f884a16d409f442595e62bd419a8aee88431744773441f84fa0a24501441988322ac41a18aa488330cd41a78aa8882300547708fb686230c4465585f2881b00f476243f38436087414a86390f7d0ca61f483cc86470c8c5174219843e086c194821887cf0f7400b4023802a087c6e540158046181400a8fc10fc90bbe0c38718802b00546c284111ba603847a38f7f0706358c3ea87b30fd21ef43db87dd0b120704227867d003b075436c401588321f843d783e7002a00744a7809b07e610341c18d630fa21f542a982ee883336147e343f38f660f9e1f38d6d1e8d0f9e1f3898b04061f8400187b887cf31cc304802287cb310c59b834918950f8e31985d906e50f6e2e2813317690f2e1e5811d024a2ab21e5cae3025629321e4c85d10ea0fc442543bd8566295c2638a8e87770b0415d8b11098e2fca09cc139082238621daca6314ce0af452f43b39b2a0f24278416f8a4e05ba1cecb69051a27e21a6cb91173a3d2a0b7c16f1d1d075e2fd81d7190901c60c2807083ab17d436781d508f634b21a3c1c1145a37da19bc1c11d510c8e19e834706920ccc58042f3982e19ac611425f97a6097a177c06d14790ba60368278858b190433c42b98cfa1a4a13dc373029e0dc213cc57502b217c438484eb0e9d09b60c186db0d8e179a122c647136d090e13c8b508473056457841d9869a1a2467b40d78042004c19485fb01ad0746054829c837703a417941ad87d629f20b2c3eb0e31052612a8492827f2d0c19b8b448213056436c86db0d9e1b1c5f4408d81160592001c13f0b2a023468c8607038e10045dc8d1b0ca6000c0a481190c0a31a419783af06d62dcc162804f852a18e47594003827e181404681bb131a076420085cb1a32181c0e38bb90b2a052408c8b0d009e062c04581090c6e3ce41d7835517820eb466284b7018606b471880591d662afc001827b150906ee027818b0b2a052408c813f08022c3468c86071a3613d4329860518d207442d2832f16e60eb402c81ba83a31a742ca808d027e1814200808b1e72331468c8607038e2ee40a48119161a0eb402c8d151d6609b42878f19002e15bc48c84b104721a240e84149811a013c2ca813f1e5a10c2046c1491e461f9c04641498d1e04fe1db808c820b0c7c1168242811b16540158595011a0ae4477408d8d3204fc082881f1ec6057c313808d0ad212c477e413f8b2a04147b1869907be005c1b58fc7009e15bc1008c6d029204fc7a6899118ca))) (q (q (ReplayFast.packedGroup 6 0x34644404025993e1da436e874b0ad6137c74b4001800200940458194804b0fcc2b380250986029a019c449013d00961d88001811e00cc05c80011cd600942b3808b07e6139c261835f00c6346403b408f806602e40008e6b004a022c1f985e5097e1304053806301160fcc00085e5097e036405c802500560ddc2b3826509e2023a053c0d9128101f67298c6e809f2064409841510290006027800100662d34019817d01720094000804f00fa06cc1498baf17322e9431c80d280fb00940be82d5011603640bc821104162dcc053807d029607bc3758140814f0fcc06c84e9005501f60be8b730b260364015856707e60d442f184bf0c56070a027c3f301b201f402784e90726029c105819707f20e5a053c07d000205f401982d50c720de459f8b41167a297c2ef82db03a1013e01980d9009d01f601980d90c7201f414a8eb280fb00cc31c8001017205f40b2807d0a660a541cc8b9f1752034c5ca407d87e6002e27486788003000403e85c900660b540b2833908320a04018800b0232037a005c00107e603642e2800b0bba12fc510802a80170094019807d00160a6c01e82d50002059419c84190b920a0465d86ed0e4a17b42f78449034206cc5bf400b806601f4000816506720a042e280d91d65000600085e5011603bc1f984bf001618ac012808b011f36340bc400b81160fcc25f861700020094602800b06be159c05c803301b218f426884cf04ba029c01583890c0a119404780970299029e03182608003032c04580ef004a3014005807d0b9205f416a8001014e36340ba40a780660a5406c80cb1d6500062e487770ef2334c3728213197631740b68a83151e00042ef80a682eb197c04583f30bda177425f862b02f105b61098cbb1539032e045802506be01f405c80330c72099c4d1882f00c605d203ec025017200cc04580cb00fa099c0b6835f1346018c0ba8631146605ee13e8a2a82eb0fcc01e88570b72367472980d082db05940ba8e57068630c203ec16500fa05d40b68343189105b603e80250ace301416a83f301b2139c0b6802b1a4613a43514175866a0d3c61d407d804a301416a8165001601f419a816c80fb306c6228aaf00fa311a0b6cc39154e30dc03e8c1281df0fcc274827e80c70fcc031805b053603bc18e8bdd0c2a12fa077c019001a133c31e853302f5032e0b280cb18260cd460d40cb82ca032c5ef833517c1032e06580250ace30140be816504d205b4095807d02ea0b6c18687050e0232b465980ee82eb2fec1a1817480fb04ac018807c82db09a40be82d515220b6c0b640cb985605f45f58269019605b605c8033052a225a065c2db18150096012816d1e46032a069c2db112d032e06583f302da13a4602803302ca03643c282c9182a2584477815f16522c1c19a8b1e819705b41f980cb0c56034a0fdcef111f105b6012817d01b22dcc015413f824a047c4f0411b8246046a039cadf025a01ca012c03302ca0364012820b027d0096065835f017200cc1f980d902da063c0fd828709d200942998d1917f2268c4964287831e0d7c04580d90c7618f430a8c6b0a4e0a1c5ee839707f600aa143c0d904bb1644015416d806607ec1438c05017200cc16a816d012616bc31c828c82db05941a081411b0209740b6850f051a319c755416d82da107c499428780660c240fdc16501b2083409f40cb87e6159c0fd84e7019507ee0fd853307e613a468681c283f70fcc27481c3050e3c8c6028d0d02ca03641ec852f0a4a258474f88ef1d4e057c37c89290a8a07ea143c03302ca03641058286851b225c287885510f2227c45188a107d60bba143c3450ece2bf2077c0ef197504e63188139050e2ea213fc6150c7507ee0b283d90c4e15cc3a240b9980a02e20cac56707e63b9c30c8ccf01a7149406840b98c0e036404580b90056159c1f984e90cf217142928ee6817302e406982d902fa00cc16a80d9032a07ec005828d054e082c10681b30232038c13f8a7917462ef410b8289063509fe13f830d0e0a1c046568cb30426301c10b8abc854f00cc069867302c90a360b28bad18220cd460c41fb8066034c5848164838712fc341861c832b06542b383f30c0612fc1f980d90862364401541958ace0fcc510860a82eb30242698c0c82730a34318411596da29ac08e8acc81730b5408a80b901fa1aca05cc1150172164c06c83fd038e279c2f4810301b2160c1f9856708ee11ec2dc8174822b02e40698033011603640bc8bd901b205940458b090c0e10841d240b9897a02e42c9817d07e60ff40e38115162a062c2f48527020e05d42dc8683088e1af41eb4115838e0ff40be808b07e603646848ad1038613dc2b381151c4a2cac1eb86170465045606c83fd038e34240ca81c315a205f416a808b07e615342a783d71656045417f81fb13ce02f413181390281045606c83fd038e3424069803302ca07bc5c78b4b069e2dea05cc2a7038e0ff40be808b07e602e458a818b09b619dc2a783d702ea0cac196811482eb159c119411587e6135459581148173159c29184bd038e0ff42c9817d05aa022c1f980d91a122b440e185070a12065405c832f0a9e0f5c5958175022a10941c341758a4610340ba432f838e164c1f984e4854f071c1fe859301160fcc06c85830ace19dc6848ad1038605e427b8507032a02e423d85b91dbe) (ReplayFast.packedGroup 6 0xe0c4938c050012018c40f818d00c60e0c43a83e1005221d40ce86671ac63efc02189d1111d00a6031887507c206340ce83831ac63efc1c88042801300246fe40198d2e241a004cc05038601dc0e3800907fa09940ff40098232011c03b80d907063eec0e18d470496071c00485f704ba0464039809b003200a46b1843280530364537857f092617042af817707aa327437e83bb05963912004c5f7070601dc7dd81c31a8e33f402f825d023215fc2c6862901aa072c13f838300ee018c7dd81c31a8e03641258cfd00be15fc2c685f70232097406a81cb038e188c24383690c52095405f82670b820b4423c8c9700120494137812301962fd4615802917ad09be3448ae0824b048409682b315b10026004826f056604944f6426f93de289c50e8a2b1426171c22886f684bb036408c838300ee3eec6a38c0504de09740e1824b19fa017c0e38013001e15fc2c685f7035e01cc022848b08f609fe2f2829684f32304503407380e60ef212ec00f0c5200fc0d78a6e80bf04641d580a100be0972137c1c300ee0ff4518826589ee31da125c119077e18a412542619cb6217212ecadb1446048c60c41c383863012035c11900d5070e08c81c30b02036412e806714dd097606c811900ee070c2c0821903de07ac0f88d631f7615fc38f8d471b16157c4df83d307663a542c781071a7210d20e1c07703d607c406c80670386190c1e941c380ee07ac03381c3002603642fb857f0b1a29bc245847a80bf0d9402f83a71085070e0e18119001e003408880130b7216c411941c39ac604642bf81c30026121a0e1c4710afe16046a38d8a831b36cc0c6414d829a289a0c6c06307061bd203bc11917cd018e0318c7709ea15fc0c6406398ee14b42bf859b0b42070c031882710d2212c0c1860510da181c68c885d10ca3c243238dda80c7070c6b1838318ee14b4021857f0b3630142d084f507c2018c41c882b0c0a20f403b86071a1e191c0c3883107d2376c6d740638c4233bc4e8875900c61aa46bd41c39ac60e0c63b852d008615fc60285a10c0a21cc48c8843111a15ec1f0815905ce03b430388d8831b346c0b7406b80d625a20a4c3f706e9011e2bf85a502920634058804701a906362bf81af18ee14a4290847282c304146b1860501b205846b6852b0706170c101855102f206342838505087e39bc0ca8227094607fc1f4825d03861fc402783df165d09765988b3903ca097420a83df10dd09761ef886a83cb0f7c43441c3844e070c31381e510d220e448483df0cfa2b0c091827883cb12d44358913107619f417441c3921a12d4481419582f2218440588e711c623846f887f9096a2ce20c6c10502c235b42e1854d0a9614ac2c6821f0b9612940f784e90a1505860828d630c0a036479581790c7a34ac0e1811f044e2ccc34b83df10e5047e34b88ea821b0f2c54b8adb023e3062082cbe70c0a04140868d6313a504360828161021a2444391890c82c321cc391886e821b09741328105021a1824302844b1ac6353446a8889124220644818409119a039c061818c821b14b4302821f1a7a2ff426581b10366247c352842302c213c430a8ed2820b09742968609098a04140ca8d3d1bb2323c5fe84cb1c0e02042d888ab04c22074446891110e623646bf810d0186039c522826f14a50656082825d0c1218140ca8911110a21ac48988d10b86070433e83f11a9a15340f288f2832b0414302821f032a223c43a881f124e24240e080c31b6e23b413ec60109f50656082825d0c1219f40ca88090fee1fc440e83f10382170c6a6854d101e07966ae8649030e16aa0cac105098a09743048605032a212c43e888d1c6e220c4bd84b51a9a102444083ed03c9065608284c504ba1824302819511b2217446780c3096a10546a684091256079662b8d8f15750656262810504ba182430280e707e206544398869096a10546a6840915d6315c6b2842e832b0fc4073821f0382030c53486d90d9e1cfc67d815f0c02065448384fb11c1065625a84150905063625a8aeb1c862aea082c5130cbe1314132825d0a5a182430282d70c421a5c46d888f10ea244c40f80e71ef607044768e4f02a606340ca874f193e3b1c0f288fd07d204120cac6210a26197c2648e690826132c0d0418d911e207c46d80e71226063c0d8818d081223f469e810d07d6065457542658e5a09763048605041235b41fa804304ba249c40e888d122221cc46c884305ae0fc40618159068d097612e82091ada0fd4304860504ca09f413f816f19720a062a68eb884ff082413280b705421a7c7328d3d06ce09dc0ba427d84fa02dc1508e650bf618f469582de84fb09a47038115822a09f4521812b158d09f60928f1284d30dec5b68acd024227f2132c697103d097610485cb03a313cc65c41c390ea24846d188ec834304fc4834195805a12d409fc6971211029e0398009014e04fa0bec2090b3905be38f87cd19cd05461968150827f04fc4f741699e3e17ca08dc5071b0205bc0b44073823601ca0bac8a1096a228a0b6c2bd1799053615e8a0c82970af45e540ef81de0ed41608b4681df0ed45b582c31681034e0018854800f32cc66483170632001c2d682a28197309c2478a9e817311ac1ea40a7814e1b8c00440b590e6000c49140a78dc602d204fc31f06dd023e40d80030fe101de68c883680c7)) (q (ReplayFast.packedGroup 6 0x17442b482238012000405187b483570c2400085710ba206ac111845b0ad22044004801704f619ac72042238002047c2e8856900120f9a0d5c001035617fc2b885e500120a5431c82228613174412a85690002087c00486030612116c1f3811e86130ffc01542ff841a0bba11bc001046d0896000822485e700045c242ef800222520eac00103a90ba66e288f0856f005c000c36b000104e609c82b685cf178429b42e580062582008c0090021092e004824a858b18f429582c481b314842be80d90c6638a471342df8c7e0a1216bc3eb111d0aee1248ad505762b7216ac2d505ae0b0415d8b5a85af3dc45b542d594c2298a163c3611d750afe20282be858700fc2c742bf8c7a1fb4406897110310ade519882f14110abe32d87fa849b12ac1574247818615e43c689d9082a091a0f1c24d1a59023e047880b04ca1eb420583db103905960b2808f901e1fc41ef82b710361a7440e81e302ae023c3f641e39036013c3fb82650fe2119c0f142b7901e013c3fb82b5009e05ba15ac2651e42207432381870afa206415b82b51025023e49d8264809f09940278819011e1fc4790881d17921fb467787590d5234646bd880e809f013c40f808f0afa36fa00ac0150de50ade31087f109021fb40e085290a26191c2b981870b160adc3fd83a11a3a181c40442b7812e2cd215acf21103a18842bf88151ae6181440b42af8af2030c6c98d6902a61cf468b40a19bde0282153c3dd023d05260a4836f023d03a648580e911090a8e47f84ab120107ce0f9890e8543246c40f84ab122502863f880c510d5015e01f80a1013214a402b4293801212ac488428d8d2e22aa143c3e110a909ee1f0887282eb05d43fd426f8a66154a069c0d311510996027881e8493292452782b3148d05a623e88f482930c8c19e40b384920afc16082c3132d027e31684be80e314cc32883e3031e1c34672831f013e1504148803f0bfa016c1ae404f8d1e25bc6b18ebf17fa3afc40c80091026013c05980710e9d02ce2888009102a15dc039ccc7099101c675f85c30012205440c87f110260d6440b860101b2327c03881c10fee3cac0398edd02c20fe471140738f5a13ea038cebf0b86002440a88190fe2204c1ac88170c0214442a8854f0f3601cc0598f2b0c121dd43f68809101e056403886f90ff60f840b440b38fe21a3c3fb810501660d6c0a4880e821f15dc7de408b801200aa002c265000a022c2da8000800b099425e8d7f180a099425e8d7f0bb6086c26084ef000a043c0048ee11ab600aa002c4bd000a12241374279841237ec105426f84de255c159895284df0aec15a89c484cb13e4277846084bb097416380051bce022c4c382b3130109761b58977130e0af44c0424984920afa12bc03d004d092e7a985688493254c15e894a848309046ee82c305822ea2120ca9715560af453a423783aa09ec0a7833b023d088e05182e4844309e415e8429140d07fe0b88faa83b70a3c7e541d586e60cfc08f41cb96c62e0c15b8b4a83870abc6ef41bb838606ec16082bb098e19ac5f741c385e6269415a8dd5180506ee0dd8a9705662a2a0ddc1bb0cd60acc55041bb8cd62a420cac77f187e1994620416582ca005a08fc07311d22184001887f023e08dc0dd4073823e070c0dd811902ca072c47286051ada05842e18195040601cc7114195837600244718119023e2ff447084b51ac6239c43080c304461fe40ca8d8f14b9072e00488e303762184061811f0386232408c8495095603ac0e585a31ac6239c7cd887f040605e43fc8ac51c2e29720e5c1c3119206ec075800911c6218406188e119861d1c3a6873f0d763d3c2098df111ce0fd427f81531ed2364c419820310fd047e43081cb10fe06ec08f88e5077223a400488e31ad2364c42d873d02a601a47a7841309fe239c2328df0839723ac34b88ed1736047c0dd81c311d61a5c476811902ca39841d78bed1a35047e302811f11d9070e0e581c311d1072e30488e503960024471846f037612ac43081650b36153c2be88e71f3621fc79587f9013617620e5c8e50012238c43088e1039614b40ea8f6110fd075621c81bb10b6364c4f480690ab5072e47088e510c206ec00488e3018620cc03682e31ac6239a0e1c6071ec506ee0dd887f1016218400188e900123c2c5388fa31e9230cc47188e711ca18f469581790ff223842538b3a837721840dd88e91ec6070c0dd8165002e23a434087c70c0a342c46483e111ca0fa407686a11c6a29a20e1c249037706ec476811f037623b40ed88331ac6239c28a88610ff212ec0c181c102f20024471858b0cfa075400e86c50d222ff460a85e70eba23846f8844d167106ee30288e503b620cc4308d6311ce181c68c88c911be36d41f58dbd1d82103a00ec1c1003a37da0c6c0b7035d05de08c8f6c824b00247b6412387e61592090c4af037501c628e8070823b395479b40d18442186414240cb89561c8204dc3e108d901de045855480bf12ac20a805f024e048422c8c7c80e7353420440639aee3a0a02fc733023a0b8a023c5c50c5a3e5406840298b6e15a2004c0090706011c40e86970051011e01486970afe0e0c02385a11119011e1c18873180a0f84014818d033a1cc443981c10af614540ac879b04ae212477a82e711d6187c47d83f101c20c7c46c837118fe090411e402980c6) (ReplayFast.packedGroup 6 0x11c6d28882808f032c47f804705b221a40ef80fb1206042c09f806b82b2162c2bd8df70f2e01ac00e410b82b214542c5857b1d8e0fac36c8797003a17d434384cc8197002402e406b8db21a1c30940198196242400c805d00d6220c0858c0f1071042e02e810b1e3e23c2085c10b11c203ec6e28902821703ec481805d008e01ac44180cb121221a479588390a2a14ac16c8ee1021623c44dd88a10b8a17cc30f81d2821701ac3ba888281f7358c02e40cb80d6220c02e80cb179220e2065c8690196240c02e800911fe030c790890700d6220c677810b0eb2079435488e1134e35ec47840cb80ba0024302806b110612f42be837280d70174434806b1206032c07d8497120e1a5c48480090c0a23fc126890081f7011c073886903be0b6407d8ec714d204fe4788d191d1103ee47081e510d2070402e86d90d9e275400488fe819701ac481805d03be0464458406b90d215d425d81c1008e01743e7806b120e3c844848f450db21b3c33e800911fe032c67d890102be09f4470406b8d2e242402e88690012181447f8f9b1201011e46780470c0e2422023c0fb110604fc34b890704960174295800911fe1824480846f15fe204c151883910d21f3c1fe81c70eea23c402389031f4e3d6c0b9816b0a121362023c1850496030c2bd81590136011c039806b0cf61a24306413f81f6220c7b0805c81f704fc409805d01f6241c79089090cfa14ac43481c10b1615ec1258f4918ee20e43048d6311fe2404481846f097600743b083ef0d9a23c47948596827f0174434800911fe3e6c304890081f7181c09f405d80ba21a414388f1056a220c48280fb119e3b1c36d86c7055e20e428c81a911c23a9c051820a855f24ec75342879a323a9a105c9050d3a241c3e7854281f724143038eec81a7032414d407380e6034c416892d12763aca069c0731d6601cc06986051259034e03980d31cc60adc1438c0481a701cc45480d310f221542b781c1114a0abc3fd819d0416060c62c87690eda327c363844f01c20c4445080fb0ef6228a07dc0fb0a3215bc6b585e7034e104c453815312910c4603980d310f221544548c590ed2327c6da856f03820abc0ce820b0892197c5c6831116d90abe0c184b10dae201a146c57b1f3105d60ac824680e721541c98009051a05d445082af06be002445185790d2e22ac6b188a70a2210543a0871500e50a361af8bfd05190e4e004835f11460e6442a83a1114e0d7c33e868f0b120814103839310f220b40e08515003a1e6c1f48503113a0e9618f834e874315f41c943998d2e35b4455439386be170c146435f90aa0d7c4508009114622b479088ab0c0a22941c982af0ff6354c45384bd0afa09341b9887887272154456835f114200244518605114a3d244168d631f4a229a1afc00910aa22b445185791e4222ac0cf86051a762294453899b08de144c1af8d3b114e12ec30288a50b0e3d24619882d10f217c40e089d10e2a1a142a3435f914611bc15787fb1f3612ac43c8de904060564416421f843e0024336421f8bee087c158c67f1ab50886158835f08ae0884000424b84960e4c1f9839789d23ea21c9c271070f047c15b835787be2582125c24b07250ba61c3834b06ae2c9a138c2e90f1507ce0f984b704e10ba629785330a4a14343268f21023e346479187c70c0a0adc33a839712060ba441c43978d020e5c48a88d50a7622221cbc3df104e189c6e28ee3095a23d203fc21906ee02e403f820b04810e4e08f83dd056d08562e286790c9e116a000c0010429052600081488443000411040b3800202ca038c00100e103be00080ee837700040dd40b9800202e21c8c00107750e2600085d881af000406b438780020f9210cc001043106560008194870700041df437f8002231a08ec00102390dee0008da285630004158437780023ce21b9c00118690dc60008eb486df00044bc436b800232621b4c00112710d960008a7a86bf0004720435d8002388a1adc0010df90d460008f36869f0004679434d800210aa1a3c00115710d160008c52868700045c0434180022b9a19fc00116650cf600089c2867700041e9433980020f4219ac00118410cbe0008ab4865b00044f243298002299a191c001146d0c760008b6a863700044fd431980022de218bc00115310c260008a2485ff00041ea42d580020f3215dcacf15910ad6482800310d10aae0018916852700040e383fd07a509760008b82839700040e541b78a5a06da124c0010651013e132804f0fee181440b87f1001220543038d1910121fcc40782b507d60cdc2cd86dd080e204a0d7c9eb19a902be48588151222221447f89671075005e0008cb9002d02860008d63002d003e137800f015e0f840d78607014106be30380010c0a044c3f9824915ae0aea050c0010012181403380a10fe6293a0b2c0090d8102be092800f84de1a042c8820d001e3db4311825d092218442fb80af098616f41e282fe801f09bc1068241035e02dc0078309022a163c1bf83e102c9090600082d4835f09bc12082ab035d09063298657041a090418484e10d8109be00084108483000410d821f0699028e00080a283570a4c48c401f800215c40d58f370ba215a4004801704320f7408f8241061a06bc00f827b0cd629ea00fc26f003d0c36000800904320ffc33443098002083407741ab8356)))) (q (q (ReplayFast.packedGroup 6 0x174c0268351061a13f2026c2230b6a013400f808a809b3c5c10a401f809a007c2b68005091e02cc1a8404d891e086200fc5f7000a02cc247801f009a0d4200fc0050ac6356c26183c3144202cc004848f003e01fc0dd80148167158c2ab855d0aa2181c27e4005825e02cc2da800500a21ca2059c12f091e02ca097c48f025e174c0b58009030a086c1588193196e00ac10d8f170b8a3b842204193812a10ec01541858ba6061465b821b001215640c941858b6a174c004819b0c6a06120cdc0090b8a086c0c9c2b100550616015800f045505ae2b6848f02d602ca0c0c1c1048902ce1b480b30e5105ae247856d025f087c1a84005897a001465b40938126006207dc27700e5028e110809b88ca006202fc097003100966a48018802b005440e802500be3d24688405f804a210c051805f0136246400a881d10e6358c48f800912220d6400c8c85186623ac695888d07be2742051c9230d3204ba02fc07301f6210c04d8919002a207402f88d910e6028c102888d038236d436c844b016b17d436781590ffa14e42f840a38136246443983f5123e067c00c84a71a51009600a881d11f6009405180b5111a08146fe891102d6009447d80a3002a207405a8c33111902d647d80a31086026c48c805f11b221cc07683eb016a24440858063123e34ec00c40b591f60024051c8430136246402f88d910e6248c05a8519111a3e3425480a2804b23ec04d8919002a207402f88d910e606041038201004a248a0c0c8fb0136246402f88d910e6060449180b5004b22340768ec7004a028e48880a31809060647d8015103a22cc488819f02d7026c48c805f11b200640578fa1124d04c6262833107be189c31e8344825f3464493409b81b6026c44640db802a207453880b48137036c4918d6300be236406d89230c0a249c1f8867d001224442c58015103a21cc48f801d1e92210a00ac09b002a248c06dc6051db5026e02f88d9002a02d444680e7023208344918919022612c4566402d9a8e006200ac09b0232017c46c8873001224440618015111a08240e080e70a5a036c255802d1232323c3028073124e0c147a286dd0d7204bc034871c81b70054439888d00be236407381c10012244406180db0c0a249c7a283f10db21b7473d86cf0d720c0c18289d5026201cc1ef806901a623aa06dcf9b12310056065805f11b2036c48c80eb0302005447d80091222249c1f686491c061d2c3d282b881b7026c101884301b600540b5809a8303005404d800912220464255802d123205ae30285290b3631e42a581f103de34d4173834e802b026c10188430fc6065c06d85290b36152c2a6816b035634d427884cb084e176c2eb8237002905ae06d859b0a9614a400489110fc605ac21f8d351cfa13c20b5c8730186017c46c891901d611bc70182ad0519036e43980091222046400c802d02ea112a06cc1c707f20c7c19c409b90e60fd448f8dfd033e244400c80c30531017e6eb80db10e60024488857902d62234304891915fe20740c0859b0032017c48f852101860ff420e88430a3a01b438b841309ae054c507846f0356026c2dd80d8830321cc004891102d62234304891908de2bfc40e81ab07fa1074421854f0afa0e2448f8159013505ae4398009122205ac40e8f9b0c1224620b5c873038200244888607124e3d246b188430c12247c48c81590a2a3d7c00c859b0cfa01ac3cd838b07d223ac1d288fa81b721cc0c0888d038205ac48880db0c0e249c2bc85890c122464237827b0cfa3ca419e8dce830305ac06d8dd715fe3db44398911018e09ec18b416b8012375a0afc63900e5036e60288730c1224641528607124e244406d815f111a05ac25484a71246006433e838b11f60fdc1ae859a82d721cc0af888d038211bc2bc8607124e16240b5859711f619241f789cf0cfa1e820b5c87311d60f7c19a415f95fe02d206dc8731222182448c8603054a1f8c40e80c30956198c44682930d0612fa057cd630c0a00240af8f21019600640578185009e08240c080db0a5a013c00489511e4205ac48f890d0242216c6c98c5511ed05ae02780091e4205ac48881210335060630280091e4206020c2c6050012057c79080cb00323d241658185110a064c44341859e92002479081850326244441d86210902066e68c88f2830b18140048f211232242c41e8a3f0746346447a40af8c0a00240af8f21019600640578f4919720b2c27a8ce70a9e1a541f481850336242c035883c8337070465c84f519ce153c34a83e90c0e14347a480091e42064c488883b11a2060c39b81d90cc214fa0c9cf491e423e5c7af8159108506164468885110e066c73840af8c0a00240af8f21019600640578181911a221471b88871aa62222057c04f0c0a00240af8f21003202bc06dc9191216245406184b5082a1d7c73440af809e057c00489511e420064057891f02d62442057c0190872057c02781c100122544065812112ce02bc42d89e91b2605ac034818102a606dc41f40af809e18140048f21003202bc479859f0cb2036a0b5c0c31ad2105439e8e8a82bf0064004886b1ac621bc302886d1e4221cc7228e70827f0a6c0d981d481f7002448840cb88020dc402ec26f09d5011e0c9873480330064409805d008e3d2441c404780ba00644098047110608140658d6d0341032e02e80191026) (q (ReplayFast.packedGroup 6 0x75c6ed8018824f000c68c88f9024e181448b41278056000c3038f191d663c2436d87111a0a248a00fcd1911f2181448b81210032119400f8c04813f14c400c407580ea00ae00183f30bfe13ec13840038056027c00187df056e180427d812a813f049c498809f009e000c48b82b70d1200ac09481fb0ca21e1400c849d0e8e17d46978d8d0a4a24a447785f112c104a615b812b06f2027c0278127126204a41818305027224b2094c003124a09ac477837900061f7c0938931005608944b08129125a39dc097892917a6097c09e412992c20adc1f0826b11de027c093802b0be603240948bd31e0a24a41088f51047104f622d8bda813f000c492838704d623bc093893100560adc4b083e1013e19443ba8c0511163a7c1f8806b1b1a24a204fc2b707c20e1c093809f027317cc0648964813f049c4988003124a07ec15b83e10d120e1c13588ef0fbe00ac496812f12520b3c445840917a6097c04f81ac825f17c4389878082570d5c08f40038056000c00c83b70ab1000e1db802b056e000c25984ad1d3e3bf43008c05054e17dc0954003800609ac1c3400380060b944ae4003800624a44778d710ed2327c0158127126225847638d4d03f5000e28b8127126200ac4b0800318b225743b58f8d0bea07ec69785c50a4a187c2f888ee824f00ac2e28127076e00ac097824a826f092c096c5330429049e3ef866d0056092c6028e9f024e00642b38f050255049e23c8449005604b4164842d024e1f7c12582b70d12316c097c60308b504b66aa824a824f19b4015824b180a159c301860902561fac74f40d786a2049c06b85f704e5035e125835101ae180c09540d78c46035a093c351024e04b2045c0150a26022a096c015017e181c0158f4915fe00246b184890086144c096808b003104b676a819e8257116c24d82de824f092c3018127043a13ea094c29b00e604e40ed863102f62842093c29502bd049600289b2814315d46418dec80cf309c22a8c2a8003019c00080a10911019e03383510baa15a4000806706a2123415b81271ac632da033c12500ce0502093c59b056d04960278125024e0cd40948316824f04b4093832e824b0c24191812b065904360a18115009d041609e89dd009d03ee0c5808e81eb09741a1845105e500062328001003101562b9862103060e8c385815b0c8e144c78483eb0db21b6c2fa87630d8e1c44264866f0c8a0e1420b805481bb05642d3408f83220712041c0830031013e02782651a32023a06dc529003102ce2cd8018814f0aa412d40758d3a0052028c03f00ea1aac2d88051047d022e34b8875108a244c4478159082a3a92026c01500861a5c025c875108a015c48940498d2e0052008c6090022022c2a680490096337414d82ea8093022c2a8854f0022182406880490c0234f400c80091ac610b400085d501660a0c1428d630c0a01341a68f2b14e20fe419282c7009e047c1ef80a7073607c46b682be8117004430480d1009234f40048d63085a181438f84f3011616cc06d80b301ea102406e832b1cb103d606d8ce7009200440048a7103e2013c12880a681bb170c00a871f09e6339c06886090c0a1a0c06e816f009a15840e484a501ea0df43ec81bb045d03763418605001229c40f881ed009e037405340db8022002469e8d63085a1c7c279860901a2022c29684ef19ce012400c858d009603ec12a83c5078e26a40a080da81f71814004835106fa12942af856101bb013467e8a71035d034610e821b0095022e30080d08093180400480111a7a358c216804901161c7c279837101a312fc14285cb0baa028a045c5510a9e0124300860906de0d7425f849904aa05940974049802234f430485b30092022c1ae834f04aa0414059832b02820774025408b8aa2153c26086050b1a022c66580d103f21664285864b0caa0b9c19c40d189ee07bc65c408b8aa215340cc404999ce1c7c27984f70092022c70e84a4811716fc2d98009094207ac23a4057896a05d2024c71f0a5a13cc2e18ce7098216fc2d98009002234f46b1842d0c0218242c6816f008610c402b85610392129407a813701160d4416a8c9d00920cac1c881dd0a0203ea045c5b30166012c14d8f3480af26a419d82550281013617f833b06561022025c983052e01ca008c04b00ae013410d82d3129a049400884b9027607442a44057807600242b38125027632e406e84f30a91012e004808b027e159c6b1804b1bb2006402b80d101b70d4430082191ac6013c302800902c2041427d80db00863a6c616835281a31cb40d981d5029218040684057827e159c0048d631bb2012c04586050b1a086c01f81630c12180425f84c100ae14b4795872d0e3e06c40d9810d00b2332c04e81b50192192c32a82e70cba047c00a840904920ba40ca410d8aa2153401f821b117e12942228151004d015e01f8d63009e015c69980c90706043408f82c507be28541cd413f827e00242b4413f8ba21754097408b811617542e88567025f0d441b2837f0b96199443d8014816700242b481628117358c0048a711e9201a430282190ad20e5c00a804300ff1bec34b8875108a060c6b0404d809a04d409d8cb90502339a026cd630012376409286090c0201343968b1701ae0e3c726813f050a052478f83211c5101366b180091bb23d52002c0050aa215742ab8563091e) (ReplayFast.packedGroup 6 0x3dc02740f981f2013a07fc0ff009d03c6078804e819b033402740cf819e013a09dc13b009d01ee03d804e810b021402740f381e6013a053c3c1014d04c60a882f2825304fc12e405185220142023c371008d046e25a8246813b1b040b140978892027204ac449085d006623480188113118400c408181120062032c095003101760408018801f0ab464f81e11986061c479400d803e004408d8065001a003c02e883d040e1afc04b405d801a003c02e8d191235017602e800d110e003c1f88697002a00246e8890b0c6a01ac48a411b801a046c094801111ca20f46538f7d002a0fc4790891a82533d24032411b80ba0034084c011110d0196008804f00ba003416c88870fe6044c0e08065122a046c4728129107a082422781830a2a0424566412980ba003444381c1001e1afc48d8f450d2e1b6400a86cf001201c47a0890a823707047bd83df1a3e138c21e4065809e003416c87d70b1a003c25e857d0a4204a441e818f026223941ef814d123619641fd836b125e399c1ca80650f0e046a0a6c05d001a221c0e08f450db2002436789d5121504c635f8e5101d504a6290857d00ba06740be405d801a003c02e80e30eea269c075c0150d2e246a04bc1651235017600f8011003e0034007805d138e04a448d405d801a239402e883d003e013c1ef88e502ae00244858d63018608a448a405d803e1cec007401d873e01ca006c01f00ba025c00a801d0d2e00347a48d6305962114677816f0e9e006464f8c331b6a223a006c097002a1a5c02e801d08f2125402782a101d600640068d63023e04c449040eb812e005400e805d1f361bec061869702de354c29e8cb11241003602e8097003a14a400a8479092a003c02780c309561a5c0068cfd01cb3e6c447400d8fce003c16c81131cc2385c19783e107f20dd41d682a9001a016422140af911e21141d48cf6812f3c7c007405d80120074489800f1e3e012200ecd19001f0b6400e800f092a161c00f80091e92013c075805d015e3c8469d801512a23cac08980e511e6221448681871186191c0e082450976144c36d807309da025c6fc40e588de030c255896d06823e6c34486851112388428981cf1bd1017600e800f003e3d2402780090af60174479814d02bd017600e801f00ba080c0c5800f1e92013c004816b122619f407281a30f4a01cc3a5849d191200620b5c01f00120074296805d040615ec16c800f092a3d2477d8e170316013c06180a107ea24840b5814d829a1d1a0b5c4ab01d616346f08e87003210dc2d1895b002a142c310861b1581053625580c308de1cfc24240a18cfa057c66880e480bb0b6400e800f092a007c7a4804f0012044c02e82d9003a003c24a801f1e92044c204804f001202841f5814d0f76244a0a6c0eb14e5028600e800f003e3d2402781c101d6002447988fd0af211bc33e81bf1e85017616c840901d62204442814d14e5003e00f805d003200740048011121623d40b58f21033e34ec7a480150406245402788870a263dec31080c30382091408f80a100e6054c007832682d7004447a801d12361eec443820302cb35b4024405d80ba007c0b280111235059600f812f889202ba048c091009d017600f801d00ba042e7a4804e80bb0024008890b0186046400e844905b201741018efb1c2e0fd448a829f1b4d017600888f50cfa0e2c443401d803e017400881650216246c47a83ed02da006400e8d631229007600f867d0b120044004890b00ae0074027888702533e8c024410b82ca007c02e8009021623cc489864907da19f434987a50f4e1d2c36f8db5110a1a5c09480148217059400f805d002200242bc846f02d623f40b780190a52358c490810b111e30cc02782a1018603ac097828d08260ab423084371d0d05be6b18fa5124105ae00f867d02d605b400c81cd1ac623da0b6c01f0d2e2ff400a416b803e19f40b2800905b20c4c07280190f461e9429487110e96358c3c0815f00e62c840274165803e01740088009106e211441d883d0cfa0c4c00c8011107a002441d867d0716039441587a518661d2c027815f895638e202ec01f02ca1ec4057819f02be0174104415f803e0594057819f106e3c8400a82d9040a057c415818100e5059600f8f21002a00440578d3b059633bc3a78759193e1aa40a587cb11ea36d402e888082533e8c0278bfd0251058671f81e882bf025450c8278829b0fb416b414b833a00546bd804282930f8400041418282013a051c3f5003d02366b1801e80cf019c12a80a28047063401182f10119038e008801e80cf119400c800100ce0524071845314560af450840e382da30a2033c46500320004071814d08ae052c033414d829a0002071c45108aa038a0adc2bd169105465a682bd16dd05265e782bd185504fe5a582bd16d904f6004801e8273221c1f7891a825f030c0f18e8a8257148403684ab0cd600ac3a48ccc8253127400c4127849e16a2073c207009d01d62ca801e80571b1c1e78d5f0349007e03a8003803e222c0658002803f00ac00186071e32346415b88f9024e007c4918605122e04a4115401f8056000c68c88f90c0e3c6402788c30db21cfc0738127030e0adc34581df0d02248c0958113122e048400c82bb041e025c00f835503e611bc6608ab708fd04ae3028002825303b4323818707d60f7c1f08337023e))) (q (q (ReplayFast.packedGroup 6 0x12e41d86d1107901064438733110900ee0208095019e013a013c0db1971005e0258027003e04fc1fa8017001a23543ed80fd028a00ec0ab852b0595009e025801f027e009c08c403b827e050c0fb80cd019e0552013c04b00ba005c00f813f001a00ec7068b1b01c203f407f80f701e21f14468803f004e033c02780690e66020201dc6970096007c09f800d007601ec0a2403b8d2e012c00f813f001a00ec0a1807b81fa07d465288da8077197c025801f027e0fd400f804b027e04d40c8801705a6033c066800d0ace00ec01387c50c0e1f9a01dc07b02c1005e00f813f07c2000402e802900fa050c2e6803b011e13dc00b407d803e04fc02e83f51ada00540e183e10002003407e8135031a2354310835a80bb007c09f8dfc805b00b400f404b80960136795801e8097017400a804d0096020c03e86070a7901f6025807d0c0e1a5c47e407d803e002400886970c0e246c03e89128107007c0048011001a20c446888cb007e01f6255851f003e15f40598dc700da10e4364873902561172026c01500960034165804d106232d4465404d8596005400f80090c4201341f080c102ee01de0e18346809b007c1fe84dd0ace02cc00f800900420b8400f800900990086010801312d60862033c01f01a2008a02ec01f0a563b847d4864b02660fcc142404b8eea012a02bc3e10b2d012e02e8403003e05ac00a8057032e181c00880090af61a5c3f388451236244c28f80c300ce02cc025806d05961c5c209898904b208b431b828480cf153c06c405d801a032c49a4057803e0034101879d037a059446d405381220262028c07d004d00f601e8051049500f601e801f0a66039c65c405180a200fc3eb883d00a614ac004890b0046358c2e18cb9122a04fc443806b03fa0fa41f084dc80a701d448b4051803e00f441e803f0fae0024485802300ae355448a4043807a20f401f87d703be051c1fa80090046245402b890a807b092c00f803d110e00fc3eb8f21092e246c09e89151216030c0118067096a105402187411e3e1c540b488350d121df201ec03f0fae0aac101805300a2106c01e80fb00ba019e0b8891502a6046c09e890a808700fc790841b00ce010c038c0091215019e034806f029201cc1cf825300ed010e021807111e901462958203020e040c029841b00fa095a021c8870272079c6508e1e8047092c295860308b619c443d8023093500fe00688d28063016c01840398202050a018c005002a007c00480111972036c34b8031001a00e430388d1094e234a01cc913094e246a018cf2510d5008e2e98088800b00145a58023171600c40e5800704261b943818351017e30145b685cf0072007c18583f50e5a35b465c80df0086003406d829910d5008e018800506a2028c244400596da001401f82d3004500fe01f8b6d000a026411780c9000e086c0188b6304ba0a445ab8b8d16f60b6c2ef88c906960d241998b8f15f22dd40a78c5f06f20a7405280ab004e0164566403f96da0014003803116c60b641698a6b021a02a417e82fb170e2d5c5c68b7b07023ec2018c03f00620bd40864031807e04345b680b7007e008c02c8051007e008c002809904ba021c01880c904622dec08f834b06660d245c78b7515f2029c62f4031800e00145358b4b0062382c5c6405181c60442022c8d1001a21aa01fcb6d000a0b32011c367009d00160288005004603ba002c051008a0264002824100471244673801e800b001404d8083007e0b0c0328067021a0494011406781620352028c099008a019c04e824102ee0194028809b015a08ea033c2ef01de02c42b485d300ce00ec0a68064808b04f404f8045012e15a2022c13d013e02742ea8241008a0bb405c82b301e902e65b0845116c9027e12e8129056602745b14099800e01ca04bc5d3026203d4228815a80fb059c0c481b880b735b400f405184d20512017cdfd003d001e1338dad012e02645b78b69051e27dc01f805100b625342ea8e5514c617f4198816304c62d6c054803f063a0de403e836306da2d9c57880070d5e00ba03ecb6908c601f400a4099812e099c04c828b051227fc02d82eb04ce36b404c828b051227fc01f8e55066205b44a68a6d0582058c5b28097013e2bec1b080b8813f0b7417c8b888133099c6d6894d02da025c5be8a65073a0b04028816316ba2d3c1878b5d04ce2d3c3808cb3042d025e04b815d16fa09d45a9409796de090c5b440519b5a099c02d803f0132025c04f80bd020a047418282d3047a0454091805110ba23440618946824700fc05e809f02460bdc16a836316fd048e091836301730b5417b80b8823b36b401f826700b6026404b809f020a2da408e82d506c6118c091c5d50246005208ec267007e016c04c8097013e260417c8050820b099c6d68163017b17542fe40518b5e063c02840b9843a0b4c082805b007e047405c846b0abe02f40138aa30132050a0b6c31905160bca020c041012905ae09f80fd1529057e31e833e82af01ec042818b01fa023a0a8c5eb023335b400a40978232025a06ac11901a9026608c8098829b046472e41118232044201ac1190069051e08c820882270464089404f828e013a0a1c143009d05160a2804e81030204027406580ca013a049c093009d021e043804e8203040402740fd81fa013a09fc205009d04d609a804e81ef) (ReplayFast.packedGroup 6 0x358c07683eb001e018c02a4021805e007c09e80111e42004c00380210012006c33e846f01da3b2c36e86e10e961ea4775849e805f04f400f80111ac6004c1f9801b001e0d64011402d802a1a5c0044029816e01640884027802612ac00d400180020982012c0011c89008600083c8803b00043b2401b800221b200bc00110c9004e000886a801f0004437400d8002209a004c00110e9001e000885c800b212c000c01f0012007c6b18001023e0f7c0028001001a18f2002c00f000a000408f801f0026005c1a380c30216001a00bc001049634aa009c0011226092c024400f800a000408f801f1e420054695863d068e003c08580c3008a243458585131ef62212007c001003e3c8431e811f000f05e41bd8006800b000408f800502f2089c003800d002a18940af400d8002092a003c00104960b2a002c0bf003e042c0088001023e3cac0028e8d04960052002c889071a2452000c01f00120014000817701820f841978007000212d4257801a800f00140a4800101820f8400b802d02ee0c5c18380730652017c0a34005803e0024002801f0002008400880070046005400f8011000e1a5c303800e800f000400b800d000e21f2007c001002e246c0728912800f23447cd803e800b007c002857d0a42000400b800f000a007c352862f09fe14842be8315000e0324000800905da008464d827f097d001e000801f000a15f429084bd002e16340068073000e051c24b81ff02e2005418a813d05da008401b8e1b06a2004434b82a50176130c46d400f82e2051c2ce40058002005c00f8005111214440088009110e221425780c3082a36a4171811b0c3e01bc0a9801c800b001400a800f00e617ac000806f003e003400480130c42117c00d88d10242165c4794013803e0024008890d10b62452007c005002a000400f80110012004c0a9800f121a364c48a400f803e0024008851b0002070400b800d0f1a1884678801b01d22344383874f00ae003a009c0c9046900160028025004e004c0148127025a20da014c01f001a00a2009c005004a009c00940299e3e232a013cef30f61004e0398013027a009a009c00100de007c42d8012804f001409b883a804b007c7908001004a070400f8009003624347ce8912804b061c00f80011d5a004e0088042800b00040098017033a051c00f8011004a00f42558004804b004c00f8001002e06740a380110186001401284ab0382221a012c015033a007c1fa85850595004e0008017033a051c00f8027002600540008017003e002400d89671109006e00f801100e1004e00f80090026147400f8001002e3c8444280451226070400d88f31e5e004401e401b800201b400b819d028e049c02b80350635004e0008017033a051c00f8025008a005c00f8001033a051c01287d30045000600f8d630066007c00080e700260b2c00a813d002e188400d8885107612044e8805711e5006e01c8033003e000407380130596005409e8951003600bc00b803b19de1d64354814b0b2e23f444081c1005100ee01c8013002a007c00080e70a7900e63038033803e000407380130596005400b800d10fa20c40198621090234644654033803e0004073801305960034418801710fa070409e88d1002a254401788db005312ec677867d0d59004e09e89510036007c01785870002039c00b800d1e42004c43e883111a2235446d81c108de01ac25d85150cfa24ac2a383e9063e1c5402380370601004e009806700d204f4017801f0002039c00b802900660b2c00a8069003e000407380170c0e01fa019c0170002007c073802f027a01a4014813b0432004c0114029801a21f441888d111aa07040c180b50d8a179a00dc01f0026036c09e802f092a00040738017029204ec014801b00823c84011860e803715f43204013827a00bc00f800101ce005c00983e1029215ec034813b0036221441d803b0382060c28e85210afa326c0bf815309fe0c54176401b87c2031c253832e802704f4017801f001a004c4688d6306b22352009c5670072007c00080e704ce004c00b8d630c0e180c119804b08b6192c7da40138036004c01980d08097005416586970c4202ba01cc0730192012c000804f017e04f400f80e7002e0b3406b801f1ac600e4165404b803e358c039800d00962352027c073003e0034027804b1ac62352027c5f900e5012e017813d001a2344253801f0002039c41880170872056420a804b00d2034a025c00d10fa20c40c1851d0d96069a017c01f0002039c0178011107900be01780e3007a03aa017c01f0002039c7908015005e07040c1808d059633bc2c28d610e9e02fc0348c9f03c203840a0402f803e005c0844001802e007c00683f5005e2544000887d11a223540258069003e00340088d6d007e005431080dd10620244049807302a201e2025c00d002e000401788d1003e0fd446a805b002a013c05f8149019a004401f81451aa6045c06d806100310006000802f017e007c1fa801700b61cb465c82cb01b600e6303808a800300bc00f83f5002e00e41f080011ada00a40a180f901e60104296808500a1010600a83e1000201a401d82cb018e188403b4039809e00e403280988077221441d8535121900e602780690286038401c802f003e0fd400b803b00a6007c1fa8041121a2454253800480830104025826d089d)) (q (ReplayFast.packedGroup 3 0x1c016824b000a0d6400740078006007c008800700020fcc011802c800f04f400483f30026007c008801b0006002c0068015005a008c6a680070142005a00ac13d0016003400f80110036004c2378003004e330c010800f005a125c125400b827a00241f98013003e004400d8003001600b4011800701423c7c00b400b827a007c008801b002611bc1f98003004e330c036851d0e921d3401087270d76003c69385210afa3da401580c50cd6002c00a4021855a10540874005803e18d47d3898902e604f46dd4003806201d4002813f000500160028021003e0054016813d01ce003400980110036181c68c8007002e) (ReplayFast.packedGroup 2 0x50c0e007c00380db1972001400880030002051c5cd83771a3600a42828018800304f4001801f002200040038d6301b632e40028f21004a02cc2a7801b002611bc1f98027009a00740898aed05a2070c25f86151a3233040c38016800f007c0978005827a004c00f80110036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26329 : (runProg 6 (evenMask 217) (s26329,get4 s26329 0) p26329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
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
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h32 h62 h64 h78 h88 h92 h93 h96 h104 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u119 := (R (R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120) u128 128)
  have u118 := (R (R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120) u128 128)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s26329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4792,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,(R Z6777 u16 16),Z808,Z808⟩,⟨(R u93 Z1614 93),(R Z7599 u104 104),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u120 (R u119 Z2819 119) 120)⟩,⟨⟨Z176,(R (R Z5248 u32 32) u96 96),Z176,Z176⟩,⟨Z1002,Z6950,Z1002,Z1002⟩,Z1965,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z336,(R (R Z5754 u32 32) u96 96),Z336,Z336⟩,⟨Z1202,Z7191,Z1202,Z1202⟩,(R u107 Z2236 107),Z3545⟩,⟨⟨Z512,(R (R Z6246 u16 16) u88 88),Z512,Z512⟩,⟨Z1365,(R Z7363 u16 16),Z1365,Z1365⟩,(R u109 Z2360 109),Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4871,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z6812 u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1769,(R (R Z7654 u88 88) u104 104),Z1769,Z1769⟩,(R u62 Z2958 62)⟩,⟨⟨Z192,(R (R Z5373 u32 32) u96 96),Z192,Z192⟩,⟨Z1065,(R (R Z6977 u88 88) u116 116),Z1065,Z1065⟩,(R u119 Z2038 119),Z3320⟩,⟨⟨Z359,(R (R Z5778 u32 32) u96 96),Z359,Z359⟩,⟨Z1284,(R Z7242 u104 104),Z1284,Z1284⟩,(R u107 Z2269 107),Z3606⟩,⟨⟨Z573,(R Z6328 u104 104),Z573,Z573⟩,⟨Z1422,Z7414,Z1422,Z1422⟩,(R (R Z2485 u104 104) u128 128),Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5016 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R Z6872 u104 104),Z934,Z934⟩,⟨(R u107 Z1818 107),(R Z7739 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2997 u126 126)⟩,⟨⟨Z261,(R (R Z5467 u32 32) u96 96),Z261,Z261⟩,⟨Z1109,(R Z7025 u104 104),Z1109,Z1109⟩,(R u109 (R u107 Z2140 107) 109),Z3417⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z6012 u116 116),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1315,(R (R Z7295 u16 16) u88 88),Z1315,Z1315⟩,(R u45 Z2308 45),Z3674⟩,⟨⟨(R u45 Z622 45),(R (R Z6456 u88 88) u92 92),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1503 93),(R Z7451 u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R (R u113 Z2521 113) u117 117),(R (R Z4330 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,(R Z6919 u16 16),Z985,Z985⟩,(R (R Z1884 u104 104) u116 116),(R u64 Z3059 64)⟩,⟨⟨Z300,(R (R Z5608 u32 32) u96 96),Z300,Z300⟩,⟨Z1153,(R Z7116 u88 88),Z1153,Z1153⟩,(R u43 Z2213 43),Z3467⟩,⟨⟨Z480,Z6096,Z480,Z480⟩,⟨Z1341,(R Z7325 u16 16),Z1341,Z1341⟩,(R u109 Z2326 109),Z3733⟩,⟨⟨(R Z746 u16 16),(R Z6719 u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 Z1539 62),(R (R Z7526 u92 92) u116 116),(R u62 Z1539 62),(R u62 Z1539 62)⟩,(R u119 (R u113 Z2612 113) 119),(R (R Z4572 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4816 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z6783 u92 92),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1623 u96 96),(R Z7613 u116 116),(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R u120 (R u119 Z2823 119) 120)⟩,⟨⟨Z180,(R (R Z5271 u32 32) u96 96),Z180,Z180⟩,⟨Z1006,Z6960,Z1006,Z1006⟩,(R u118 Z1975 118),(R u64 (R u62 Z3171 62) 64)⟩,⟨⟨Z344,(R (R Z5760 u32 32) u96 96),Z344,Z344⟩,⟨(R Z1222 u32 32),(R Z7196 u104 104),(R Z1222 u32 32),(R Z1222 u32 32)⟩,(R u107 Z2240 107),Z3555⟩,⟨⟨(R u107 Z542 107),(R Z6260 u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1403,(R (R Z7372 u16 16) u116 116),Z1403,Z1403⟩,(R u45 (R u43 Z2394 43) 45),Z3854⟩⟩,⟨⟨⟨Z35,(R Z4918 u78 78),Z35,Z35⟩,⟨Z906,(R (R Z6823 u88 88) u104 104),Z906,Z906⟩,⟨Z1774,(R (R Z7668 u88 88) u116 116),Z1774,Z1774⟩,Z2970⟩,⟨⟨(R u1 Z200 1),(R (R Z5377 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),Z6990,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2051,Z3339⟩,⟨⟨Z366,Z5867,Z366,Z366⟩,⟨(R u93 Z1292 93),(R Z7250 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u107 Z2273 107),Z3632⟩,⟨⟨(R Z588 u16 16),(R Z6356 u88 88),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1433,(R (R Z7424 u88 88) u92 92),Z1433,Z1433⟩,(R u49 Z2495 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5061 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z6889 u88 88),Z958,Z958⟩,⟨Z1837,(R (R Z7761 u92 92) u116 116),Z1837,Z1837⟩,(R u43 Z3018 43)⟩,⟨⟨Z268,(R (R Z5511 u32 32) u96 96),Z268,Z268⟩,⟨(R u118 Z1128 118),(R (R Z7058 u16 16) u92 92),(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z2176,Z3436⟩,⟨⟨(R u1 Z414 1),(R Z6040 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1319,(R Z7300 u16 16),Z1319,Z1319⟩,(R u109 Z2313 109),Z3683⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6464 u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1509 93),Z7459,(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u49 Z2526 49),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5148 u32 32) u78 78) u96 96),Z141,Z141⟩,⟨Z990,(R Z6925 u16 16),Z990,Z990⟩,(R (R Z1888 u104 104) u116 116),Z3067⟩,⟨⟨Z309,(R (R Z5612 u32 32) u96 96),Z309,Z309⟩,⟨(R Z1173 u55 55),(R Z7140 u116 116),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u43 Z2223 43),Z3493⟩,⟨⟨Z489,Z6120,Z489,Z489⟩,⟨Z1351,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1351,Z1351⟩,(R u45 Z2330 45),Z3758⟩,⟨⟨Z750,(R Z6725 u104 104),Z750,Z750⟩,⟨Z1572,Z7544,Z1572,Z1572⟩,(R u113 Z2617 113),(R (R Z4588 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4846,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z6788 u116 116),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7637 u88 88) u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2893⟩,⟨⟨Z184,(R (R Z5317 u32 32) u96 96),Z184,Z184⟩,⟨Z1018,(R Z6966 u116 116),Z1018,Z1018⟩,(R u118 Z1989 118),(R u64 Z3218 64)⟩,⟨⟨Z349,(R (R Z5765 u32 32) u96 96),Z349,Z349⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z7215 u88 88),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,(R u43 Z2244 43),Z3575⟩,⟨⟨(R u107 Z551 107),(R (R Z6276 u16 16) u116 116),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1409 u92 92),(R (R Z7390 u16 16) u116 116),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 (R u107 Z2420 107) 109),Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4969 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R (R Z6842 u92 92) u104 104),Z922,Z922⟩,⟨Z1780,(R (R Z7692 u92 92) u116 116),Z1780,Z1780⟩,Z2986⟩,⟨⟨(R u65 Z226 65),Z5418,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,(R Z6999 u92 92),Z1096,Z1096⟩,Z2058,Z3378⟩,⟨⟨(R Z375 u16 16),Z5976,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,(R Z7259 u104 104),Z1307,Z1307⟩,(R u107 Z2277 107),Z3641⟩,⟨⟨Z596,(R Z6410 u92 92),Z596,Z596⟩,⟨(R u93 Z1493 93),(R Z7432 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2506 113),(R (R Z4082 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5067 u78 78),Z88,Z88⟩,⟨Z968,(R Z6895 u104 104),Z968,Z968⟩,⟨Z1849,(R (R Z7782 u104 104) u116 116),Z1849,Z1849⟩,(R u107 Z3035 107)⟩,⟨⟨Z286,(R (R Z5543 u32 32) u96 96),Z286,Z286⟩,⟨(R u118 Z1139 118),Z7073,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2200,Z3454⟩,⟨⟨Z455,Z6050,Z455,Z455⟩,⟨Z1323,(R (R Z7308 u16 16) u88 88),Z1323,Z1323⟩,(R u109 Z2317 109),Z3708⟩,⟨⟨Z688,(R (R Z6472 u88 88) u104 104),Z688,Z688⟩,⟨(R u93 Z1515 93),Z7492,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u118 (R u113 Z2553 113) 118),(R (R Z4556 u32 32) u96 96)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5152 u32 32) u78 78) u96 96),Z161,Z161⟩,⟨Z994,(R Z6934 u88 88),Z994,Z994⟩,(R u109 Z1918 109),(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z328,(R (R Z5663 u32 32) u96 96),Z328,Z328⟩,⟨Z1188,(R (R Z7176 u16 16) u88 88),Z1188,Z1188⟩,(R u107 Z2227 107),Z3500⟩,⟨⟨Z501,(R Z6172 u16 16),Z501,Z501⟩,⟨(R Z1355 u92 92),(R (R Z7341 u16 16) u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u45 Z2334 45),Z3763⟩,⟨⟨Z758,Z6739,Z758,Z758⟩,⟨Z1592,(R Z7569 u88 88),Z1592,Z1592⟩,Z2652,(R (R (R Z4758 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4862 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z6800 u104 104),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R (R (R Z7646 u88 88) u92 92) u104 104),Z1754,Z1754⟩,(R u113 Z2928 113)⟩,⟨⟨Z188,Z5333,Z188,Z188⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R Z6973 u88 88),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,Z2018,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z353,(R (R Z5771 u32 32) u96 96),Z353,Z353⟩,⟨(R Z1276 u29 29),(R Z7229 u88 88),(R Z1276 u29 29),(R Z1276 u29 29)⟩,(R u43 Z2249 43),Z3585⟩,⟨⟨(R u107 Z558 107),(R Z6304 u88 88),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1415,(R Z7406 u116 116),Z1415,Z1415⟩,Z2474,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5012 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,(R Z6851 u116 116),Z927,Z927⟩,⟨(R u43 Z1789 43),(R (R Z7718 u104 104) u116 116),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z5444 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,Z7007,Z1101,Z1101⟩,Z2067,Z3395⟩,⟨⟨Z384,(R Z5992 u92 92),Z384,Z384⟩,⟨Z1311,(R Z7272 u104 104),Z1311,Z1311⟩,(R u45 Z2300 45),Z3656⟩,⟨⟨(R Z614 u92 92),(R Z6426 u104 104),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u93 Z1498 93),Z7442,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2512 113),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5087 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R Z6905 u88 88),Z980,Z980⟩,⟨Z1858,(R (R Z7818 u104 104) u116 116),Z1858,Z1858⟩,(R u107 Z3044 107)⟩,⟨⟨Z296,(R (R Z5548 u32 32) u96 96),Z296,Z296⟩,⟨Z1148,(R Z7101 u104 104),Z1148,Z1148⟩,Z2204,Z3462⟩,⟨⟨Z472,Z6068,Z472,Z472⟩,⟨Z1327,(R (R Z7315 u16 16) u116 116),Z1327,Z1327⟩,(R u109 Z2322 109),Z3715⟩,⟨⟨(R Z695 u16 16),(R Z6580 u104 104),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1519,(R (R Z7507 u88 88) u116 116),Z1519,Z1519⟩,(R u113 Z2557 113),(R (R Z4564 u32 32) u96 96)⟩⟩,⟨⟨⟨Z167,(R (R Z5198 u32 32) u96 96),Z167,Z167⟩,⟨Z998,(R Z6940 u104 104),Z998,Z998⟩,Z1943,(R (R (R Z3103 u92 92) u116 116) u128 128)⟩,⟨⟨Z332,(R (R Z5667 u32 32) u96 96),Z332,Z332⟩,⟨(R u119 Z1192 119),(R (R Z7182 u16 16) u104 104),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u107 Z2232 107),Z3517⟩,⟨⟨(R Z508 u78 78),(R Z6236 u16 16),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1360,(R (R Z7353 u16 16) u92 92),Z1360,Z1360⟩,(R u45 Z2338 45),Z3794⟩,⟨⟨Z773,(R (R Z6769 u16 16) u92 92),Z773,Z773⟩,⟨(R u93 Z1610 93),(R Z7576 u88 88),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u120 (R u118 Z2773 118) 120),Z4785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z810,Z6779,Z810,Z810⟩,⟨Z1615,(R Z7600 u116 116),Z1615,Z1615⟩,(R u120 (R u119 Z2820 119) 120)⟩,⟨⟨Z177,(R (R Z5268 u32 32) u96 96),Z177,Z177⟩,⟨Z1003,Z6952,Z1003,Z1003⟩,(R Z1966 u54 54),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z340,(R (R Z5755 u32 32) u96 96),Z340,Z340⟩,⟨Z1204,(R Z7192 u92 92),Z1204,Z1204⟩,(R u107 Z2237 107),Z3546⟩,⟨⟨(R u43 Z519 43),(R (R Z6248 u16 16) u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1367,(R (R Z7364 u16 16) u104 104),Z1367,Z1367⟩,(R (R Z2381 u78 78) u126 126),Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4891,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,(R (R Z6819 u88 88) u92 92),Z883,Z883⟩,⟨Z1771,(R (R Z7655 u88 88) u116 116),Z1771,Z1771⟩,(R u62 Z2959 62)⟩,⟨⟨Z193,(R (R Z5374 u32 32) u96 96),Z193,Z193⟩,⟨(R Z1067 u29 29),(R Z6980 u88 88),(R Z1067 u29 29),(R Z1067 u29 29)⟩,(R u119 Z2041 119),Z3322⟩,⟨⟨Z360,(R (R Z5780 u32 32) u96 96),Z360,Z360⟩,⟨(R u93 Z1286 93),Z7246,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u107 Z2270 107),Z3608⟩,⟨⟨Z579,(R Z6332 u116 116),Z579,Z579⟩,⟨Z1423,(R Z7417 u104 104),Z1423,Z1423⟩,(R (R Z2486 u104 104) u128 128),Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5018 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R Z6885 u16 16),Z936,Z936⟩,⟨(R u107 Z1819 107),(R Z7746 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2998 u126 126)⟩,⟨⟨Z262,(R (R Z5468 u32 32) u96 96),Z262,Z262⟩,⟨Z1112,Z7044,Z1112,Z1112⟩,(R u109 (R u107 Z2141 107) 109),Z3432⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z6029,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1316,(R Z7296 u16 16),Z1316,Z1316⟩,(R u45 Z2310 45),Z3675⟩,⟨⟨(R u109 Z657 109),(R Z6457 u88 88),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1504 93),Z7454,(R u93 Z1504 93),(R u93 Z1504 93)⟩,Z2522,(R (R Z4332 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5124 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,(R (R Z6920 u16 16) u88 88),Z986,Z986⟩,(R Z1885 u104 104),Z3061⟩,⟨⟨Z302,(R (R Z5609 u32 32) u96 96),Z302,Z302⟩,⟨Z1154,(R (R Z7131 u92 92) u104 104),Z1154,Z1154⟩,(R u43 Z2214 43),Z3488⟩,⟨⟨Z483,(R Z6108 u16 16),Z483,Z483⟩,⟨Z1342,(R (R Z7326 u16 16) u104 104),Z1342,Z1342⟩,(R u109 Z2327 109),Z3735⟩,⟨⟨(R Z747 u16 16),(R Z6721 u92 92),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1540 u29 29) u32 32),Z7532,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,(R u119 (R u113 Z2613 113) 119),(R (R Z4578 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4828 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z6784,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7618 u104 104) u116 116),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u119 Z2831 119)⟩,⟨⟨Z181,(R (R Z5272 u32 32) u96 96),Z181,Z181⟩,⟨Z1007,(R Z6961 u92 92),Z1007,Z1007⟩,(R u118 Z1979 118),(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨Z346,(R (R Z5761 u32 32) u96 96),Z346,Z346⟩,⟨(R (R Z1223 u32 32) u56 56),Z7200,(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,(R u107 Z2241 107),Z3557⟩,⟨⟨(R u107 Z545 107),(R Z6264 u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1404,(R (R Z7377 u16 16) u104 104),Z1404,Z1404⟩,(R u45 (R u43 Z2395 43) 45),Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4927 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R (R Z6824 u88 88) u116 116),Z907,Z907⟩,⟨Z1777,(R (R (R Z7673 u88 88) u104 104) u116 116),Z1777,Z1777⟩,Z2975⟩,⟨⟨(R u1 Z206 1),(R (R Z5379 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1082 93),(R Z6992 u92 92),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2053,Z3357⟩,⟨⟨Z369,Z5956,Z369,Z369⟩,⟨(R u93 Z1293 93),(R (R Z7251 u92 92) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u107 Z2274 107),Z3633⟩,⟨⟨Z589,(R Z6402 u88 88),Z589,Z589⟩,⟨(R Z1434 u32 32),(R Z7425 u88 88),(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R u49 Z2496 49),Z3986⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z959,Z6890,Z959,Z959⟩,⟨Z1841,Z7774,Z1841,Z1841⟩,(R u107 Z3028 107)⟩,⟨⟨Z270,(R (R Z5522 u32 32) u96 96),Z270,Z270⟩,⟨(R u118 Z1130 118),(R Z7059 u16 16),(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z2177,Z3439⟩,⟨⟨(R u65 Z434 65),Z6042,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1320,(R (R Z7301 u16 16) u104 104),Z1320,Z1320⟩,(R u109 Z2314 109),Z3684⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6466 u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1510 93),(R Z7468 u104 104),(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u49 Z2530 49),(R (R Z4474 u32 32) u96 96)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5149 u32 32) u78 78) u96 96),Z158,Z158⟩,⟨Z991,(R (R Z6926 u16 16) u104 104),Z991,Z991⟩,(R (R Z1889 u104 104) u116 116),(R u64 Z3070 64)⟩,⟨⟨Z310,(R (R Z5614 u32 32) u96 96),Z310,Z310⟩,⟨Z1185,(R Z7146 u104 104),Z1185,Z1185⟩,(R u43 Z2224 43),Z3495⟩,⟨⟨Z495,(R Z6124 u88 88),Z495,Z495⟩,⟨Z1352,(R (R Z7334 u16 16) u88 88),Z1352,Z1352⟩,(R u45 Z2331 45),Z3759⟩,⟨⟨Z752,(R Z6732 u16 16),Z752,Z752⟩,⟨Z1589,(R (R Z7552 u104 104) u116 116),Z1589,Z1589⟩,Z2648,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4859 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z6794 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R (R Z7638 u88 88) u116 116),Z1731,Z1731⟩,(R u49 Z2902 49)⟩,⟨⟨Z185,Z5321,Z185,Z185⟩,⟨(R (R Z1036 u88 88) u92 92),Z6969,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R Z1991 u104 104),(R Z3237 u55 55)⟩,⟨⟨Z350,(R (R Z5767 u32 32) u96 96),Z350,Z350⟩,⟨(R (R Z1227 u32 32) u56 56),Z7218,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,(R u43 Z2245 43),Z3579⟩,⟨⟨(R u107 Z554 107),(R Z6288 u16 16),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1410 u92 92),(R Z7399 u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 (R u107 Z2421 107) 109),Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4981 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z923,(R (R Z6843 u92 92) u116 116),Z923,Z923⟩,⟨Z1781,(R Z7695 u92 92),Z1781,Z1781⟩,Z2987⟩,⟨⟨(R u65 Z227 65),(R (R Z5421 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1097,Z7002,Z1097,Z1097⟩,Z2060,Z3388⟩,⟨⟨(R Z377 u16 16),Z5978,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1308,Z7263,Z1308,Z1308⟩,(R u107 Z2278 107),Z3652⟩,⟨⟨Z602,Z6414,Z602,Z602⟩,⟨(R u93 Z1494 93),(R Z7434 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2508 113),(R (R Z4084 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5070 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z969,(R Z6896 u116 116),Z969,Z969⟩,⟨Z1850,(R Z7785 u104 104),Z1850,Z1850⟩,(R u107 Z3037 107)⟩,⟨⟨Z289,(R (R Z5544 u32 32) u96 96),Z289,Z289⟩,⟨(R u118 Z1140 118),Z7086,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2201,Z3455⟩,⟨⟨Z459,(R Z6054 u88 88),Z459,Z459⟩,⟨Z1324,(R (R Z7310 u16 16) u92 92),Z1324,Z1324⟩,(R u109 Z2319 109),Z3710⟩,⟨⟨(R Z692 u16 16),(R (R Z6476 u88 88) u116 116),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1516 93),(R (R Z7502 u88 88) u92 92),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u118 (R u113 Z2554 113) 118),(R (R Z4558 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5154 u32 32) u78 78) u96 96),Z162,Z162⟩,⟨Z995,Z6935,Z995,Z995⟩,(R u109 Z1925 109),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩,⟨⟨Z329,(R (R Z5664 u32 32) u96 96),Z329,Z329⟩,⟨(R u119 Z1189 119),(R Z7177 u16 16),(R u119 Z1189 119),(R u119 Z1189 119)⟩,(R u107 Z2228 107),Z3501⟩,⟨⟨Z505,Z6182,Z505,Z505⟩,⟨(R Z1356 u92 92),(R (R Z7343 u16 16) u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u62 (R u45 Z2335 45) 62),Z3764⟩,⟨⟨Z764,(R Z6742 u104 104),Z764,Z764⟩,⟨(R (R Z1593 u29 29) u32 32),(R Z7571 u88 88),(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,(R Z2653 u56 56),(R Z4761 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4863 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z6801 u116 116),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R (R (R Z7647 u88 88) u92 92) u116 116),Z1755,Z1755⟩,(R u113 Z2934 113)⟩,⟨⟨Z189,Z5335,Z189,Z189⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R Z6974 u88 88),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,(R Z2020 u55 55),(R u64 Z3270 64)⟩,⟨⟨Z354,(R (R Z5773 u32 32) u96 96),Z354,Z354⟩,⟨Z1278,(R Z7238 u92 92),Z1278,Z1278⟩,(R u43 Z2250 43),Z3598⟩,⟨⟨Z559,(R Z6312 u92 92),Z559,Z559⟩,⟨Z1416,(R Z7411 u88 88),Z1416,Z1416⟩,(R (R Z2482 u104 104) u128 128),Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5013 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,(R Z6857 u104 104),Z931,Z931⟩,⟨(R u43 Z1792 43),(R Z7725 u116 116),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R Z2994 u126 126)⟩,⟨⟨(R u65 Z239 65),(R (R Z5464 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1103,(R Z7010 u104 104),Z1103,Z1103⟩,(R u45 (R u43 Z2103 43) 45),Z3399⟩,⟨⟨Z390,(R Z6006 u104 104),Z390,Z390⟩,⟨Z1312,(R Z7281 u104 104),Z1312,Z1312⟩,(R u45 Z2301 45),Z3660⟩,⟨⟨(R Z615 u92 92),(R Z6430 u116 116),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1499 93),(R Z7444 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2513 113),(R (R Z4214 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z982,Z6908,Z982,Z982⟩,⟨Z1859,(R Z7821 u104 104),Z1859,Z1859⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z297 u78 78),(R (R Z5550 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1149,(R (R Z7108 u88 88) u92 92),Z1149,Z1149⟩,Z2205,Z3463⟩,⟨⟨Z474,(R Z6078 u104 104),Z474,Z474⟩,⟨Z1338,(R (R Z7320 u16 16) u88 88),Z1338,Z1338⟩,(R u109 Z2323 109),Z3716⟩,⟨⟨Z696,Z6713,Z696,Z696⟩,⟨Z1536,(R Z7510 u88 88),Z1536,Z1536⟩,(R u113 Z2558 113),(R (R Z4566 u32 32) u96 96)⟩⟩,⟨⟨⟨Z172,(R (R Z5212 u32 32) u96 96),Z172,Z172⟩,⟨Z999,(R Z6941 u116 116),Z999,Z999⟩,Z1950,(R (R (R Z3104 u92 92) u116 116) u128 128)⟩,⟨⟨Z333,(R (R Z5669 u32 32) u96 96),Z333,Z333⟩,⟨(R u119 Z1193 119),(R (R Z7183 u16 16) u116 116),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u107 Z2233 107),Z3519⟩,⟨⟨Z509,(R Z6240 u16 16),Z509,Z509⟩,⟨Z1361,(R (R (R Z7356 u16 16) u92 92) u104 104),Z1361,Z1361⟩,(R u62 (R u45 Z2339 45) 62),Z3795⟩,⟨⟨Z774,(R Z6770 u16 16),Z774,Z774⟩,⟨(R u93 Z1611 93),(R Z7583 u116 116),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u120 (R u118 Z2776 118) 120),(R (R Z4789 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z812,Z6780,Z812,Z812⟩,⟨Z1617,Z7603,Z1617,Z1617⟩,(R u120 (R u119 Z2821 119) 120)⟩,⟨⟨Z178,(R (R Z5269 u32 32) u96 96),Z178,Z178⟩,⟨Z1004,(R Z6953 u104 104),Z1004,Z1004⟩,(R Z1967 u54 54),(R u64 (R u62 Z3162 62) 64)⟩,⟨⟨Z341,(R (R Z5756 u32 32) u96 96),Z341,Z341⟩,⟨Z1207,Z7193,Z1207,Z1207⟩,(R u107 Z2238 107),Z3547⟩,⟨⟨(R u43 Z522 43),(R (R Z6256 u16 16) u92 92),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,(R (R Z7365 u16 16) u116 116),Z1385,Z1385⟩,(R u45 (R u43 Z2383 43) 45),Z3842⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4904 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z904,(R Z6820 u88 88),Z904,Z904⟩,⟨Z1772,(R Z7658 u88 88),Z1772,Z1772⟩,Z2962⟩,⟨⟨Z194,(R (R Z5375 u32 32) u96 96),Z194,Z194⟩,⟨(R u93 Z1070 93),(R Z6982 u92 92),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2044 u104 104),Z3323⟩,⟨⟨Z363,(R (R Z5782 u32 32) u96 96),Z363,Z363⟩,⟨(R u93 Z1287 93),(R Z7248 u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u107 Z2271 107),Z3613⟩,⟨⟨(R Z586 u16 16),Z6350,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1427,(R Z7418 u116 116),Z1427,Z1427⟩,(R u49 Z2490 49),Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5020 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,Z6886,Z941,Z941⟩,⟨(R u107 Z1828 107),(R (R Z7749 u92 92) u116 116),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2999⟩,⟨⟨Z263,(R (R Z5470 u32 32) u96 96),Z263,Z263⟩,⟨Z1126,(R Z7047 u104 104),Z1126,Z1126⟩,Z2155,Z3433⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z6032,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1317,(R (R Z7297 u16 16) u92 92),Z1317,Z1317⟩,(R u45 Z2311 45),Z3680⟩,⟨⟨(R u109 Z659 109),(R Z6458 u88 88),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1506 93),(R Z7455 u104 104),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u49 Z2524 49),(R (R Z4382 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z988,(R (R Z6922 u16 16) u92 92),Z988,Z988⟩,(R (R Z1886 u104 104) u116 116),(R u64 Z3063 64)⟩,⟨⟨Z305,(R (R Z5610 u32 32) u96 96),Z305,Z305⟩,⟨Z1156,Z7138,Z1156,Z1156⟩,(R u43 Z2216 43),Z3489⟩,⟨⟨Z484,Z6116,Z484,Z484⟩,⟨Z1343,(R (R Z7327 u16 16) u116 116),Z1343,Z1343⟩,(R u109 Z2328 109),Z3737⟩,⟨⟨(R Z748 u16 16),Z6722,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1550 93),(R Z7533 u104 104),(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u119 (R u113 Z2614 113) 119),(R (R Z4580 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4835,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z6786,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7625 u116 116),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u119 Z2833 119)⟩,⟨⟨Z182,(R (R Z5274 u32 32) u96 96),Z182,Z182⟩,⟨Z1008,Z6962,Z1008,Z1008⟩,(R u118 Z1986 118),(R u62 (R Z3183 u54 54) 62)⟩,⟨⟨Z347,(R (R Z5762 u32 32) u96 96),Z347,Z347⟩,⟨(R Z1224 u56 56),(R Z7205 u92 92),(R Z1224 u56 56),(R Z1224 u56 56)⟩,Z2242,Z3559⟩,⟨⟨(R u107 Z547 107),(R Z6268 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1407 u92 92),(R (R (R Z7383 u16 16) u104 104) u116 116),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 (R u107 Z2409 107) 109),Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4942 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z920,(R Z6833 u104 104),Z920,Z920⟩,⟨Z1778,(R Z7688 u92 92),Z1778,Z1778⟩,Z2976⟩,⟨⟨(R u65 Z221 65),(R (R Z5381 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1091 u117 117),(R (R Z6995 u92 92) u104 104),(R Z1091 u117 117),(R Z1091 u117 117)⟩,Z2054,Z3359⟩,⟨⟨Z372,(R Z5968 u16 16),Z372,Z372⟩,⟨(R u93 Z1299 93),(R Z7255 u92 92),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u107 Z2275 107),Z3637⟩,⟨⟨(R Z590 u16 16),(R Z6404 u88 88),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1435 u32 32),(R (R Z7428 u88 88) u104 104),(R Z1435 u32 32),(R Z1435 u32 32)⟩,(R u49 Z2499 49),(R (R Z4010 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5064 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,(R Z6891 u92 92),Z960,Z960⟩,⟨Z1844,(R Z7776 u104 104),Z1844,Z1844⟩,(R u107 Z3031 107)⟩,⟨⟨Z276,Z5526,Z276,Z276⟩,⟨(R u118 Z1131 118),(R (R Z7062 u16 16) u104 104),(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z2178,Z3451⟩,⟨⟨(R u65 Z437 65),Z6044,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1321,(R (R Z7302 u16 16) u116 116),Z1321,Z1321⟩,(R u109 Z2315 109),Z3688⟩,⟨⟨Z676,(R Z6468 u88 88),Z676,Z676⟩,⟨(R u93 Z1513 93),(R Z7469 u116 116),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u49 Z2531 49),(R (R Z4476 u32 32) u96 96)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5150 u32 32) u78 78) u96 96),Z159,Z159⟩,⟨Z992,(R (R Z6927 u16 16) u116 116),Z992,Z992⟩,Z1890,(R u64 Z3071 64)⟩,⟨⟨Z320,(R (R Z5616 u32 32) u96 96),Z320,Z320⟩,⟨Z1186,(R Z7161 u104 104),Z1186,Z1186⟩,(R u43 Z2225 43),Z3496⟩,⟨⟨Z499,(R Z6145 u104 104),Z499,Z499⟩,⟨Z1353,(R (R (R Z7337 u16 16) u88 88) u104 104),Z1353,Z1353⟩,(R u62 (R u45 Z2332 45) 62),Z3760⟩,⟨⟨Z753,Z6735,Z753,Z753⟩,⟨Z1590,(R Z7567 u88 88),Z1590,Z1590⟩,(R Z2650 u56 56),(R (R Z4741 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4860 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z6796 u92 92),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R Z7641 u88 88),Z1742,Z1742⟩,(R u113 Z2921 113)⟩,⟨⟨Z186,Z5324,Z186,Z186⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z6971 u88 88),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,Z1996,(R Z3260 u128 128)⟩,⟨⟨Z351,(R (R Z5768 u32 32) u96 96),Z351,Z351⟩,⟨Z1254,(R Z7227 u88 88),Z1254,Z1254⟩,(R u43 Z2246 43),Z3581⟩,⟨⟨(R u107 Z556 107),Z6298,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1411 u92 92),(R Z7401 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,Z2435,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4982,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z924,Z6849,Z924,Z924⟩,⟨Z1782,Z7703,Z1782,Z1782⟩,Z2988⟩,⟨⟨(R u65 Z231 65),Z5428,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1098,(R Z7003 u104 104),Z1098,Z1098⟩,Z2062,Z3392⟩,⟨⟨Z380,Z5980,Z380,Z380⟩,⟨Z1309,(R Z7266 u104 104),Z1309,Z1309⟩,Z2294,Z3653⟩,⟨⟨Z609,Z6418,Z609,Z609⟩,⟨(R u93 Z1495 93),Z7435,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2509 113),(R (R (R Z4150 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5078 u32 32) u78 78) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,Z6899,Z970,Z970⟩,⟨Z1853,(R Z7789 u116 116),Z1853,Z1853⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z294 u78 78),(R (R Z5545 u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u118 Z1141 118),(R Z7095 u88 88),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2202,Z3458⟩,⟨⟨Z470,(R Z6056 u88 88),Z470,Z470⟩,⟨Z1325,(R Z7311 u16 16),Z1325,Z1325⟩,(R u109 Z2320 109),Z3712⟩,⟨⟨(R Z693 u16 16),(R Z6488 u88 88),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1517 93),(R Z7503 u88 88),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u118 (R u113 Z2555 113) 118),(R (R Z4560 u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5156 u32 32) u78 78) u96 96),Z164,Z164⟩,⟨Z996,(R Z6936 u92 92),Z996,Z996⟩,(R u109 Z1931 109),(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z330,(R (R Z5665 u32 32) u96 96),Z330,Z330⟩,⟨(R u119 Z1190 119),(R (R Z7178 u16 16) u92 92),(R u119 Z1190 119),(R u119 Z1190 119)⟩,(R u107 Z2229 107),Z3505⟩,⟨⟨(R Z506 u78 78),(R Z6188 u88 88),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1357 u92 92),(R (R Z7347 u16 16) u104 104),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u45 Z2336 45),Z3765⟩,⟨⟨Z767,(R Z6758 u104 104),Z767,Z767⟩,⟨(R (R Z1595 u29 29) u32 32),(R (R Z7572 u88 88) u104 104),(R (R Z1595 u29 29) u32 32),(R (R Z1595 u29 29) u32 32)⟩,(R Z2654 u56 56),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4865 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z6806 u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R (R Z7650 u88 88) u92 92),Z1756,Z1756⟩,Z2942⟩,⟨⟨Z190,(R (R Z5342 u32 32) u96 96),Z190,Z190⟩,⟨(R Z1063 u29 29),(R Z6975 u88 88),(R Z1063 u29 29),(R Z1063 u29 29)⟩,(R Z2021 u55 55),(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z356,(R (R Z5774 u32 32) u96 96),Z356,Z356⟩,⟨(R Z1279 u29 29),Z7239,(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u43 Z2251 43),Z3601⟩,⟨⟨Z565,Z6314,Z565,Z565⟩,⟨Z1417,Z7412,Z1417,Z1417⟩,(R Z2483 u104 104),Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5014 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R Z6863 u104 104),Z932,Z932⟩,⟨(R u43 Z1793 43),(R Z7734 u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R Z2995 u126 126)⟩,⟨⟨Z244,(R (R Z5465 u32 32) u96 96),Z244,Z244⟩,⟨Z1106,(R Z7016 u104 104),Z1106,Z1106⟩,(R u109 (R u107 Z2129 107) 109),Z3412⟩,⟨⟨(R Z400 u88 88),(R Z6007 u104 104),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1313,(R Z7293 u16 16),Z1313,Z1313⟩,(R u45 Z2305 45),Z3671⟩,⟨⟨(R Z616 u92 92),(R Z6432 u116 116),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u93 Z1500 93),(R (R Z7447 u92 92) u104 104),(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u113 Z2518 113),(R (R Z4216 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5105 u32 32) u78 78) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z983,(R Z6911 u104 104),Z983,Z983⟩,Z1862,Z3047⟩,⟨⟨(R Z298 u78 78),Z5567,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1150,(R Z7109 u88 88),Z1150,Z1150⟩,Z2206,Z3464⟩,⟨⟨Z475,(R Z6080 u104 104),Z475,Z475⟩,⟨Z1339,(R (R Z7322 u16 16) u92 92),Z1339,Z1339⟩,(R u109 Z2324 109),Z3718⟩,⟨⟨(R Z697 u16 16),(R Z6715 u16 16),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u62 Z1537 62),(R Z7512 u92 92),(R u62 Z1537 62),(R u62 Z1537 62)⟩,Z2575,(R (R Z4568 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,(R (R Z5225 u32 32) u96 96),Z173,Z173⟩,⟨Z1000,Z6944,Z1000,Z1000⟩,Z1956,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z334,(R (R Z5671 u32 32) u96 96),Z334,Z334⟩,⟨(R u119 Z1194 119),(R Z7186 u16 16),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R u107 Z2234 107),Z3521⟩,⟨⟨(R Z510 u78 78),(R Z6242 u16 16),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1362,(R (R (R Z7357 u16 16) u92 92) u116 116),Z1362,Z1362⟩,(R u109 Z2356 109),Z3799⟩,⟨⟨Z775,(R (R Z6773 u16 16) u104 104),Z775,Z775⟩,⟨(R u93 Z1612 93),(R Z7588 u92 92),(R u93 Z1612 93),(R u93 Z1612 93)⟩,(R (R u118 (R Z2785 u117 117) 118) u126 126),Z4790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4803 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z821,(R Z6781 u88 88),Z821,Z821⟩,⟨Z1618,(R Z7612 u104 104),Z1618,Z1618⟩,(R u120 (R u119 Z2822 119) 120)⟩,⟨⟨Z179,(R (R Z5270 u32 32) u96 96),Z179,Z179⟩,⟨Z1005,(R Z6959 u88 88),Z1005,Z1005⟩,(R Z1969 u54 54),(R u62 Z3165 62)⟩,⟨⟨Z343,(R (R Z5758 u32 32) u96 96),Z343,Z343⟩,⟨Z1213,Z7195,Z1213,Z1213⟩,(R u107 Z2239 107),Z3553⟩,⟨⟨(R u43 Z531 43),(R Z6258 u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R (R Z7371 u16 16) u104 104),Z1397,Z1397⟩,(R u45 (R u43 Z2393 43) 45),Z3847⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,(R Z6822 u88 88),Z905,Z905⟩,⟨Z1773,(R (R Z7667 u88 88) u104 104),Z1773,Z1773⟩,(R u62 Z2965 62)⟩,⟨⟨(R u1 Z195 1),(R (R Z5376 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1071,(R Z6987 u116 116),Z1071,Z1071⟩,Z2050,Z3324⟩,⟨⟨Z365,(R (R Z5787 u32 32) u96 96),Z365,Z365⟩,⟨Z1290,(R Z7249 u92 92),Z1290,Z1290⟩,(R u107 Z2272 107),Z3620⟩,⟨⟨(R Z587 u16 16),Z6352,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1429,(R Z7423 u88 88),Z1429,Z1429⟩,(R u49 Z2491 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z957,Z6888,Z957,Z957⟩,⟨Z1833,(R (R (R Z7754 u92 92) u104 104) u116 116),Z1833,Z1833⟩,(R u43 Z3009 43)⟩,⟨⟨Z267,(R (R Z5472 u32 32) u96 96),Z267,Z267⟩,⟨Z1127,(R (R Z7056 u16 16) u88 88),Z1127,Z1127⟩,Z2175,Z3434⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z6038 u16 16),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1318,(R Z7298 u16 16),Z1318,Z1318⟩,(R u45 Z2312 45),Z3682⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6460 u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1507 93),(R Z7456 u116 116),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u49 Z2525 49),(R (R Z4384 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,(R Z5135 u78 78),Z139,Z139⟩,⟨Z989,(R Z6923 u16 16),Z989,Z989⟩,(R Z1887 u116 116),(R u64 Z3065 64)⟩,⟨⟨Z308,(R (R Z5611 u32 32) u96 96),Z308,Z308⟩,⟨Z1160,(R Z7139 u104 104),Z1160,Z1160⟩,(R u43 Z2222 43),Z3491⟩,⟨⟨Z488,Z6118,Z488,Z488⟩,⟨Z1350,(R (R Z7332 u16 16) u88 88),Z1350,Z1350⟩,Z2329,Z3756⟩,⟨⟨(R Z749 u16 16),Z6724,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z7534 u116 116),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,(R u113 Z2616 113),(R (R Z4586 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4839 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z828 u96 96),(R Z6787 u104 104),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7633 u88 88) u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u119 (R Z2839 u117 117) 119)⟩,⟨⟨Z183,(R (R Z5276 u32 32) u96 96),Z183,Z183⟩,⟨Z1009,Z6964,Z1009,Z1009⟩,(R u118 Z1988 118),Z3211⟩,⟨⟨Z348,(R (R Z5763 u32 32) u96 96),Z348,Z348⟩,⟨(R (R Z1225 u32 32) u56 56),Z7206,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,(R u43 Z2243 43),Z3572⟩,⟨⟨(R u107 Z548 107),(R (R Z6269 u16 16) u104 104),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1408 u92 92),(R (R Z7386 u16 16) u104 104),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4956 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z921,(R Z6839 u92 92),Z921,Z921⟩,⟨Z1779,(R (R Z7691 u92 92) u104 104),Z1779,Z1779⟩,Z2982⟩,⟨⟨(R u65 Z225 65),Z5387,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,(R (R Z6996 u92 92) u116 116),Z1095,Z1095⟩,Z2056,Z3372⟩,⟨⟨(R Z374 u16 16),Z5972,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1304,Z7258,Z1304,Z1304⟩,(R u107 Z2276 107),Z3639⟩,⟨⟨(R Z591 u16 16),Z6406,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1439 u32 32),(R (R Z7429 u88 88) u116 116),(R Z1439 u32 32),(R Z1439 u32 32)⟩,(R u49 Z2505 49),(R (R Z4012 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R Z5066 u78 78),Z87,Z87⟩,⟨Z967,Z6892,Z967,Z967⟩,⟨Z1847,(R Z7777 u116 116),Z1847,Z1847⟩,(R u107 Z3033 107)⟩,⟨⟨Z285,(R (R Z5542 u32 32) u96 96),Z285,Z285⟩,⟨Z1138,(R (R Z7063 u16 16) u116 116),Z1138,Z1138⟩,Z2197,Z3452⟩,⟨⟨(R u65 Z440 65),Z6048,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R Z7305 u16 16),Z1322,Z1322⟩,(R u109 Z2316 109),Z3707⟩,⟨⟨Z677,(R (R Z6469 u88 88) u104 104),Z677,Z677⟩,⟨(R u93 Z1514 93),(R (R Z7474 u104 104) u116 116),(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u49 Z2532 49),(R (R Z4554 u32 32) u96 96)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5151 u32 32) u78 78) u96 96),Z160,Z160⟩,⟨Z993,Z6933,Z993,Z993⟩,(R u45 Z1892 45),Z3076⟩,⟨⟨Z323,Z5640,Z323,Z323⟩,⟨(R u119 Z1187 119),(R Z7173 u16 16),(R u119 Z1187 119),(R u119 Z1187 119)⟩,(R u107 Z2226 107),Z3498⟩,⟨⟨Z500,(R Z6152 u116 116),Z500,Z500⟩,⟨(R Z1354 u92 92),(R (R (R Z7338 u16 16) u88 88) u116 116),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u45 Z2333 45),Z3761⟩,⟨⟨Z755,(R Z6736 u88 88),Z755,Z755⟩,⟨Z1591,(R (R Z7568 u88 88) u92 92),Z1591,Z1591⟩,(R Z2651 u56 56),(R Z4754 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4861 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z6797,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1748,(R (R Z7643 u88 88) u92 92),Z1748,Z1748⟩,(R u113 Z2924 113)⟩,⟨⟨Z187,(R (R Z5330 u32 32) u96 96),Z187,Z187⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z6972 u88 88) u92 92),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R Z2017 u55 55),(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z352,(R (R Z5769 u32 32) u96 96),Z352,Z352⟩,⟨(R Z1275 u29 29),(R (R Z7228 u88 88) u92 92),(R Z1275 u29 29),(R Z1275 u29 29)⟩,(R u43 Z2247 43),Z3582⟩,⟨⟨(R u107 Z557 107),(R Z6302 u88 88),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1412,Z7402,Z1412,Z1412⟩,(R Z2457 u16 16),Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4992 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R Z6850 u104 104),Z926,Z926⟩,⟨Z1784,(R Z7713 u116 116),Z1784,Z1784⟩,Z2992⟩,⟨⟨(R u65 Z232 65),(R (R Z5433 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1100,(R Z7004 u116 116),Z1100,Z1100⟩,Z2064,Z3393⟩,⟨⟨Z381,(R Z5984 u88 88),Z381,Z381⟩,⟨Z1310,Z7270,Z1310,Z1310⟩,(R u45 Z2299 45),Z3654⟩,⟨⟨Z613,Z6422,Z613,Z613⟩,⟨(R u93 Z1497 93),(R Z7438 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2510 113),(R (R (R Z4152 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5083 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z971,Z6904,Z971,Z971⟩,⟨Z1856,(R Z7797 u104 104),Z1856,Z1856⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z295 u78 78),(R (R Z5546 u32 32) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1142 u88 88),Z7098,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2203,Z3460⟩,⟨⟨Z471,Z6066,Z471,Z471⟩,⟨Z1326,(R (R Z7314 u16 16) u104 104),Z1326,Z1326⟩,(R u109 Z2321 109),Z3713⟩,⟨⟨(R Z694 u16 16),(R (R Z6552 u92 92) u116 116),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1518 93),(R (R Z7506 u88 88) u104 104),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2556 113),(R (R Z4562 u32 32) u96 96)⟩⟩,⟨⟨⟨Z166,(R Z5180 u78 78),Z166,Z166⟩,⟨Z997,Z6937,Z997,Z997⟩,(R Z1939 u117 117),(R (R Z3102 u92 92) u116 116)⟩,⟨⟨Z331,(R (R Z5666 u32 32) u96 96),Z331,Z331⟩,⟨Z1191,(R Z7179 u16 16),Z1191,Z1191⟩,(R u107 Z2230 107),Z3506⟩,⟨⟨(R Z507 u78 78),(R Z6234 u16 16),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1359 u92 92),(R Z7351 u16 16),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u62 (R u45 Z2337 45) 62),Z3793⟩,⟨⟨Z772,(R (R Z6767 u16 16) u88 88),Z772,Z772⟩,⟨(R u93 Z1609 93),(R (R Z7573 u88 88) u116 116),(R u93 Z1609 93),(R u93 Z1609 93)⟩,(R u120 (R u118 Z2772 118) 120),(R (R Z4774 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4867 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6809,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,(R Z7653 u88 88),Z1768,Z1768⟩,Z2946⟩,⟨⟨Z191,(R (R Z5353 u32 32) u96 96),Z191,Z191⟩,⟨(R Z1064 u29 29),(R (R Z6976 u88 88) u104 104),(R Z1064 u29 29),(R Z1064 u29 29)⟩,(R Z2022 u55 55),Z3318⟩,⟨⟨Z357,(R (R Z5776 u32 32) u96 96),Z357,Z357⟩,⟨(R u93 Z1281 93),Z7241,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u43 Z2252 43),Z3602⟩,⟨⟨Z568,Z6316,Z568,Z568⟩,⟨Z1421,(R Z7413 u92 92),Z1421,Z1421⟩,(R Z2484 u128 128),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5015 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R (R Z6869 u104 104) u116 116),Z933,Z933⟩,⟨(R u107 Z1815 107),(R (R Z7736 u92 92) u116 116),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2996⟩,⟨⟨Z247,(R (R Z5466 u32 32) u96 96),Z247,Z247⟩,⟨Z1107,(R (R Z7022 u104 104) u116 116),Z1107,Z1107⟩,(R u109 (R u107 Z2139 107) 109),Z3415⟩,⟨⟨(R Z401 u104 104),(R Z6008 u104 104),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1314,(R Z7294 u16 16),Z1314,Z1314⟩,(R u45 Z2306 45),Z3672⟩,⟨⟨Z618,Z6442,Z618,Z618⟩,⟨(R u93 Z1501 93),(R (R Z7448 u92 92) u116 116),(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u113 Z2519 113),(R (R Z4274 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5108 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,(R Z6917 u16 16),Z984,Z984⟩,Z1863,Z3052⟩,⟨⟨(R Z299 u78 78),(R (R Z5588 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1151,(R (R Z7112 u88 88) u104 104),Z1151,Z1151⟩,(R u43 Z2212 43),Z3465⟩,⟨⟨Z478,(R Z6084 u116 116),Z478,Z478⟩,⟨Z1340,(R Z7323 u16 16),Z1340,Z1340⟩,(R u109 Z2325 109),Z3719⟩,⟨⟨Z724,Z6718,Z724,Z724⟩,⟨(R u62 Z1538 62),(R Z7517 u116 116),(R u62 Z1538 62),(R u62 Z1538 62)⟩,(R u49 Z2579 49),(R (R Z4570 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R Z5237 u32 32) u96 96),Z175,Z175⟩,⟨Z1001,(R Z6949 u92 92),Z1001,Z1001⟩,(R Z1964 u54 54),(R u109 Z3143 109)⟩,⟨⟨Z335,(R (R Z5753 u32 32) u96 96),Z335,Z335⟩,⟨(R Z1195 u88 88),(R Z7190 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u107 Z2235 107),Z3540⟩,⟨⟨(R Z511 u78 78),(R Z6244 u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1363,(R (R Z7360 u16 16) u92 92),Z1363,Z1363⟩,(R u109 Z2357 109),Z3800⟩,⟨⟨Z776,(R (R Z6774 u16 16) u116 116),Z776,Z776⟩,⟨(R u93 Z1613 93),Z7598,(R u93 Z1613 93),(R u93 Z1613 93)⟩,(R u120 (R u119 Z2818 119) 120),Z4791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26329 ok26329)
