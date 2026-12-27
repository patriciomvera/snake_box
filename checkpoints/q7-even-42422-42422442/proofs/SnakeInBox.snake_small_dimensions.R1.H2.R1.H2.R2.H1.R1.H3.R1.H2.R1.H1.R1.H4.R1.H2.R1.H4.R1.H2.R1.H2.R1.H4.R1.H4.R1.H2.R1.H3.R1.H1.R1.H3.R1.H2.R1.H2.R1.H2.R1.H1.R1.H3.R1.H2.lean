import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s24628 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116561319460892) (lf 90117) (lf 90117)) (node (lf 1368199) (lf 86869740617758) (lf 1368199) (lf 1368199)) (node (lf 128107668906121) (lf 6493992581253686394892) (lf 128107668906121) (lf 128107668906121)) (lf 110016824868412175078228012)) (node (node (lf 900803497552822404) (lf 113262784675918) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819243175) (lf 918836585008037946) (lf 12819243175) (lf 12819243175)) (node (lf 44535523123217) (lf 1098981674178215972) (lf 44535523123217) (lf 44535523123217)) (lf 8389615675)) (node (node (lf 44533509398543) (lf 954842292282884112) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573477) (lf 950357387439915022) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385241) (lf 1062953978281427006) (lf 5973385241) (lf 5973385241)) (lf 3162411)) (node (node (lf 10330573028832560988180) (lf 94564442800156) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1432179870104240158) (lf 14966784056) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 1990887) (lf 3506545))) (node (node (node (lf 872488965) (lf 918841537910636588) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 837764092986343468) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928551710733) (lf 8707691942095406694412) (lf 59928551710733) (lf 59928551710733)) (lf 17114718439)) (node (node (lf 42332338626565) (lf 837748699420655632) (lf 42332338626565) (lf 42332338626565)) (node (lf 1071961176731369638) (lf 954875276826345536) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858284177) (lf 101166478721066) (lf 114912858284177) (lf 114912858284177)) (lf 14093884496544365527102)) (node (node (lf 97316510998665) (lf 83571205439512) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819308723) (lf 950357388916310052) (lf 12819308723) (lf 12819308723)) (node (lf 104576584825608356753915930) (lf 15570862148) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408193)) (node (node (lf 3959676955) (lf 954865381221548060) (lf 3959676955) (lf 3959676955)) (node (lf 175926222979120) (lf 129757943062636) (lf 175926222979120) (lf 175926222979120)) (lf 6778560549) (lf 3539325))) (node (node (node (lf 11074183301) (lf 107214866481210) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1144008871808598060) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 846766899831537684) (lf 130306155323589) (lf 130306155323589)) (lf 9224480056519836713138)) (node (node (lf 112711552868493) (lf 7822194185559232315408) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 927851480844189768) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 12617908272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3350935)) (node (node (lf 15944596496403) (lf 900803493190172696) (lf 15944596496403) (lf 15944596496403)) (node (lf 466997) (lf 950367284655325222) (lf 466997) (lf 466997)) (lf 8389402717) (lf 3490125)) (node (node (lf 10551960982613777399830) (lf 1144024264971190300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747289221) (lf 7674512142180183867400) (lf 117111747289221) (lf 117111747289221)) (lf 15638257831) (lf 107212048171024))) (node (node (node (lf 1677795335) (lf 8322023459) (lf 1677795335) (lf 1677795335)) (node (lf 130304812916909) (lf 954862083492184116) (lf 130304812916909) (lf 130304812916909)) (node (lf 100948774286038799349235726) (lf 6494019616045590200356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1040503)) (node (node (lf 10671497359) (lf 79171280175120) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864371) (lf 116009483362340) (lf 64325255864371) (lf 64325255864371)) (node (lf 581655) (lf 130853829984306) (lf 581655) (lf 581655)) (lf 3424537)) (node (node (lf 7822230218758660702340) (lf 810734797835190300) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916399648923) (lf 950373882530496562) (lf 103916399648923) (lf 103916399648923)) (lf 1826975) (lf 3440993)) (node (node (lf 417827) (lf 7527046288075924013086) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 855787292420718600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7181262891) (lf 94568939094044)))) (node (node (node (node (lf 1138821) (lf 13087244316) (lf 1138821) (lf 1138821)) (node (lf 3825524773) (lf 900806793335734302) (lf 3825524773) (lf 3825524773)) (node (lf 8560262138234951729288) (lf 90169349013516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307833233580)) (node (node (lf 1006739467) (lf 13087244384) (lf 1006739467) (lf 1006739467)) (node (lf 16040583345) (lf 954865382027067450) (lf 16040583345) (lf 16040583345)) (node (lf 53331750395977) (lf 129753378816036) (lf 53331750395977) (lf 53331750395977)) (lf 17114816699)) (node (node (lf 44533509398537) (lf 1143993478645809168) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973625493) (lf 950350790772703252) (lf 101716973625493) (lf 101716973625493)) (node (lf 729161) (lf 127557309005904) (lf 729161) (lf 729161)) (lf 3326251)) (node (node (lf 12416393367) (lf 98960341893148) (lf 12416393367) (lf 12416393367)) (node (lf 12819325087) (lf 15570985148) (lf 12819325087) (lf 12819325087)) (lf 1925315) (lf 3408249))) (node (node (node (lf 2483134469) (lf 1144021519279570988) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 918828887084367916) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 1062952875548573708) (lf 59928551661581) (lf 59928551661581)) (lf 7449976913)) (node (node (lf 42334217805837) (lf 927820693310242832) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 954876376337989696) (lf 1450033) (lf 1450033)) (node (lf 114912791199888) (lf 12617859114) (lf 114912791199888) (lf 114912791199888)) (lf 1148555360443547838)) (node (node (lf 114910844559501) (lf 711652312329994264) (lf 114910844559501) (lf 114910844559501)) (node (lf 16577405095) (lf 950367284521107492) (lf 16577405095) (lf 16577405095)) (node (lf 1810587) (lf 15570960464) (lf 1810587) (lf 1810587)) (lf 3522881)) (node (node (lf 12550660251) (lf 109955995140124) (lf 12550660251) (lf 12550660251)) (node (lf 1630403) (lf 15839420524) (lf 1630403) (lf 1630403)) (lf 15638241445) (lf 3441023))) (node (node (node (lf 1105927) (lf 107214866743354) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 837768495059386420) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 97866467393556) (lf 130306960629957) (lf 130306960629957)) (lf 8389566549)) (node (node (lf 918828891648401546) (lf 810727104206766096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92487031319405306755432466) (lf 954875277631717452) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470204565) (lf 1062977067220303920) (lf 134704470204565) (lf 134704470204565)) (lf 3293453)) (node (node (lf 46731190542357) (lf 83569326686232) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543129) (lf 1071972720931880998) (lf 4362543129) (lf 4362543129)) (lf 6241820701) (lf 3539279)) (node (node (lf 12819095703) (lf 112158508154908) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 846767998537875464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 89620398440472))) (node (node (node (lf 40133852274697) (lf 139648916504640) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 1144013269855109172) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 846773497975144484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114783975)) (node (node (lf 113810124955787) (lf 7822320286348798918672) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638464533) (lf 950356287525617672) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023641) (lf 127555966795832) (lf 2023641) (lf 2023641)) (lf 3440925)) (node (node (lf 2080563207) (lf 918821190502694940) (lf 2080563207) (lf 2080563207)) (node (lf 9224227824150620029082) (lf 1098994319501459506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1585320401457348688) (lf 3539297)) (node (node (lf 1466531) (lf 7822230222052832739358) (lf 1466531) (lf 1466531)) (node (lf 12101460469257547055112) (lf 12617580552) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16040943787) (lf 102265520603164)))) (node (node (node (node (lf 1138823) (lf 89620801388574) (lf 1138823) (lf 1138823)) (node (lf 3825524745) (lf 7822347315643144585246) (lf 3825524745) (lf 3825524745)) (node (lf 5302231115) (lf 93467883945996) (lf 5302231115) (lf 5302231115)) (lf 130307430383788)) (node (node (lf 9597722763) (lf 139651063988320) (lf 9597722763) (lf 9597722763)) (node (lf 16040419495) (lf 1144016568389992506) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395921) (lf 96768163708966) (lf 53331750395921) (lf 53331750395921)) (lf 1711436586065756252)) (node (node (lf 10035389090457605734408) (lf 810731499300290584) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702859460757) (lf 116011094409236) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368537) (lf 129757942874220) (lf 14564368537) (lf 14564368537)) (lf 3309875)) (node (node (lf 12416393353) (lf 954862082686615580) (lf 12416393353) (lf 12416393353)) (node (lf 2089151) (lf 1540179) (lf 2089151) (lf 2089151)) (lf 1597603) (lf 3506553))) (node (node (node (lf 4630814725) (lf 918841538447507508) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 1144008871808335916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947084) (lf 15570403340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 202317522370640)) (node (node (lf 81000834017453136398098442) (lf 1143993478645252112) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477613) (lf 116556554731584) (lf 4362477613) (lf 4362477613)) (node (lf 696403) (lf 846777896827027504) (lf 696403) (lf 696403)) (lf 3162371)) (node (node (lf 14027202705) (lf 810731500105793560) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287270038) (lf 1071972720797663268) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1728667) (lf 1071986469256413292) (lf 1728667) (lf 1728667)) (lf 3293509)) (node (node (lf 51129237020685) (lf 6442975260) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 15973736558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547845) (lf 89619861569552))) (node (node (node (lf 9597689991) (lf 112161125400640) (lf 9597689991) (lf 9597689991)) (node (lf 103915460059301) (lf 954862082686713908) (lf 103915460059301) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 12617678868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 134706483601589)) (node (node (lf 17043571204103) (lf 7822257235954015617040) (lf 17043571204103) (lf 17043571204103)) (node (lf 102816485367955) (lf 1144026463994642508) (lf 102816485367955) (lf 102816485367955)) (node (lf 9002984002601856041108) (lf 130853695766576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375377)) (node (node (lf 99516071190675) (lf 7822338305145354944536) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 950360688256548912) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3539285)) (node (node (lf 10604445840) (lf 113258019799068) (lf 10604445840) (lf 10604445840)) (node (lf 5302198343) (lf 7674611221371986198536) (lf 5302198343) (lf 5302198343)) (lf 15638249700) (lf 107212584779800))) (node (node (node (lf 84122371432583) (lf 954873085252239432) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707655931444491223180) (lf 927843783054721082) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 846774597486788644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 206716105818168)) (node (node (lf 13892706439) (lf 7822338300747308433424) (lf 13892706439) (lf 13892706439)) (node (lf 11363716797751741415444) (lf 950367282642059272) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728663) (lf 7674728341350577111096) (lf 1728663) (lf 1728663)) (lf 3359007)) (node (node (lf 1253527) (lf 1144001175226662940) (lf 1253527) (lf 1253527)) (node (lf 12685099188) (lf 950367285863284792) (lf 12685099188) (lf 12685099188)) (lf 942187) (lf 3309923)) (node (node (lf 99517413499013) (lf 7527109338470707314718) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614601) (lf 8707800026287440527368) (lf 114912455614601) (lf 114912455614601)) (lf 1941613) (lf 4496818204)))) (node (node (node (node (lf 1335443) (lf 89620801650718) (lf 1335443) (lf 1335443)) (node (lf 3825606665) (lf 9371900839435329765406) (lf 3825606665) (lf 3825606665)) (node (lf 13893197963) (lf 96766418878476) (lf 13893197963) (lf 13893197963)) (lf 8523735119)) (node (node (lf 7453250302387237781643) (lf 684626316519211024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583335) (lf 109957605818432) (lf 16040583335) (lf 16040583335)) (node (lf 5436416017) (lf 12617826342) (lf 5436416017) (lf 5436416017)) (lf 2089087)) (node (node (lf 114908697059465) (lf 918817891967795224) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759956) (lf 1062965520469164052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 15973449838) (lf 761883) (lf 761883)) (lf 3506491)) (node (node (lf 7969822186296669536392) (lf 102258876825628) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047669808) (lf 127557510398020) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693637) (lf 3391869))) (node (node (node (lf 13221568645) (lf 1144021519816441908) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 9371864818334892130348) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 96766553096206) (lf 130306155323595) (lf 130306155323595)) (lf 7852679219)) (node (node (lf 112709673787531) (lf 7600770206279531741200) (lf 112709673787531) (lf 112709673787531)) (node (lf 401425) (lf 139646433460288) (lf 401425) (lf 401425)) (node (lf 1990867) (lf 936852088397889584) (lf 1990867) (lf 1990867)) (lf 3285391)) (node (node (lf 3422724115) (lf 7822257240352062128152) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 950357389050527782) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 16376463476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490121)) (node (node (lf 1279072873654468620) (lf 927851479636181020) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 112713432342661) (lf 6493884492663606050824) (lf 112713432342661) (lf 112713432342661)) (lf 7449927719) (lf 900827137522073616))) (node (node (node (lf 13356032135) (lf 116559171977280) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 7822338320538517733428) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 134150351650836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 134706416484532)) (node (node (lf 9961593089371192508422) (lf 900799095143661584) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8929061900174174208146) (lf 116556554829908) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729111) (lf 1098981675117740082) (lf 729111) (lf 729111)) (lf 3178773)) (node (node (lf 117110136316053) (lf 9371900836136794882072) (lf 117110136316053) (lf 117110136316053)) (node (lf 11585104751532957909018) (lf 14966718512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1040479) (lf 3539291)) (node (node (lf 1245328) (lf 1144030862041055260) (lf 1245328) (lf 1245328)) (node (lf 15503794375) (lf 96766150443016) (lf 15503794375) (lf 15503794375)) (lf 15638233288) (lf 1144003925751349272))) (node (node (node (lf 110511187370117) (lf 954875284275494988) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879669927) (lf 1144016568389730362) (lf 11879669927) (lf 11879669927)) (node (lf 5436465229) (lf 855787294299766820) (lf 5436465229) (lf 5436465229)) (lf 2056315)) (node (node (lf 26939175854093) (lf 7822347307946563190800) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915996995749) (lf 116011094343692) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002143725928598) (lf 15570763832) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3522847)) (node (node (lf 1302679) (lf 900814488306286620) (lf 1302679) (lf 1302679)) (node (lf 35738356244511) (lf 1071972722139840568) (lf 35738356244511) (lf 35738356244511)) (lf 1990885) (lf 3375473)) (node (node (lf 1026919682631049378) (lf 900806791725056030) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912455598217) (lf 6493893502061884063756) (lf 114912455598217) (lf 114912455598217)) (lf 8389501005) (lf 112163272884252))))) (node (node (node (node (node (lf 155655) (lf 10939531292) (lf 155655) (lf 155655)) (node (lf 1892519) (lf 1144001175226941470) (lf 1892519) (lf 1892519)) (node (lf 8560262142083443769540) (lf 6789140486433576091660) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 130307900154029)) (node (node (lf 900803498022609030) (lf 116561319559252) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879637135) (lf 9371864826031473524794) (lf 11879637135) (lf 11879637135)) (node (lf 6510223439) (lf 12617809956) (lf 6510223439) (lf 6510223439)) (lf 8523833403)) (node (node (lf 26939175837705) (lf 954842294161932304) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916265447589) (lf 116011094360078) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288969) (lf 12752224318) (lf 6510288969) (lf 6510288969)) (lf 3244331)) (node (node (lf 10330573028832560988168) (lf 94566321848348) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564859) (lf 116011228954686) (lf 1564859) (lf 1564859)) (lf 1892547) (lf 3539313))) (node (node (node (lf 2483101701) (lf 954870334929666092) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 7527109346167288709164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162629) (lf 101164465455116) (lf 59928820162629) (lf 59928820162629)) (lf 16040911055)) (node (node (lf 24740957921293) (lf 79169132396560) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071953479747289230) (lf 112156629106752) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912724066449) (lf 855787294702420010) (lf 114912724066449) (lf 114912724066449)) (lf 14093884494345342271550)) (node (node (lf 114908697043081) (lf 1143997876691763224) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416606375) (lf 950360687451242532) (lf 12416606375) (lf 12416606375)) (node (lf 1810643) (lf 129755526299716) (lf 1810643) (lf 1810643)) (lf 3440961)) (node (node (lf 3959644179) (lf 102261024309276) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 134155989573748) (lf 565315) (lf 565315)) (lf 15906709733) (lf 3359103))) (node (node (node (lf 13221666949) (lf 900827140340645946) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 837768491032854580) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 90169885884436) (lf 114912724033677) (lf 114912724033677)) (lf 2007157)) (node (node (lf 112711552835717) (lf 9371720687753653223440) (lf 112711552835717) (lf 112711552835717)) (node (lf 11289668610479358230546) (lf 954873078608461896) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 102762089264516544363790356) (lf 104465416306736) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3227913)) (node (node (lf 46731190509587) (lf 918817891968090136) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825639449) (lf 950373881725190182) (lf 3825639449) (lf 3825639449)) (lf 6510321693) (lf 3539277)) (node (node (lf 10551960982613777399822) (lf 927853678659469340) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377182341) (lf 846766899026231304) (lf 125908377182341) (lf 125908377182341)) (lf 16577847527) (lf 107212048400400))) (node (node (node (lf 4899020807) (lf 10939760704) (lf 4899020807) (lf 4899020807)) (node (lf 130304007577741) (lf 954862085371232308) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 846770199440212004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 974951)) (node (node (lf 113810124972175) (lf 79173159223312) (lf 113810124972175) (lf 113810124972175)) (node (lf 29140480991253) (lf 950340894362599432) (lf 29140480991253) (lf 29140480991253)) (node (lf 974871) (lf 134152364916786) (lf 974871) (lf 974871)) (lf 3490073)) (node (node (lf 954862087049461892) (lf 837756396002066460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001394393267) (lf 127557510250546) (lf 138001394393267) (lf 138001394393267)) (lf 12986944728738600517712) (lf 3473761)) (node (node (lf 1351843) (lf 7822194193255813709854) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 936852085713534984) (lf 1646665) (lf 1646665)) (lf 16040960235) (lf 107213926793244)))) (node (node (node (node (lf 1204357) (lf 139648916504604) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 7822338308443889827870) (lf 2617548809) (lf 2617548809)) (node (lf 8560262142083443769480) (lf 6494019602851450667020) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1067481769849749676)) (node (node (lf 2885787659) (lf 139646433230883) (lf 2885787659) (lf 2885787659)) (node (lf 16040468623) (lf 954865383906115642) (lf 16040468623) (lf 16040468623)) (node (lf 5436448841) (lf 134151425392676) (lf 5436448841) (lf 5436448841)) (lf 16846315707)) (node (node (lf 10035389073414974177288) (lf 1143993478646038544) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025317) (lf 950356288330924052) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973286937) (lf 1062963873886077008) (lf 5973286937) (lf 5973286937)) (lf 3162419)) (node (node (lf 10268876937) (lf 900818886352863260) (lf 10268876937) (lf 10268876937)) (node (lf 17114325179) (lf 129756533588076) (lf 17114325179) (lf 17114325179)) (lf 1925283) (lf 3424633))) (node (node (node (lf 4630618117) (lf 98966985769012) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431499) (lf 954857684640202796) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947140) (lf 12617613324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449976881)) (node (node (lf 80999653353768227677749252) (lf 954842291477118992) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477613) (lf 113256140750912) (lf 4362477613) (lf 4362477613)) (node (lf 114912791167120) (lf 15570649130) (lf 114912791167120) (lf 114912791167120)) (lf 1148555359906676926)) (node (node (lf 11879456905) (lf 9371657641756916432920) (lf 11879456905) (lf 11879456905)) (node (lf 16577355943) (lf 950373881590972452) (lf 16577355943) (lf 16577355943)) (node (lf 1826971) (lf 129756331606096) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 12550627475) (lf 112155286831132) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1099009165123027054) (lf 1663171) (lf 1663171)) (lf 16443613413) (lf 3473791))) (node (node (node (lf 1006706695) (lf 107214866972730) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511147) (lf 900818886352961588) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 101165002326036) (lf 121509793800333) (lf 121509793800333)) (lf 8389566517)) (node (node (lf 918828891447050372) (lf 810727106085814288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550840499) (lf 954875279510765644) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406084) (lf 1071984266475061296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326221)) (node (node (lf 46731190509573) (lf 83571205734424) (lf 46731190509573) (lf 46731190509573)) (node (lf 466969) (lf 1098994318696153126) (lf 466969) (lf 466969)) (lf 8389369933) (lf 3391829)) (node (node (lf 12819095695) (lf 1144026463994478620) (lf 12819095695) (lf 12819095695)) (node (lf 8412670170696942895236) (lf 7674593206973476683784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 107212584484888))) (node (node (node (lf 4899086345) (lf 139651063988288) (lf 4899086345) (lf 4899086345)) (node (lf 130304812884109) (lf 1144013269855338548) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 1044931881579446308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2089207)) (node (node (lf 13892706443) (lf 900799096754339856) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864357) (lf 950357387037261832) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777815) (lf 1098981675520393272) (lf 1777815) (lf 1777815)) (lf 3473693)) (node (node (lf 10268893331) (lf 954849988058529820) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 14966734898) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1585320401457315920) (lf 3162467)) (node (node (lf 1351717) (lf 810734800788160542) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039095304) (lf 7674701293364533772296) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16846250155) (lf 107214866432028)))) (node (node (node (node (lf 1597575) (lf 107212987432990) (lf 1597575) (lf 1597575)) (node (lf 3825606693) (lf 927828391100006430) (lf 3825606693) (lf 3825606693)) (node (lf 99740291179273090748661770) (lf 846773496364531724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1957999)) (node (node (lf 11476770955) (lf 139651063988348) (lf 11476770955) (lf 11476770955)) (node (lf 16040583339) (lf 918844280247222336) (lf 16040583339) (lf 16040583339)) (node (lf 5436448785) (lf 101166210285606) (lf 5436448785) (lf 5436448785)) (lf 1711436586065690716)) (node (node (lf 79724190736521) (lf 837753097467166744) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 950363984912433172) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564270233) (lf 130857454501998) (lf 14564270233) (lf 14564270233)) (lf 3424565)) (node (node (lf 14563877001) (lf 98962489376796) (lf 14563877001) (lf 14563877001)) (node (lf 17114325151) (lf 1728700) (lf 17114325151) (lf 17114325151)) (lf 8929278100447367282850) (lf 3539321))) (node (node (node (lf 9463472261) (lf 954870335466537012) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 7822320301741961707564) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 129751768203276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1657385143260282928)) (node (node (lf 81000834017453136196747268) (lf 711647910256951312) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288702993) (lf 1144030862041055296) (lf 3288702993) (lf 3288702993)) (node (lf 680003) (lf 9002839867066505691184) (lf 680003) (lf 680003)) (lf 3187075)) (node (node (lf 7674638247921714299016) (lf 810731504132325400) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1107986675349635222) (lf 1098994318561935396) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056395) (lf 1099008067020685420) (lf 2056395) (lf 2056395)) (lf 3342661)) (node (node (lf 1279038238836817932) (lf 8322023452) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 16376291444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547813) (lf 107212047613968))) (node (node (node (lf 11208302727) (lf 112163272884288) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 98962489475124) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 114359142055956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 134705544077493)) (node (node (lf 43432789811215) (lf 837748701971038224) (lf 43432789811215) (lf 43432789811215)) (node (lf 133603213615283) (lf 1144026463994871884) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002017000365523092) (lf 134152230699056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3457297)) (node (node (lf 117108257235091) (lf 9371864807339775852568) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 116011094638640) (lf 34638576115755) (lf 34638576115755)) (lf 14832795852) (lf 3359067)) (node (node (lf 1294488) (lf 1144027563506122780) (lf 1294488) (lf 1294488)) (node (lf 6912860231) (lf 846773496096096264) (lf 6912860231) (lf 6912860231)) (lf 128108541542600) (lf 954870333587488792))) (node (node (node (lf 110510650499207) (lf 109964249792584) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488486540) (lf 954865381221597242) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 97867541135396) (lf 1712209) (lf 1712209)) (lf 1693418338862694456)) (node (node (lf 13892837519) (lf 918813495263854608) (lf 13892837519) (lf 13892837519)) (node (lf 103916265447603) (lf 127557509906440) (lf 103916265447603) (lf 103916265447603)) (node (lf 2023623) (lf 8707746009480191049784) (lf 2023623) (lf 2023623)) (lf 3408159)) (node (node (lf 10671546515) (lf 810742494416699420) (lf 10671546515) (lf 10671546515)) (node (lf 12685099180) (lf 950373882933149752) (lf 12685099180) (lf 12685099180)) (lf 106994141370981130044981282) (lf 3342691)) (node (node (lf 125906229502117) (lf 7822257243650597011486) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147913) (lf 8781587002582412951560) (lf 128106595147913) (lf 128106595147913)) (lf 8389501035) (lf 13086752796)))) (node (node (node (node (lf 1597587) (lf 107212987695134) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 86869740879902) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 97865930522636) (lf 15772246155) (lf 15772246155)) (lf 140203773485263)) (node (node (lf 1155085) (lf 711647907975233552) (lf 1155085) (lf 1155085)) (node (lf 16040386703) (lf 109959484866624) (lf 16040386703) (lf 16040386703)) (node (lf 6510223377) (lf 846773498377797674) (lf 6510223377) (lf 6510223377)) (lf 69827243663423)) (node (node (lf 11879456911) (lf 927825091356753944) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 1071972719723921428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007691) (lf 16376103028) (lf 1007691) (lf 1007691)) (lf 3244351)) (node (node (lf 1269787) (lf 900822184887795740) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 1062965523690389572) (lf 175926223028280) (lf 175926223028280)) (lf 7315693605) (lf 3416479))) (node (node (node (lf 10000375941) (lf 102258876825635) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 954857685445673004) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 101164599672846) (lf 130305886871749) (lf 130305886871749)) (lf 16577896691)) (node (node (lf 112711552835723) (lf 7822131135164449013776) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477585) (lf 7600977402648716738632) (lf 4362477585) (lf 4362477585)) (node (lf 1728659) (lf 127555966730288) (lf 1728659) (lf 1728659)) (lf 3293443)) (node (node (lf 12013707411) (lf 837753100017549336) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 950360687585460262) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 134156257230956) (lf 1810525) (lf 1810525)) (lf 3342667)) (node (node (lf 1279072873654419468) (lf 954873077803057180) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377215173) (lf 7674476113383164837896) (lf 125908377215173) (lf 125908377215173)) (lf 16040927463) (lf 918841536031588368))) (node (node (node (lf 7305658333200028598407) (lf 116561319460928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390243469) (lf 918833286473154612) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 846768000416923684) (lf 1695823) (lf 1695823)) (lf 1103514964915290292)) (node (node (lf 9961593097067841052682) (lf 918813493921579024) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1482805) (lf 1144030862041153620) (lf 1482805) (lf 1482805)) (node (lf 679959) (lf 12617924658) (lf 679959) (lf 679959)) (lf 3227925)) (node (node (lf 117110136283269) (lf 1143997876692320280) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104749883086422042) (lf 950360688390766642) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 778271) (lf 3318163)) (node (node (lf 303139) (lf 8322285596) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 7674647250169005228040) (lf 13490512007) (lf 13490512007)) (lf 7449976939) (lf 1144021517937393688))) (node (node (node (lf 110511187435657) (lf 112163273048140) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243179) (lf 7822320309438543102010) (lf 12819243179) (lf 12819243179)) (node (lf 44535523155985) (lf 936852087592583204) (lf 44535523155985) (lf 44535523155985)) (lf 8523849851)) (node (node (lf 44531361898509) (lf 927820694518611984) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915996995733) (lf 950340894765252622) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 129754720993336) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 1237127) (lf 918828887084204060) (lf 1237127) (lf 1237127)) (node (lf 69823350956091) (lf 1098994319904112696) (lf 69823350956091) (lf 69823350956091)) (lf 1876163) (lf 3441009)) (node (node (lf 1026915284114751620) (lf 918821190502973470) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 7674485122781442850828) (lf 128106595131529) (lf 128106595131529)) (lf 8389500973) (lf 113260637044764))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087014940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 7600959365160463040542) (lf 15503515783) (lf 15503515783)) (node (lf 7969930299079227113608) (lf 846766899294666764) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 130307497500845)) (node (node (lf 900803498022609028) (lf 116561319788628) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040468647) (lf 927843784262795322) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412305) (lf 114360215797796) (lf 53331750412305) (lf 53331750412305)) (lf 17114816755)) (node (node (lf 44531361882121) (lf 9371900831738748370960) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447573) (lf 1071972719321268238) (lf 103916265447573) (lf 103916265447573)) (node (lf 794713) (lf 936856487249707076) (lf 794713) (lf 794713)) (lf 3260715)) (node (node (lf 10268893333) (lf 1144008871808172060) (lf 10268893333) (lf 10268893333)) (node (lf 12819325087) (lf 116011631607876) (lf 12819325087) (lf 12819325087)) (lf 1892515) (lf 3252619))) (node (node (node (lf 4630585349) (lf 107213927219244) (lf 4630585349) (lf 4630585349)) (node (lf 12550774955) (lf 837764095133827116) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 855787292689154060) (lf 44535388872717) (lf 44535388872717)) (lf 17114718415)) (node (node (lf 42333143965709) (lf 900799095143366672) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731369614) (lf 112158508154944) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912791199944) (lf 127555966681130) (lf 114912791199944) (lf 114912791199944)) (lf 140204578889967)) (node (node (lf 11879456909) (lf 6641539518842936737816) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 116011094540324) (lf 12819308711) (lf 12819308711)) (node (lf 1810635) (lf 1062977069367787600) (lf 1810635) (lf 1810635)) (lf 3473729)) (node (node (lf 10671579283) (lf 102262903357468) (lf 10671579283) (lf 10671579283)) (node (lf 614467) (lf 1071986467847127148) (lf 614467) (lf 614467)) (lf 16443580645) (lf 3383707))) (node (node (node (lf 13221798021) (lf 954870335869190202) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 7822257255745224917044) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960662733) (lf 846773496901402644) (lf 130306960662733) (lf 130306960662733)) (lf 8389566579)) (node (node (lf 774698310208405636) (lf 810727102059282448) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11289920815357093109794) (lf 7822347340931912024140) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 102762974726248130400632852) (lf 1044949474571059248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178765)) (node (node (lf 46732801122323) (lf 927825091357048856) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362543129) (lf 127557510152230) (lf 4362543129) (lf 4362543129)) (lf 6241820749) (lf 3359055)) (node (node (lf 10551960982613777367054) (lf 954875276826345500) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172896167502018) (lf 1044925282630533128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047) (lf 1144003925214478352))) (node (node (node (lf 13745036271621) (lf 8322048064) (lf 13745036271621) (lf 13745036271621)) (node (lf 103915460010125) (lf 9371900851529957670964) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 8707628904894762926116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114783987)) (node (node (lf 13892722831) (lf 1143993478645547024) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412517) (lf 950349690455752712) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777875) (lf 855787295641944120) (lf 1777875) (lf 1777875)) (lf 3375389)) (node (node (lf 1237015) (lf 86865713807388) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 1062965522482430002) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 12986944728738600517712) (lf 3490145)) (node (node (lf 1368227) (lf 6862999530218191224862) (lf 1368227) (lf 1368227)) (node (lf 12101460473106039095364) (lf 127555966402568) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 15906726091) (lf 98966985670684)))) (node (node (node (node (lf 1335429) (lf 139651063988252) (lf 1335429) (lf 1335429)) (node (lf 3825606695) (lf 918821191845249054) (lf 3825606695) (lf 3825606695)) (node (lf 8560262142083443753096) (lf 846770197829599244) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 130307833036972)) (node (node (lf 2885804043) (lf 139648916504672) (lf 2885804043) (lf 2885804043)) (node (lf 12819194023) (lf 9371900854828492554298) (lf 12819194023) (lf 12819194023)) (node (lf 44535388905489) (lf 846773498109362214) (lf 44535388905489) (lf 44535388905489)) (lf 16846250171)) (node (node (lf 10035389090457605750796) (lf 711652306021744664) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103915996881045) (lf 950357387842568212) (lf 103915996881045) (lf 103915996881045)) (node (lf 729113) (lf 1098992670905106512) (lf 729113) (lf 729113)) (lf 3227955)) (node (node (lf 12416393365) (lf 918833285130780700) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866527) (lf 130856045215854) (lf 140200551866527) (lf 140200551866527)) (lf 1990851) (lf 3449251))) (node (node (node (lf 2483200005) (lf 107214463828020) (lf 2483200005) (lf 2483200005)) (node (lf 12550758539) (lf 94564442964012) (lf 12550758539) (lf 12550758539)) (node (lf 100344237589254090412032012) (lf 107761535320076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449747505)) (node (node (lf 81000833945388945089052676) (lf 79171279880208) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 401453) (lf 113258019799104) (lf 401453) (lf 401453)) (node (lf 114912656949392) (lf 129753781469226) (lf 114912656949392) (lf 114912656949392)) (lf 1148553160883421374)) (node (node (lf 14026940553) (lf 774702703086764056) (lf 14026940553) (lf 14026940553)) (node (lf 855785096216887446) (lf 127557510135844) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1728715) (lf 130855843250256) (lf 1728715) (lf 1728715)) (lf 3178821)) (node (node (lf 12550627467) (lf 113254932676636) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 15972810835) (lf 1613893) (lf 1613893)) (lf 15906676933) (lf 3506559))) (node (node (node (lf 2617319431) (lf 1144021520219095098) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 918833285130879028) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 936852086518841364) (lf 130305886822541) (lf 130305886822541)) (lf 7852433461)) (node (node (lf 918828891648401540) (lf 9371756716550672252944) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170899) (lf 9371900864724097204300) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 15570698288) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162383)) (node (node (lf 46732801187861) (lf 1143997876692058136) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 14161362986) (lf 12416622745) (lf 12416622745)) (lf 6241755165) (lf 3424597)) (node (node (lf 8191210140077751713934) (lf 954876376337989660) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 1044926382142177288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266164902) (lf 878304192119652376))) (node (node (node (lf 4899151881) (lf 918844288233209928) (lf 4899151881) (lf 4899151881)) (node (lf 6936768500368374268044) (lf 900822184887844922) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 8707655926492527198244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023655)) (node (node (lf 10671480967) (lf 900799098633388048) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 950360685572194312) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728711) (lf 12617973816) (lf 1728711) (lf 1728711)) (lf 3490077)) (node (node (lf 10671562903) (lf 86867861291036) (lf 10671562903) (lf 10671562903)) (node (lf 9224227823600260169882) (lf 116011094704184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 876645) (lf 3228003)) (node (node (lf 3557138469) (lf 810734802667208734) (lf 3557138469) (lf 3557138469)) (node (lf 12101460473106039078920) (lf 7674728314962298044424) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 15772246187) (lf 4295254044)))) (node (node (node (node (lf 1204363) (lf 954852741804097566) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 954849988864278558) (lf 3288637449) (lf 3288637449)) (node (lf 13893214411) (lf 7674638245168773726220) (lf 13893214411) (lf 13893214411)) (lf 8523735147)) (node (node (lf 13624254603) (lf 6641512492847125954576) (lf 13624254603) (lf 13624254603)) (node (lf 16040419471) (lf 927851479636181056) (lf 16040419471) (lf 16040419471)) (node (lf 6510223433) (lf 855787294433984550) (lf 6510223433) (lf 6510223433)) (lf 14020088513050675347548)) (node (node (lf 9731956877) (lf 83567178907672) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 950367283447365652) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 1900732) (lf 761931) (lf 761931)) (lf 3359035)) (node (node (lf 14564139161) (lf 98964368424988) (lf 14564139161) (lf 14564139161)) (node (lf 17114325151) (lf 1827004) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 3187075))) (node (node (node (lf 10000343173) (lf 107214464090164) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 7822338316140471222316) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 134149814779916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 202317522141232)) (node (node (lf 81000834017453136398098436) (lf 7379409277394614468624) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4362477585) (lf 8322285632) (lf 4362477585) (lf 4362477585)) (node (lf 1745107) (lf 101166881374256) (lf 1745107) (lf 1745107)) (lf 3227907)) (node (node (lf 1204243) (lf 9371756720948718764056) (lf 1204243) (lf 1204243)) (node (lf 1107989974287171734) (lf 14161313828) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1663131) (lf 15839592556) (lf 1663131) (lf 1663131)) (lf 3424585)) (node (node (lf 10478164980977407000588) (lf 139646432968732) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943859833552900) (lf 16376389748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15369543845) (lf 89619861864464))) (node (node (node (lf 13355786375) (lf 113260637044800) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 98964368523316) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 15570468884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134706416615636)) (node (node (lf 43432789794823) (lf 837748703850086416) (lf 43432789794823) (lf 43432789794823)) (node (lf 12550824083) (lf 954876377143345230) (lf 12550824083) (lf 12550824083)) (node (lf 729159) (lf 846777896961245234) (lf 729159) (lf 729159)) (lf 3490065)) (node (node (lf 99516071190661) (lf 954846690329395224) (lf 99516071190661) (lf 99516071190661)) (node (lf 32439015923739) (lf 1062965522348212272) (lf 32439015923739) (lf 32439015923739)) (lf 794719) (lf 3391835)) (node (node (lf 1294480) (lf 116554675683356) (lf 1294480) (lf 1294480)) (node (lf 5302181895) (lf 7674638242969750470664) (lf 5302181895) (lf 5302181895)) (lf 128108541542600) (lf 107212585041944))) (node (node (node (lf 110511187370119) (lf 109964250021960) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 102261024358458) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 846777896021721124) (lf 44535523156041) (lf 44535523156041)) (lf 206716105588792)) (node (node (lf 1187857) (lf 918813497142902800) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 1062965519663857672) (lf 101716973740197) (lf 101716973740197)) (node (lf 1630359) (lf 107764488110136) (lf 1630359) (lf 1630359)) (lf 3473695)) (node (node (lf 1237139) (lf 837764092583575580) (lf 1237139) (lf 1237139)) (node (lf 12685050028) (lf 127557510299704) (lf 12685050028) (lf 12685050028)) (lf 1892581) (lf 3244397)) (node (node (lf 125906229436549) (lf 837756398552432670) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013061) (lf 9002947931467330224136) (lf 119311039013061) (lf 119311039013061)) (lf 68726792478797) (lf 109964249595932)))) (node (node (node (node (lf 7158066364012550996100) (lf 107212987924510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520700901422022666) (lf 1144001175227203614) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1679437) (lf 7231952416195958210572) (lf 1679437) (lf 1679437)) (lf 17114718443)) (node (node (lf 15944059559947) (lf 774698303697944592) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040583311) (lf 1144024264971190336) (lf 16040583311) (lf 16040583311)) (node (lf 114912858317001) (lf 8707655929791062081578) (lf 114912858317001) (lf 114912858317001)) (lf 14093884496544902529118)) (node (node (lf 14026940559) (lf 954846689523630104) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 1098994317488193556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 614427) (lf 114361960628286) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 2080612379) (lf 918836583665713180) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028272) (lf 1071972722945146948) (lf 175926223028272) (lf 175926223028272)) (lf 7852564549) (lf 3441021))) (node (node (node (lf 11074117765) (lf 102265520652346) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 9371900847131911159852) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 12617629710) (lf 130305886871693) (lf 130305886871693)) (lf 16443662515)) (node (node (lf 95117487743109) (lf 711647912404434960) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 918844281589432392) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1062952877964492848) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 837753101896597528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 116011094556710) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 134156391448686) (lf 6510321749) (lf 6510321749)) (lf 3391821)) (node (node (lf 1302559) (lf 109957605818396) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 6493893499862860808200) (lf 117111478853765) (lf 117111478853765)) (lf 16577798375) (lf 954852740864573456))) (node (node (node (lf 1122313) (lf 10939531328) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 9371864822732938641460) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028331806735) (lf 1044926384021225508) (lf 61028331806735) (lf 61028331806735)) (lf 134705476960436)) (node (node (lf 9731956875) (lf 927820693310537744) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 1144030862041382996) (lf 31339638579237) (lf 31339638579237)) (node (lf 778263) (lf 114361155321906) (lf 778263) (lf 778263)) (lf 3293461)) (node (node (lf 810731505810817156) (lf 1143997876692549656) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559987) (lf 116011094655026) (lf 105016045559987) (lf 105016045559987)) (lf 1827023) (lf 3375457)) (node (node (lf 319523) (lf 139646433230876) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 7674674271766769500168) (lf 15503843527) (lf 15503843527)) (lf 7315742763) (lf 89620801110044))) (node (node (node (lf 684626317392527492) (lf 112163273277516) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879669903) (lf 900822186498523194) (lf 11879669903) (lf 11879669903)) (node (lf 53331750412361) (lf 127555966631972) (lf 53331750412361) (lf 53331750412361)) (lf 8389615731)) (node (node (lf 26939175854089) (lf 927820696397660176) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702859460787) (lf 950349690858405902) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288981) (lf 134152767569976) (lf 6510288981) (lf 6510288981)) (lf 3227941)) (node (node (lf 1253401) (lf 927836086473162780) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 12348710968) (lf 69823350956063) (lf 69823350956063)) (lf 1876131) (lf 3457393)) (node (node (lf 1026919682161262724) (lf 954849988058808350) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668971721) (lf 81373255860236) (lf 128107668971721) (lf 128107668971721)) (lf 7315497005) (lf 113262784528412))))) (node (node (node (node (node (lf 1106053) (lf 10939760668) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 7822320294045380313118) (lf 3288653861) (lf 3288653861)) (node (lf 8560226109437932765320) (lf 8707601870102859120652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130307833233612)) (node (node (lf 1138699) (lf 1144030866671910996) (lf 1138699) (lf 1138699)) (node (lf 12819243151) (lf 927843786141843514) (lf 12819243151) (lf 12819243151)) (node (lf 5436465169) (lf 15570599972) (lf 5436465169) (lf 5436465169)) (lf 17114816747)) (node (node (lf 44533509398541) (lf 79173159485456) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702859493557) (lf 950349691261059092) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288921) (lf 13154877508) (lf 6510288921) (lf 6510288921)) (lf 3309867)) (node (node (lf 10268893321) (lf 837768490630152220) (lf 10268893321) (lf 10268893321)) (node (lf 17114325179) (lf 116012436914256) (lf 17114325179) (lf 17114325179)) (lf 1990891) (lf 3375481))) (node (node (node (lf 1409392645) (lf 107213927448620) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 900814488306450476) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 127555966435340) (lf 59928820162573) (lf 59928820162573)) (lf 1144045712696983758)) (node (node (lf 42334217707533) (lf 918813493921284112) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176731336846) (lf 1144026463994478656) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 941365585509941392) (lf 1062952877561839658) (lf 941365585509941392) (lf 941365585509941392)) (lf 140204578824383)) (node (node (lf 14026940557) (lf 711652308303462424) (lf 14026940557) (lf 14026940557)) (node (lf 12416508055) (lf 950363985986175012) (lf 12416508055) (lf 12416508055)) (node (lf 2056413) (lf 1071984268622544976) (lf 2056413) (lf 2056413)) (lf 3506497)) (node (node (lf 10671579275) (lf 1144016568389681180) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 1099008065611399276) (lf 1614019) (lf 1614019)) (lf 15638241477) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 102265520914490) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 837768493180338228) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 846774596413046804) (lf 130306155323533) (lf 130306155323533)) (lf 8389566565)) (node (node (lf 918813498284261508) (lf 7822230214356251344912) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289920812058490978322) (lf 927853679867445324) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134704738771093) (lf 114361021104176) (lf 134704738771093) (lf 134704738771093)) (lf 3244301)) (node (node (lf 29139004497941) (lf 954846689523925016) (lf 29139004497941) (lf 29139004497941)) (node (lf 532537) (lf 1062965521677123622) (lf 532537) (lf 532537)) (lf 8389369941) (lf 3457359)) (node (node (lf 10671546511) (lf 112156629106716) (lf 10671546511) (lf 10671546511)) (node (lf 7822338331541218279556) (lf 90169080578056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 1144021517400522768))) (node (node (node (lf 1677860873) (lf 13087244352) (lf 1677860873) (lf 1677860873)) (node (lf 130304812884133) (lf 98964368785460) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 93469494558756) (lf 131405666967695) (lf 131405666967695)) (lf 2023667)) (node (node (lf 10671480971) (lf 7527172381168909221904) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412501) (lf 950350789967396872) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 936852088934760504) (lf 1777863) (lf 1777863)) (lf 3391773)) (node (node (lf 2080579607) (lf 900806791724777500) (lf 2080579607) (lf 2080579607)) (node (lf 9224227824150620029098) (lf 1071972721737187378) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1585320401457348696) (lf 3514795)) (node (node (lf 1400995) (lf 810734798640676894) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 1062952875280138248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726059) (lf 107214463729692)))) (node (node (node (node (lf 1597573) (lf 878304192522305566) (lf 1597573) (lf 1597573)) (node (lf 3288653833) (lf 9371864810638310735902) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 8707628891700623392780) (lf 1663051) (lf 1663051)) (lf 1067481769849749676)) (node (node (lf 5033517067) (lf 139646433230915) (lf 5033517067) (lf 5033517067)) (node (lf 11476983951) (lf 102262903668794) (lf 11476983951) (lf 11476983951)) (node (lf 6510223437) (lf 1044931881713664038) (lf 6510223437) (lf 6510223437)) (lf 1711436586065756268)) (node (node (lf 10035389090457605750792) (lf 774702701744455704) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702859460773) (lf 950360686377500692) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368585) (lf 13960183888) (lf 14564368585) (lf 14564368585)) (lf 3277107)) (node (node (lf 101715094446217) (lf 927840484519739420) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564831) (lf 134154580099188) (lf 1564831) (lf 1564831)) (lf 1990819) (lf 3473785))) (node (node (node (lf 4630683653) (lf 900827139937992756) (lf 4630683653) (lf 4630683653)) (node (lf 15772115115) (lf 94566322012204) (lf 15772115115) (lf 15772115115)) (node (lf 100344827885064449117683724) (lf 114358605185036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315529777)) (node (node (lf 81000834017446539126980612) (lf 79173158928400) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 116554675683392) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 846774598292095024) (lf 1728595) (lf 1728595)) (lf 9408965512754617893054)) (node (node (lf 114910844559497) (lf 7822194189957278826520) (lf 114910844559497) (lf 114910844559497)) (node (lf 1107989974287270054) (lf 1062965521542905892) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2056403) (lf 134154378182736) (lf 2056403) (lf 2056403)) (lf 3227973)) (node (node (lf 15944730714125) (lf 116553870213148) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 15973638254) (lf 46734412161093) (lf 46734412161093)) (lf 15906676901) (lf 139651063988259))) (node (node (node (lf 2617368583) (lf 109964249595968) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577771) (lf 927840484519837748) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 1098981673104474132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329169461)) (node (node (lf 1171471) (lf 837748699823554576) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 112158508318796) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 129754184122416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293455)) (node (node (lf 83418980840614172431630340) (lf 9371846792941266337816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416614552) (lf 950357389721616432) (lf 12416614552) (lf 12416614552)) (lf 8389369885) (lf 3490133)) (node (node (lf 10671562897) (lf 113256140750876) (lf 10671562897) (lf 10671562897)) (node (lf 1630279) (lf 91268592222216) (lf 1630279) (lf 1630279)) (lf 128108541542600) (lf 89620398735384))) (node (node (node (lf 79791760533807327459983364) (lf 927851487487967304) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 918836583665762362) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 96768029491236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 206716105818200)) (node (node (lf 113810124955783) (lf 7600977371862391160848) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 116011094310920) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 104465953177656) (lf 2023635) (lf 2023635)) (lf 3522845)) (node (node (lf 10268893319) (lf 86869740339228) (lf 10268893319) (lf 10268893319)) (node (lf 103916399665325) (lf 950363987328352312) (lf 103916399665325) (lf 103916399665325)) (lf 942181) (lf 3260771)) (node (node (lf 88255274414894044026257412) (lf 837756396404949022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614661) (lf 1044949471886704648) (lf 114912455614661) (lf 114912455614661)) (lf 9224444023324234301610) (lf 10939269148)))) (node (node (node (node (lf 1597579) (lf 954870333990141982) (lf 1597579) (lf 1597579)) (node (lf 3825508361) (lf 954849990743326750) (lf 3825508361) (lf 3825508361)) (node (lf 13758980235) (lf 8707655913298387664908) (lf 13758980235) (lf 13758980235)) (lf 8523735143)) (node (node (lf 11476787339) (lf 684626312492679184) (lf 11476787339) (lf 11476787339)) (node (lf 12819161231) (lf 954873077803057216) (lf 12819161231) (lf 12819161231)) (node (lf 53331750363153) (lf 127555966648358) (lf 53331750363153) (lf 53331750363153)) (lf 1711436585663037532)) (node (node (lf 9731956873) (lf 900803493189877784) (lf 9731956873) (lf 9731956873)) (node (lf 9002857885867424759972) (lf 127557510004756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 15839232108) (lf 1007709) (lf 1007709)) (lf 3391803)) (node (node (lf 119309428007049) (lf 1144013269854748700) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356228145) (lf 1098994320306765886) (lf 35738356228145) (lf 35738356228145)) (lf 7852630117) (lf 3375485))) (node (node (node (lf 11074084997) (lf 107214464319540) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 918828888426643500) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 7674638246268285353998) (lf 114912724082885) (lf 114912724082885)) (lf 202317387923504)) (node (node (lf 95117487743115) (lf 7526983229984559317008) (lf 95117487743115) (lf 95117487743115)) (node (lf 532529) (lf 139646433230912) (lf 532529) (lf 532529)) (node (lf 1728707) (lf 855787295105073200) (lf 1728707) (lf 1728707)) (lf 3252619)) (node (node (lf 1543675923) (lf 837753097870065688) (lf 1543675923) (lf 1543675923)) (node (lf 1107989973884518550) (lf 14966620196) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2056347) (lf 15973810286) (lf 2056347) (lf 2056347)) (lf 3457353)) (node (node (lf 1279072873654468628) (lf 918844280247222300) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111747322053) (lf 5239505895649074839560) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 107212047908880))) (node (node (node (lf 11208351879) (lf 113262784528448) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884139) (lf 1144013269854847028) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854107422429315212) (lf 129752305074196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 134706416615604)) (node (node (lf 9961376916589078724614) (lf 9371783738148436525072) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308986035) (lf 113258019946574) (lf 16308986035) (lf 16308986035)) (node (lf 974937) (lf 101167015591986) (lf 974937) (lf 974937)) (lf 3522833)) (node (node (lf 117108257235077) (lf 954846692208443416) (lf 117108257235077) (lf 117108257235077)) (node (lf 67623924949035) (lf 14161412144) (lf 67623924949035) (lf 67623924949035)) (lf 778319) (lf 3490139)) (node (node (lf 10604445840) (lf 116556554731548) (lf 10604445840) (lf 10604445840)) (node (lf 13893181639) (lf 1044931879700398088) (lf 13893181639) (lf 13893181639)) (lf 15638249672) (lf 107212585271320))) (node (node (node (lf 84122371432581) (lf 927853686511222860) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709976289488437388) (lf 102262903406650) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 101166076067876) (lf 53331750412365) (lf 53331750412365)) (lf 206715971371064)) (node (node (lf 9346855575561) (lf 9371864802941729341456) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 1098994316682887176) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023575) (lf 8707800052675719594040) (lf 2023575) (lf 2023575)) (lf 3490079)) (node (node (lf 10671546503) (lf 94562295316508) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 1062965522885083192) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 3342701)) (node (node (lf 810742502000967812) (lf 837756400431480862) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107132035269) (lf 15570370568) (lf 128107132035269) (lf 128107132035269)) (lf 8389501029) (lf 112161125400604)))) (node (node (node (node (lf 1089541) (lf 1144021518340046878) (lf 1089541) (lf 1089541)) (node (lf 10994736881380184383522) (lf 810742495222071340) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 42336231399437) (lf 7674674273965792755724) (lf 42336231399437) (lf 42336231399437)) (lf 140203773452495)) (node (node (lf 42332338626571) (lf 810727101253779472) (lf 42332338626571) (lf 42332338626571)) (node (lf 855780697633505422) (lf 927853678659469376) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858316945) (lf 96768432144426) (lf 114912858316945) (lf 114912858316945)) (lf 14093884496544902398014)) (node (node (lf 9731940489) (lf 83569326391320) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 950350791846445092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007643) (lf 114362363281476) (lf 1007643) (lf 1007643)) (lf 3375425)) (node (node (lf 3959660571) (lf 927843783054671900) (lf 3959660571) (lf 3959660571)) (node (lf 1441187619047669808) (lf 14966980688) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852564517) (lf 3506557))) (node (node (node (lf 13221601413) (lf 102259078201402) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 94566322274348) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301381) (lf 15570419726) (lf 121510062301381) (lf 121510062301381)) (lf 16846315699)) (node (node (lf 112709673787525) (lf 7527046280379342618640) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879678096) (lf 9371864833728054919240) (lf 11879678096) (lf 11879678096)) (node (lf 64327135043605) (lf 1098981674983522352) (lf 64327135043605) (lf 64327135043605)) (lf 3326211)) (node (node (lf 1220629) (lf 9371783742546483036184) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 950363986120392742) (lf 4362543157) (lf 4362543157)) (lf 6510321741) (lf 3457357)) (node (node (lf 10551960965571011592206) (lf 109959484866588) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 7674485120582419595272) (lf 125908377247941) (lf 125908377247941)) (lf 15638257863) (lf 954870333050617872))) (node (node (node (lf 13745036271623) (lf 13087014976) (lf 13745036271623) (lf 13745036271623)) (node (lf 103915728511117) (lf 927840485727911988) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 91270471270436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023543)) (node (node (lf 9731956871) (lf 954842291477413904) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 139646433460320) (lf 31339638579221) (lf 31339638579221)) (node (lf 974919) (lf 129754318340146) (lf 974919) (lf 974919)) (lf 3408153)) (node (node (lf 954846693886673028) (lf 774706000279355420) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648939) (lf 950367285460631602) (lf 103916399648939) (lf 103916399648939)) (lf 2089183) (lf 3408225)) (node (node (lf 352291) (lf 139646433460252) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 101164197019656) (lf 13893165191) (lf 13893165191)) (lf 7449960491) (lf 107212987154460))) (node (node (node (lf 900799099506311300) (lf 1144026468625399884) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468651) (lf 7822338323837052616762) (lf 16040468651) (lf 16040468651)) (node (lf 5436465225) (lf 1062952877159186468) (lf 5436465225) (lf 5436465225)) (lf 8389615723)) (node (node (lf 44531361898505) (lf 9371873810140984098832) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 950350790370050062) (lf 99517816152213) (lf 99517816152213)) (node (lf 729173) (lf 127556101046334) (lf 729173) (lf 729173)) (lf 3309861)) (node (node (lf 31337759285257) (lf 954857684640038940) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216705567) (lf 14161477688) (lf 69823216705567) (lf 69823216705567)) (lf 1925351) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 86867861569566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035209) (lf 6272631652368769122316) (lf 128107132035209) (lf 128107132035209)) (lf 68726792233005) (lf 116559171977244))))))
set_option maxRecDepth 524288 in
private def p24628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6dc6ffcdbb0dbd02160b38dd081070ddc1ce40078106001c0424dfd8de21e9438f839c9bf716ec6fcc5a30ba537de30986349beb13642b34df38c3a18842c94df187221aa26f7c29106c937b60a48dc38962370a6f5c2cb06c937a634086909bcb15646f24de78f4a1d726e2c5591b8937962b3875d0f4a371637887a31b891bce2a786f29b8f14042588dc69bc7351c6f0c39b1bbf1d943b387269bbb1d746edc7a50f451bce1be86f29bb3080c19b4dd78a0e159a6eac69f0f461e9438f839a9ba71e6c3cc4dd18ab60de40d081c09b9f1e743a684c49b9b1d3c3b3879f0d211d363c6874c9b9712c427e84c51ace351a6e4c5590cf636b434f87990f361e9a6e3c4c503021d2c3cd86de8de7156433d8dad0f321e6c37987a71b8b0704271869e9b8713143a6878d0dd206da6e0c6910ace357e6af87989b7f147c34846f78ece1bda6dec377038136ee3cd86e69b7319cc6dbc7650ece1e426dac39b1b671bc46d8c7a50e3d36be0b8866b066136b633d86909b571bc46d4c7a50dc9106e20d85389b4f15441db84cc8b970d2428681828b93172c2e484f89b4b1a246d1c66b0d51368611485928dc71d9c3714d9f8e161bea6cec5a30c15087e1198608819b076c1a9823d043d032606480090199049609282be9b37168c6cbc5c10ba136462d886569b07177c6c0c08d04412fd61d1842907692fce2d2865697e3363c37d47318eb61cc25f7c13b007605725f6c5dd0c012f8e1ed801c97bb022c0594bdb874612fc1d94bd5831a05725e8c08901f202aa5e5c50f09f113262d185d08087010c2648162978316942e84bbb8bc618223bbc1ad03560072358c6b100091dd60ee82c48db716bc30446b783c218e416246118f0a1dd21e6c3a7089a0f32307c3a30b3a12fc1da44598db61e14363401f8c2211645ea81e30d6e08cc6bf8bed0746360c0fd81f9003e00f40208bbb178208dc1228bd117e22f8c5e585e7061e2f6c5fa860f0b3a12fc20e86b307691ade35b8be28e171e5438546dd874e0f3235bc1e30d6e00f41328d908d6f2eec35b8d7f17da1b745fa8777061a2f0401384bf0c220be45ed830317ba04e46ce8777061a2f0417c8bdb02721b745fa863903c218445f746b3827218e40f0872d0d662fbe38582c68d6f1ddc1868bc105f22f6c09c86dd17ea18e40f0861104a2099c5e88bf10bba022c11087030d6e1c3416347779b061dda5dfc1e3007a09940fb47778dba2fd46cc8bed0b3a0e8c0f181f903fa09441328267003e01045e88bbb17e22f040ef808b0bba10a425f8221076a1c0638087950e591b762d981e30dba365a308cbf30c222fd436ec6dd17dd184616d81e31b0607f40208bc1007a2eec00f8bf3046636645f683a3177e16745f1825104ce2f445f88611011610a41108d8f117d1b063608776977f077c5e88d8103c22f6c0ef8bbf17a136660f180450b6a07f26a1c597074600ac21483b50c9e18025f9c2db1b3118465f882db08b22f540f185db0bba2fcc5e88d811afe07dc5f6803d1776114c14a84290c212fbe22c85b31a862fbc6c5c5bb0ba11dce2b986c10ee5087e2ee821e9b0309445f14bbf85b6078c5df85770af22f8c1af82d9002a08c25dfc2db03c607fc004800b177e0b642c38230979700f45dd800908b22f540f1824517c62fc41af8bca97d718f432b46dd84ce2f8a22cc45905b6362a22cc6dd17d61b746cd8d8b1b0211626cdc1df1b3536066c58d9b06a636026c5cd8b1b33078c6c181f89b23360c0fd4d819b222f6a22cc4591b1635fc5f68d991b0236445e08bf5097e00bc5ee8bdb02720b0c3858d9d8d661b641a5814e9b3709e45e842c382720b0a387c5e70c111ae635c870e8dbb1b745fa8d998b66362c0f18d9797c60c3c0fc4d959b1e1b126c9c3a7008a16d41e44d8d874e01142da83ca9797179c11846dd979636345f746bd829e1af436e4d8d9b1636345ed81e30b5207e46c8c2f917c5363e3ca87009b1b077422c8bc11b1604e431c82c70e161acc3968d7f17da0e8c2ce802f097e0ecc1f185d717dd2fae1408bea8007078400182c688b311641868be288b301046c581e31b0607fa229c4590a4a114a6c5c25917c51b263ad86c89b131b1c6c3c7850e5d361631e82d89b03078c6c18d8103f1360e2d48bee9b030c0c5f14d7f83c601142da81fa9afb12fc49746fd8f0a1bf2016c59b005a07ba5dfc35f17c522fe362872d016605341da476d8d6e1db42b9461197760aa45df813301f222fa306c60d0aee18426bdc7a50de135e62d385ce9aef18f4180865a9aeb16a42e74d738b4a19526b8c6610cea1cde1cf878b0f1a1c8a2ecc77f0e6d175e2ec85750bad2f161038bc49adf15746ac4d6d812609340624d6b8d1a1a2c2c9440d9aa207340d3801c880f103427384069ad3144c0cc4d678ebe35963cd874a9ac7150c0da85651ac31b9c6afc79b0ebd10b6208842c9abb106423844dd89c6137434f4d5b8aba0f5c20a849d08d535661eb846e9aaf1a243554d558abe19ac34486af052a0daa31fc6890c7e0b626a9c69f0dee1d9c3d645ed833e0d621b3c5ed0a710d961b3853706c935460b981a50399353e2d285ce9a9b0cfc1cd4d4b8576124c052810c9a9318a46884d478aaa13f429e85669a8b14fc248842c9a872fcc5f8862b17a935062aa849b0a0e15aa69fc5070ac5) (q (ReplayFast.packedGroup 6 0x3a02332c6651c2d35462b08d509baf05e46e7c38f039b15840e643d987b213e269fc5070aaa060c7108d3e9b83169432a85810ba1369e2ae83d709f128be1e7849507d51e6632787988e5f0ae431a46118c221cba516c54f1c05287e3278a1e8e831d9c3a047998962153c3cc4a2b8e9e1e7a514c19d036d289e33d854f0d2124b62aa8dc08f331a440a68dce8e9728bc2a78799125a28a43a58a2b0a1e28b451387658aaa375c370c7650ec21d9c3c687910dc228823a5ce5d0e961e6c3af8a2d1b4b15547144a318a1a192472e8e4f0ced28a63cc892d0a1a0d2c518855f145e28b42aa8e290ebe1d943b0879b0ece1e343a587910dc228845138e5d145612d433a84e31c46369409f83731b4e28a430685f91a2d3976286854f1cb92886286834b00da3b7250fc54f1b851e66518855f145e153c51685051ce228ac2b3875f0f361e646d2837314421a047338a1f0d21159e2aa8566943f190c7398a1e9ce314142aa854f0c92159c3af879b0e963adc50f8e431d3a2882721c6811c9528c6721892d0a1a0d2c51886610ab23b645164e439462198451785590a9e39c427d8511145a28ac3248e430cdd39c67388a2c9ddb198433d854f0c963bb2777c6610cf6153c27f86491ddb19cc3c48ed18f361e643484e719462198451785051ce20dcc76886750cde0d047764e718a0a1984517867b0ab2153c73f8567143e1d943b387910cea19bc19c8649059628ac25a8e709ddb287c32186491ce628aa738c6430c9228ac0ac8e709dd7156c0b381c09dd315240a48e029d8b11f47624ee78eca1d9c3938ee5868e0e82771c4950c6937160f18dc49dc304fc70846f186f236d426c86f09dbf127c22747358f1a1cd2395c7691c061bbe39586ee9dbb3b340c14e5b8ab21a0c72d47a38f4a15643d1869e8e1b1e143864edb8a861a0c0cf837f1bcb379426c84d71aa53b6674b8e289be3157c3358df09daf1414341837f1bc938562b083d7094238526d1c5610726368a76ac10d0432042a6acc5611ab13b4e05f801c9ab303cc6ac44c38962130a768c5430ab2390e721878a9b8f15240a48dc69cb3156c72c4ecf8e3e0e82378c55b073e1c7c39187a50f1a1bc43c581c11d9b138c33a4ecb9b761c82764c2b70ef218d2763c2b7068e0e7a762c3d107d539ee2a68e7a8ef718dc3c5878d0ef53ade2a48eb69d870ebc1f24ebb862e3aec18c4dc3829a370a749c78d0f1619d2736c37d0cc20d1c2ad81670a1a3a4c73646bb800a1d6c35d4e9d870e3a72712c55b1c493b062d185929d7f0d1c7534dbd8ab6197c2718dbd06613af603381828dcf1d7c3cd86e703713aee02081fa9d7305c427c4eb78962053432684c49d371e2c3c68e9a8e9f1d9c3a746d78e561b5a3a2c7a50e893ad601980c49d67147c28b81b69d630b9c0db4eaf896213fc0a6864d0a921312265c4b509953ab6052847b02193aae25a8da69d53142403583d109020faa750c55506763a82753c2b707413a962aa8e3b1bbe35323bec77f0ef93a8e2aa83471d4338ec74fc2b71d293a761658e8e9d371c8c1d04e99870a05e40d48e278ac2389c0e64e3f8a0238fa74bc7650ece1e4433a4e958eca1d9c39383a09d271e943c386749d2305240db4db58ab636d2747c34d1b5d133e25a84ce9d1b36b4339832f865e1e626d9c37902ce0e6c6d98dd09d17374c3904e2f8a9e051c7178e899bfe0602743c387035235547404d538ab2354a742ce4f0ce537562ac8dd49ce705647394e838cf639fa72ec4b102923972740c56102f206a40e64e7f8c96392a034c06907d539f60cf8e2e9cf702940da4e798abe369273bc4150a7139d629a84569ce339c418d4e73896a0d34288831f1ce335fc268431d863e0c8c18e4db98a0a351c3268db89cdf05c41a6832d066213a403882010332055400e4e398aaa150433d8e389cdb1bc43d181c10a3e1a7a735c14d0a9219346e1432f8f361e22196c32d09ee0cba734c6ed0ece1e7a733c6811ccb192c3484e639c6219ba6a9cd5303813986293852906d1397e2588e5d8c9213126d2c3871b49396e330837b1ba939660e08db3073d395e2ac866106f61a0c15d869f1b6336c41ce4e55827e06da729c5111c2539463c4866e9c9f35943c4407180ee01c400e4e4d8c9a19ca6e4c6611b91392e2aa85050a82370238bc79b0e2d392630e86689c8f376c3c346698cca19a42c94e458c8619ca721c78d0ec2159a394c72b0e511d1e3bf87469a8b351428e81b89c830aec1d04e3f8292060271ec64b0ce538ee28285430acd38e634f8ddd0acd133e0ac84ce9c6f142433a45638a0612542b14e3581c6356a719c5c10ba538c626f83ea9c5f051c0db4dc58b5207e26d4c19d0cf60dfc0db8da91b8938b628184970ac938ae0728d5a9c53150c6eb4e2781c207626fac71f0e4e1e943b386f10eca37d40e04e259bae059c3b481c10df31cac37c4e238a86141c6eb81811c431d8470fc78d0dc138762fc8d3a9c371c7c39387a50ece1bc43b281c10a32159a6dacdb5038136c66d887a29bcf379c3784e198d0e1a142c94e1789721a143204e1581c611aa709c4b50aa2133a673cce705d231ea708c4b5099d132e1db84ca9c1f15042aa871f0eba1e5c1ce85690c5e1a4a706c5a30c11382e04d81b89c1312d42654e078ece1d92702c5e31b39380e0cf81b69c03) (ReplayFast.packedGroup 6 0x1d06208861908621d0434e4fd58c7a3f4e2d586569fa3195c2d884cc8833149c294836a82ef35440bb81cd081a14d41ef846a82ef13d40bb846b083200727e7c46f08da13d429a81cc9d57143c7554e459c8a13427e6c03b007e13327e5c6690d593f2606e80df00393f1e70c8e498d523924355477f8c9e1dfa784c53d1e113b5e0d28ed6978b059c5e24fc58ebe3692744c1470a863a2473e4fc388ce12a2742c4ff1d0939ae27f8e6a9f8308941b24fbf8a661aaa7dec6190d453c0e0bb8f029f7317e47dc4fbb814a15340dc4fb98d021a4a7dbc64b1c853ed63a9879e9f6717fc3494fb18c9619245304fab9f563ecc7d88c9a9f6708d41208c0c9f6308ec6094fab98d23eac6314faf846a090c6534fad847a32f27d5c23718093e962828fa49f53145c2b34fa79bba15927d2c4ff0a1a25527d1c5bf0b7a13e232dc5b30cb53e8632688ca9f3f36dc2b24f9d8a1a1cf470f867509c606027cdc22506d53e660cf854f03713e5e24d85689f2b14147ae4a298a8628a27c2c5431f0a1daa5e2c14717893e4e0cf81b89acf359c7574f9181e6356a7c7c6490ce53e362a48f851a8d3e2e33d875f1ba61dce324869080bf00f406240058ee6017c00247578eae1cb236dc5e70db53e2609884509f0f35846d24f858ebe36ec5144ebd86963af27c1c3ab0a713e063248e4a9eff16cc32a4f7d80d6043a7bdc53d0ac93de633086729eef178c2c94d3f80ce0d2c69f4f758eaa1cc41d84f738cc219ba7b8cd8907611476069851d08c53dbe117836a9edb361c1d84f6b8bf225ea30fc2151969186e30f861b0b253da62d683c89ecf1d142304f65833a07021f0c3e109f13d8e32c8d1a8e831d043d64d4f8b4a353c7b0c5810cad3d7e5148f5d9ac2159a7adce070acd3d6604880c49eaf1a243574f5587ae11a277dcdbb1ba63bea7a9c51b086138a639e87351c513d463cf8e070ad13d3e208871c9e9b14f427e8489075e3c1a784cf0909893d2e0e680e781ce03b400e4f4980d6398a320c2d70c813d1e27384f503313d162da86dc8a3b14740df4f439bb61d1433d86190d3a137c2324f41875a190c7044f3f89e611c279ec6130d393cee01f83c88a17142c32184d3075a0fb279cc66b07261aba79bc73f0dd53cd633d8f338cc23caa3a3c5f9014a30ca37ac7470de93cc633d869c9e5f0d0c0c08f2d89c619ca795c6190d393a16757864d1d093ca633382cf0c813c9e28d869c9e4b147c34f4e5d8f4e374c7274dcd8cf6153c3248dcd1cb93c8e3a384629e4319ec78fc6610d393c760d481cc9deb05d477a4f1b897e19ba78cc6831e2f198434f4ee18c863b8278ac3d708d53c4e20b84509c73198471c4f1187a211826b1c17b1ac53c3e6b384c09e1b150c2b3819d0eba35ec0df4f0b9bba159a784cd650ebe159a783c4c31aca3c163af85649e0705cc00e4f018cc23bfe33d869e9dfb14d42384efb9d661a4277cc5f90c653bde3ce86909deb0b3409e465d8b620f2232cc65d0af21962779c3d11de310442304edd8a3a118276cc5651ace131276bc17302793b3635d87549d6f367c1634e818b4e0f22739c50f1c2139c670f873d0a1a3b3471f4e4f8a9e37a2714ce290cdd38ee2fc86309c471cf47118677075a190c2694e2d9b6e15aa714c4df07c9388e39a873d07ca137c33a4e1b8a1a15aa6fac41108bd37b62a18e289b970b2c196442b8856146c349497792ee02ba6e1c0e11c2d25de35a86c68e971d2c4bb4da9827e384a6c0c0350072133202ac17b00aa13e26b1c175003922fe1d188be9aab15246e14bf58a9e36a25e2c5551c451e962aa8e1a8f3715246f647958aaa37d2359c2e10d6510362b0840c8f1b15546b1478b83423b5a3c2c2b719991dfe29e8dca8ee30e0c6aa476f8aaa38b23b5c5551c751d9e0ee8d808eb716645fa4759841e2f12161c1e1058500b60ed802c8387156c0e1456b8aaa15aa163c1e1058d0b160f082c485930784164422183be088210ec1df0439088e0ef822287630e8c1d843b387460eca1dac3a3076907be0ed81ee88c3155c23044c589621312260c4b1098115a62aa85688d3f156434f41bf8ab606fa0e2c55b03891a862ac86a08d3b156434e44658aae119222fc55708bd118e2ab84628ea71d9c3a946d58ece1b52376c7670dd91ce63b387388d6b1e1435a46c38f0a1b0a39fc77f0e7d1b4e3bf86d28e7b1e343c547138f1a1c4a35fc79b0d7d1cee3cd873c8e3b1e9439d47158f4a1c52209c71d08251cce38e87328d9f1d6c36747578f2a1d5a358c7950d611b363ca86cc8ae71dbc2b947578ed615ca3aac7710ae514863ac85208ea71d5c290473b8ea6148235fc7550a41104e39d8412800b1afc00246b58d6a00122b1c5550ac507062ad81c09c53141c2b2c5550ac9132e287855109951a8e2ac86a28c1f00bc3074d8383be360a6bbc5b31aed36160f48d849aaf157c6ab4d5d8aba357231fc1e90c7d07fe0f181fe83fb078c0fe43c5874e0f121e5c3a70795190625c8640827b12ec09e41f983c607e20fdc1e303f507de0f181f689a712d426944cd896a1332268c4b509a10f1e1d383c687930e9c1e4446b8aba11aa1f0c3a907c108c60f3823088db157423644698aba11a2237c55d08dd11c62ae84708d5f157c35746ab8abe1aaa16cc1e905b11aa62af86a88d5b157c3564e17870a))) (q (ReplayFast.packedGroup 6 0x396a218c493014e1d0c218442d88f610b2875c37d1e012f8e1d48be2a1af374c3474f418c96435a3a1c10d0dae1d0a33bc73d0e6a19dc7a083e4a1d319ac1c886ae9cb339643c444318926029c2fe8430a1cf19ac1c886aca1cb19ec3408a78943f0c7c2d58a1ea1c712846b750e1a1c229d41be8a90a1c30de41bf8ab6a1bf15f42c78656a1bb00f48554f618aea3d826d9c3491b65436e2bd858d0cad43062ba90c0a1b315ec2c185cea1af192453250d582e20cd2869c335065a199c16c4f45808a3d12868c309219f01040fe50cd87fe175a865c13b05b110d62f38230885f10bc28a84349c8f391c71b4e8187ee3a0272fc4ff1cbd17962d685e50c0d43262d781fca18f18947ab50c58bce181a861c5a51ec21742860c57f0c0d42fe27484eb066142f60698460a16342c47e950bb80a201f285cc2690c1942de12e860c82eb0cb419a817505b142d61008334a16719ac35650b18af2161c3034ac389fe1424561509f8c96427a857c4771fc507fe2d781fea15b03946b7422b84560daa855c5b303f942a61ef8470a14f089415250a58a6a11aa851cd5f1bd1426e84d87969e330dfc78c50a18bfe029c218509f8a0a159c3b0873d1c3e3cba787c489075e3c3c2b2509d88da11c41eb84aca137376c780509989223f8a84bc1e306290cbe1978670a12b0e6c6da87210a3e39666e98e649ae30df472c84d91ae11bc60d086f0a1273a2c1d04eeb9af6376c7755091855e0e82847c6931ea7145c7a9508d85b20cda72cc66106fa0e7c72c871f0a3e1e8a845c64b0bf21a3a775c37d1e2e147c77550898706372a843c50d069219d2842d0850c961924528508594aa19345585083846215dc0ff5081875212dc27c507b8a7e158a829c0b7017a0072168c4c90b46414a06fc0df040241ea0b5c2d1027b05ac09e507f82de016a83ec1e903ca0cca83dc3db00b5393627f8e4c91f7124c247847911f51ffe3ff8801003915ce35c85728ce319c426b86769e2b03942508f148b0b16140f281e70b16189c1504fb98a963ee275ec50d1d79182e2f3860a840b079410250118906404283cc5a51b151dd617087749db314f476c4fad846a3eb2209c3a508251bce0ce86f2a0ef16ec26440cb8126032a83ac03703ed1d6e015875a9e0f13f429e8f068ccb1a0c1bd8f1685a70b4c332506b85820d6c10d827305f209c23ccc4ff0f313e360a68f8c9bcb19ec1be8de48e330d6438c87170dee1e9c83550738ac612543b1877d0c6d2f2e25a8bca9d1b19847464a1f863e0c5431e86548f33287c28f8798a0e3104480a4d25874e0ea42c1857b0a1e3492836d06d1066192441b506f8b0615ec2e8506d8c9a192c4424d278bf217ec410474188f21d02692c5d1080531ae3248d3898bb128c6354bd7874e16342bd8511099a38240ac8656979b3494662862b1a4d1d665eb875918ba08545e6506b83423ae61bf869f8d3e323e27181c090ef157c25b83a910df19ac75c486d90da11dc244886e90db21dc23e886c98d70e9c1d4807b0a2610125ebcbd718d6082c64746e78a7a1b9c7bd50699bda358473e506782f20cd2305c24f0c1541961a48fd69df3124c77c479b8a021e6a34bc2b30c651a3e34785170d2d18ce2fd86329c4b145c28f8e24879b00fc2d683cc8bdf17bc2c94d9f9b3e0b227fdc03d1ff5418e2d49061807a07ea82fc11f03a9417674a8d46a0b718e41644eb78c723ada82cc5a920af00dc0fd50558ba6414e2bf860a85f70bec198504584824112828c303066140f62cf903ca05f40bc14f504f844e0072826c3ff00fd412e6ca8d82840b160c102801ca0931bf438681ef0ade0b1a821c6fb0c7204e48214bf197e207ba823c63902720b1a822c63902723ade2cf8eb6a0871c2c16350418bba088281fc63902723ade75b81eea07b00a40f7503b87c6129281cc503152d40de2a0878aa06b18e438682c6858b0d4c1625033811a0882818c0f503a940be2e38626a05b177c110502b81ea031a814c17d03a5409e029801ca04b178c31350238c06164a810c5690ad6145426a8460a03f14142b54f7b89fa3dea80ec6e70ad1406e5f88220a0330fe46c950178116088280ac3d108fa1182809c0f31c2d3f6e01981131fb52aee2478abaa02311e423f8abc9577120c24a8abaa01f178c303500d87f6169c01c83caa017140c23e8564a013140c2b54de789aa13842b28de7038138a62848e289bc3150c6f08566a00f304c634824719791dd631c8774a00b00e42d383fb0791400e2f385af04aa182a065c253007a032a800c77d0ec53ffe1f185ce9fe3330464182411855340663e8c27048232ea040c0350101328e6518d01181a08f46024d01847e3fc2651cc2918fe08ec6534c259a02328c11f8c249ffb00dc7fdc5af03f521ce4398495091e21b2439c87308fe220276cc4fd1db13fe61a98ca89fef1b5c3b44ff5814a04427f9c5b303f13fc61238c629fdf00f40fb4fed833e3552782cdbb1e093fae1728c58991331bc604824519113e7e7cf86749d2f141474b85669fd33e1c73e4e898a0e3a227f3c5af03f100ee01d8162837700340078668836706cc28c81ba9fcb14142b34fe38a7e15927f0c53f091e15927efc0ef01d200727eec03f1fb702440634d458ebe1cec6dd85431a893f660208045099938b628284951c5a19d27ebc50d0301) (q (ReplayFast.packedGroup 6 0xb1a8ddc009044e07ea8dcc1790d5644ee29b81cc9e270e5431280f31f9d2f8e03d85130aa20edc75584a3227610140a98be301723c4a5f6c23d17d946de8db82e905c6335a8dbcc4b05ba31228dacc8318a20b8c66d51b3a18213228d8c75d235f186423151ad8a7a14fc2a189c4a35715342a78ace9f3f14147cf41fd9b3207f42d48408a353141478651a78a2a46967fb810ca347432413981f6a34335845164db78a0a158c6db866ea33f00dc8cec5a903f94656666862d1a513c162a580a51e0a3e62867c313219d01f60c8807c9e4f12148c847519d5e05343a886ef0365172679385c8899f144426740478a1e011a2f5c5eb0461463e66c8c8105ba33aa8c2d01f210737743324dfd8eba1da438a872906b20e6c16091848f4719ec1be819d1bfa0e7427187a288c71d146ed84629fa314341a4867285b314442a88fd11c25005617c825106be161c16c80152105401e18590aa9e9f02240574f279e4e401c1208c289e4f091c1218c128b9331fc8c7900687c317241f045158a7e12442b4445f8ef21e043a28e070ad215ac28a84d508bd31662ab853f1e9d147662c8cfd05d2322a231c46508c6137c79341bf890a14743ae9195037d161e005800906be0944118858705b122fe2cc8429117d466e07a917909322a628ccc2bb1d2a3e5a18ac315063142a62a185668a1704fc0bf850a81e303c4854441388261c228cbc61914f114763a28d7b0a393df615a8f7c837f15a42b58515037d46462a08568838b0df4069c485038a1d7406951758a82459a561c1ab22e9190633386408bcb1414561443b88761792711c5091c453d262848f489e5f143479748bf805622fa6f2c5411bc93cfe79f86aca147150485191049e7b0f3c26f8f3d08e142f62a091689d7306846ed8d7b0d063ae237ac37d0c32323a069c0d3090a46442b585190a2a13540e186f5217906fe26c81bea32b14642b441bf81a606fc23151818ad2351c8c0519386760e828c8c4850ad207143ae4fa98c4611c2319c4830c653b4676887208f471e8c38f4c8f9af6376c35086a30a3e323a3d2c37d0e3e1c9c3d28ddb1c0e3ea426e518f848a301261bc67b0d252fee5fd8103186d4636312916ea31708b404c51599ab60a2c8ae50a9882a42a276ec49522b107163a28d7b01a607140e184e11db946262839104a30f1504733518586720cc26fbc2b91bed460e3248f7ea303120c47c517f882e02627c1c4b71f053dfe1a38670862b3dfc18a517d893615aa8bdc8d9090a2a528bcc495093623628bbc49708fa23726d6c5411b5945d616a813ca2e719e46f8509783d2425a8b8c0751ad145be072916d893e11b620a846ca0cb059c832516b8d02150488291699abe1a4a8b3c6811cef17ec3494e3d867e38f22aec55d1ced45961e084cc88d314148a084950ec21c44711443d888e10f4234516389e6016a28ec0d30a3945861a58e968a3b14742708464a2bf01ac1f5515d882a12747aa515b8716392283fc20120fd45662418a949acf359c6a35157868219d28aacfa30ba13d7e2a18f5ea2a718644d64dd9870637628a8cfcd0e9513160a484c4a29f3844269850f1b251b762d686dca29b0d2c1a08930a2970d2c48a51498b760a828a3cf9d0e454516158839ca2871e541ce5141892a15aa853c13f1c051976266865d1c213a4e1c190a69b6b0e6c6da8e930e4544fe1bc837d134d44f63948ec6a2430df4890839a82d705440b551218a0a448289dc51302ae011a72ace551c21448638f87271bb6381c890513983d2079419b4d71856e35c289bc795073544d60ce8db49f9b0b2c7e64737856e1cda899c3471cb544c615b863481bf01cc0bd80de86cb07a40f383649eaf17643b147498c86384c09f8a288df30af43a541bf8e921be40df4def870e0b2c7ab8def066d44be895911f1e6e3d4a895c54f225544b65108a98a25717fc88f8e690d2544a62938df0a24f190c2684f879f0e3e62892c6491c853ca63288f2880a3014400e4f8f89fe3e3a2b9c573058d448e1be88f59b621992476c90311da0ebc47a51219f523c5a0b5c1ab02d53b2e765911f8a9a02a40dc4de186f2378288ec5371be111660a78459015d446e2a391198c9237a288bc2c30d7b04e435e5115871643de1b790f6a227194c1df84d2a1af105424f84548e2304fc7ce456fa1ae1d7a164c2c90ade07ba35ec6bd0e21441e05181b89f9b0e0c7e64fd985620e827e6c36f1f81011e1de8d811f9a3f640234dfd9bfa0702847c5f90a9e029424981b90dd61bbc39f87a1211d3bae6f990e89c4b14141be866102ce3bac712875d220e354a888c5052209397e2a38e5ea21f3664229510d8182114a39bc7370ce1442e3ce91098e7a43b2883c5190acd44162a08566a2070cfc87682b71d354256325833f07361c8c39e8f2d212a14646da4f2d89b23cb2319c2b10c6544063d08e4e9d27138c7494d91899a364470850ff82ce06fa215c54b085543f673481b8a1f736ec3908e40a1f30cfc330837d1a9a3a4c3914d5589fe19346aa4e019c02419287bc225083135560ce8d54a1eb0d1c74b439f856a0e7a778c4771de143b61a08670a18f0e1c8634545875e13fc2a284c09f6343b47d88a6687b319b41ec50f38cd643c61c38f568de30adc1a386f0878b16b41e250ef8a963eca876c2db1f62193456c4743867e) (ReplayFast.packedGroup 6 0x463c43586610d0614142b2875d1bb63caa8edc5050ffa0ea42af848323b6463c2b2876102f219ac3f981cf23ba1f44427834b1ce22f2c42d51dd8ffa120c282856b0ec21cf470f8a21039e1f428edc4b70752074c437851110b6449443351b9872646e2728c6911ba639428ecc7fd090e21ac34186191e3e1eb4703901f10bd463e2a187f2a2770e4c6d1817922753c3e27e8f0e918f231c8c74ea78d02153c7cc8a2d0d26009c04580af110336548204857868a3a9a3fec8810ffa3a8c42b51d78a2213327c1c56103523e0a784c5051e11472628891c8a3ab15840bc90809d8b140c76250698a8641a2717c50d068638ba8e9c24920ad474607c8c3c80cb126c03251cf9c0e464272ecf010c923972767cddd1fc9316e5e1820f18b5383e24186191c1d391e15d8619090e118c76746a38cc20d2472386a2a39b19848b0511d872605e488e8e26a397356c84e4a3f875a3eb24c1ca3f130546061a38cb4947f28fc751874a9ac3460428a41b3814a14546b081b2a393056426851c7856a464a8d2ce3122ad3ed609f8f5e9e4706841bc85430f2b1e547634a319f6a3ee247ac37b11e91de61a48a308e833cd420886190e821de43d580f91e4536ae1c990b28ba7169c2e941c1833a28a46d581c0a30335847dd515587fe12b21b3c36706d93fce1878ff29bff37fc71f4161806a0582717c19d02ce38ba2e9c3f70ba50ca619484f8a28b0f8c2eb51178a223822877c12101912f6e0178bdaa19f08cc6bf4f3b87c6110c79d505b8272416a7c7c0391ed13dfe1858fe69bc310a425f895095a7010418681f695a308cc3064a5d846603221f0c20107c1283e073840c8ecb1d94568495383522a0a3b2cad3154e272c3b28a5d141d23de6bf84d08ecb272c6f088f7039e1d944a94de1954e2afe15a8f5a8ecb05e44e585430eca2afc55389cb068e1dac3b08e71159a143c0be8aa713961dac3b487290ec21cf41a3839b06ee3e74338813f0c86389c2948e1095070ddc7ba479387421ca43c98f7e94bb29748508a8315a12976850819d0a9e1364271834715a21dac7c28de10eba1d7c3b08d7b1b761cf40dc8e3d004e29726dec7291c812a0e0ce854f0ed61d7c6dd81b90ec21cf43ae8d7b1f0a37441a3802714ba192c3384a5d9506254c0b88a5d069a0b2c6de8cd71f1e445a850c17d203b06f40e94c8f86fa323a032c543033e028c80e400580ca001284fc1d903aa05b478e4d4986fa35227fbc4112141383e7078f7a9f673fdc7be4f178a9e3eca261c54301460abc78b41498292130a784c6491e11406e0b3819d06fa354a7f1c11d03993f3e88f851f21dd3bde2a78147213d13162a484c48e9b1d3428f8ef69f7f03cc3098fce9e7f3efc79f4faf82b6011a0dac549029206d27d6c54d014a10b26f2c19d1bc93e860b683891e393d960aa81989dff06741be81b90dca35ec6ed8f6509c63bfa7adcee70ed53c5e8d285688107033c07c808303993be629a852909460ee405f84509cef16a48aa4e5f8b66433a196c1e903ca0cb271cc1a90d120e341b546a38cc21a8a6fec3470cc23e7a6e4c5a30c0d18261db8dc908a2178c13586089b9315441db844e9b630e5407986af0a6614dc23884f50399357e2a386491b91352633d8db11e2d344e7d5826d0e95342625484cb095533560148c758bba022c0598c619b2a0882326c64d18c131c60f481e706d9318663089ec8c9b192c3268a1698c736240594c618c9227a2437c55f10dd28ae2ee901b1901241611f8c60920324043de49038c92192c4f449018c923e8247cc37319d923c66898d491a1123a64748faf1f5a326a474cc6918fe08e463148df8c92393c5158e5e91a333b464182091931231e46382e105d631c2463cc7505ca3352115c01d0eee08aa460c195031213e245dc25920e91de630c84870cf63be43bc87451bb637d426f869c8f7f153c73b47bd89ba237a38ccd5f1fc5188634181a106fe1c622f6c6810bd918762828e3889af135c7ad44dd8c3a1374482461d9202240c2a08e7911a21a04335839111f22304474875f0ed2374c3948fb911e237f445d861d1cce231a30ec7bf0f7a187419c8ea68c3b05e41c8866b228a0cc419a861d0c420b3c166820105220a148df85929bfb1d746bd81a106f237440b28dfca28b0e4433586af02f246e4198833501da0b34101828f050646fc70c48e98ad2158c8c0848f11d218948ae88f091f324042a091750f3e1e84703872911f245141bc88ba9e4b192c8814d71868e35c2789c273061a09c247cc569230211cc78948ab86763a9a26ec9011206150426e8f0b11a1137648089030a8223e426e88aa91f30df445d8e172026033c47c91810c32120c707c4630eb9137633d8e0f1af6376c35084dd0c323d9447c901311753c2e2828f0b0cc91e9638f87a50f2a376c26b8f24a38b19841a48dd4a3870d2472d51c18d761c1a6c0ce070ed519766c0865ca37f07cc3028271017702ec061801c9eeb05e47134c5988ee3f8c62c875c9b3f0e8c7ba45718ada15c46cf81ee8bdf12dc25c852d0a5e17ba819c5dd20650b2638186fd0e1a0b226bcc2ef005933661fd8d78990308f401640118022002403f4c4784aa4162620cc47188232041738c70988f336462382e5189d336617782e319b135b609080331ad9053e09c814ea37b0ff42eb42c78c72)))) (q (q (ReplayFast.packedGroup 6 0x154c422850f0e2213422a9c083010a21043e685050692130c2b387611c3e1d7c6dd87eb1c7e05943f587cd071e389c0cd886c8a77141404283490986159c3b0873d0ac20ea47e88f2d0cbe05e45e588451b8e1faa261c5430fd511f63e6884308fa1b8480441c78cfa020c0428841068e020c04287eb0ed61d8439e8671010602143f5876b0ec21cf40b685050ac219d432f90810a222114324884a810714143fe8e790106071c433886b0a8219ec261918f10a611dc85781cf0ebe39fc3db873b105a3fdc8a844c390ce06a4541861c838f39e404181c7101a130c406876b0ed21ca43ed834912a60e6a261c76b0ec21cf43af8dd31b76224c282856102da14448c7908110fe197c7e78e3d10523f3441c41c78106071c28784c3231e073c37344dd856a3ab2261c3a7075207644078e16838f020c3fe8dc3038e076428287fd090a15ac3ae8745097a003c00b918f018e129c1c28e171a3a30bc06784630d36130c05280a310fa207473f8fcd1061130e3fa90710ff1071e0d487b30f721dac3ae87450712427c06790710f76463c7ba4083838e020c7c186790986216c7c0886689871ff42618809110a1dac3af8d651ba63abc40f882689871ff47c088011cfe20cc70b8dc309ba3f3406784850986208a0e3c0831f0619e473c88930dda392a041c1c70a7639e40d487fd0aa6107404187c70f86202427581a90bc91f0e275853b03521f0c44285e58bca0e242898e268f871dac3af8dd31aca06a47578827106e0e2487b8e27039e1f0c0e648378c92289a413d06d144e20da3e3c7fd035239e429d8553083a020c42d88670f5f19ec7c041c78aa614ec73c81a90ffa10740e380830f5e216c43387c7109d1ebe2f287af10e920861a690888f8f3e2c80545e58cf6392c2f287af88fa37f2041c86b0f5e221c44986ed101a209c0b68083039e1f1a0e3c821083a14ec73c81a90ffa071c251861910d61ebc44388930dda20343e3882702da020a413c86b110e224c40687790fb5071e1d483a7080a100c29d85050ace1d8439e8dc3071216342bd86550ac2427c0ec81c70322062c840865f0cde41b487b82cb20b20c6a410ce790a761ff42c485830c4e16342bd86551a7a1bb48368ecf1e42219c404881f9c2e370c7e687c3819e1f0a2f2c5e510e12076411918f10411f0e41387c3090a130a407c11d022e1012373c4a90fae076233fc67b1c9519f63fe881b09061414042880f1cf2207c40e85411f4e3cd2260c07b1ad1020e27e84850ad21da4394875f1ba635943ae874509823b64348868f005e147c28d867f0cfa16643738083202a11841e98d9e90e712c427e8c5890db150c74847d78a260e9c1d4886c8fab1a0c79947d38c92220a376c8870c92224a2f2c64910e9155e3248e50810b179469f87fd096e0ea42ab86ed090602143e5851310de46144064085801e006c3fe8d3f0bca155c37680170026120c28283a90ad646143ae875f101a35ec6e9855f0cd602143ef817917961ffc29e8bd68ddb1dac3af8dbb0dda449477485431e161f5a376c5431e1612dc1d486ed0fa6476c44347d38ed61da439486ed10ae1f4a376c543033e1dac3af8dbb036e04fc78583a70a1e133426885270c86390c43945579a7e179437687fd100a067c43b88830a1e3494251887b082215342ab8f2b0faa36cc684881a8aaf34fc3fe85570b12160c31388910d06199430c87a7175a1afa43bc805033e155c258854910ee2244341866523861e9c3ea86bf18ba104443d4877900a21dc2898e710fa921de73888770fa91bb62f28d3f10f21bb463587c09ce30d247384c6b900a0aec63588f50faa47744484d098cd64752635c34921f63ba2376c879100a21e4376888290db41bc20146ed90f217943fe800f002e1f0444484870dda190c2658d0910f6031c0528c2e8ddb067c727886d0f3e04fc3768eab1f7621ea43cc5e51a7e21e463585430ed61d7c6dd8e03027e374c76191d9957e1ef2761c19f074e143c75584d10c86393c3e18fbb10f931ae28288010f6645f43af8dd310123ee42a08de90c86132c3fc48799a7e17943fe853d10f2120c2b4875f1ba62f5e88c880890f314f43b58f0b224a1d7c6dd8ee90faf12dc1d4889323b61f5a439cdf1112521b62a78a2d0dde1e846f4482f89063dec3b087350a060f4476145e58b1a15ec69f882f0caa43642f2888918d6220a2f2c58d0af634fc417865521b20e9c2f288851a4234e425f906d18aa3454182834719f117963fe8d3f105e120c2f290d9074e0eac34085410aca1d743af8ddb1ba619947dc8de90d26459c32485f11046221c43c8d29095603048948456905f43641d3886d10e615448c78bd723b21f5468a834923c220bc67c8307060a134a8ecc54f0ed6390c3af86431b76429c2694bd7a3be1f5a439d0d9094a21cc694486da1b22f5c2a8880510da12946944bd7a3b22f5c3e551d9a1b247628f0d0d905b6192c86d8d38a3bf0d24444846910e920be1a4883508d220ba8ecc3490ffa20143fa847d1a5211a42a884a49ce33ba473886e894631a042ab84111461463e2a88bd69e5712dc1d4851110dd34fe79587b723b2217c3fe8f2b0f6e12148c791df0fa20d2c69f84e31d2d477e79587b70ffa217c2828485231e15943b087351d52213c8eec4b70752476e289886e9e57217c3fe91db0906) (q (ReplayFast.packedGroup 6 0x1c3416d830d0d6e2c72186c4b9096a35ca0a7c08b046e40b4381870d05b60b0a031c0610b6e2d3404585a903be0c3411981fb008221fc01583a305b62ba45a88b53161605fc17c84bf169e04e4359814f10521b6403186b090ff139427885a9046607ec0208199075a026c29684b50a46222425f887f05f22db4441891d014602a43de8f8912a121fe27884ef10fe0cca444c5a903f601045718b0f16220be443f8211161121fe27784f111110c3603085b7075a16a427784f1061a2d540fd804110fe24bc25f8ae3161e0844584828106620be4588492f89ca13c40cc84b509da24bc5ff8aed00da019c51987bd026210125ffc4e509e2066425a834b125d21fe27284f1033212d45a88b0b10fe35f25aac26704ba2d4a186c0610b6e303c1868ae904b22bba186c5b700c2303c04d8523075a14b422b84b509e213941868199183a2ffc5a88b5510fe37825ffc09b0a460eb42968457096a09645c58de102fe2db2186c30d05fe2e2c2ce802b169a022c21485dd16ba18e45ff870320812ffe1d185a9169a077c5ff4c1d961609645884c0f8b52078c27884e503f601040cc8abd180e2c3c585821116122a0e2e08a82980f026c29183ad0a5a115c25a84bf125e28d40bf842916ed2af604d8523075a14b422b84b515ea254c57140618b6e0eb404d85a9169a14b425a8523055208dc0308457180e2bd42148abd03f628d402084bf15c52af657a842901362d3404582731e260be45718abd15d5301e04d8b4d046e0aa460382731e260be410c808b16ee2c3c5ad84291579301e04d8523075a14b422b84b503f6010410c8b0f12a62dda030c1e311262d342db8061180e2db42db81e311262d340308bd7180f0c34587821915c5018611b802b0746022c25a84f109ca04fc25f819917b60be4133892f00c20d143a5406183be2bb45ad8b7900c204e48e0902c97b72db45ebc21915dd16de5a681e320b208cc5ed8bd7112616dc6038425219a2e1a603c08b0c1e1cb46c7902d171916de5eb8bdb0b3a0e8c603842520b208cc5a6808b03be303c2ef902d0e062c445c382ff07fe2d746fc86390b6e1db2609c2970131303e0f188931719301e5eb905917b600ac5a6808b03c6224c119859d074616a40ef8b11171a0bfc2ef8b5d044218e43818bff9b0e1db41d885b71ffd2f5e5ed905904662d3427784f117fe2c4417f8bd697ff2e2c25f808b0eb62fb63968d8f20812f6e82c82f904ce13bc2788bd7866616a40f184ef09e217042f78bad85320cc255ec60f0e5a1acc6c7904116ed2a0e14285ee910f0c1c443428985120732449c5bb1125254e25f8429146905860c78160912712e425b85a31eed2226140833080ff0f8c03f488789722fca028c033096e12ec048805082bf12d425d818b02bd220e588817f15dd21fe585817f15d121f665e8c13047e326a43dc87b0482091411b8c6490f721ec6038235181d21ee11c824317fd21e61208245165d21de43b8493091e23aa43bc8e709362af243ac875185a347c2138d2290eb21d46958425186521d62118429185d21be60f886f184121c654d83af156121be2118c1c90d742f42b5484f8a8214147d38f20909b3774790484b8c921512086c2b302191e961be87a4908b1a248ad484389223c12280c54f186d0526280814880fb04ac03e48398b362fb241bc53f1e1d0ed62d083b4906b08e481946db84aa1b6a419c2e720b520c62f18e0c898b140426248298b3a2f6a2c3c2f90b0d209e31d8bf2904b150c8d54823806e401a40fc25b20c520761348ffa8cef142433b480f892a388a39bc3470e6d10c61598430900314248ab47fd8cd637ba3f3c50322811f4e3368dd88f9b0d1c8a643b580620ed23e3c491234d1f0e7d9876e8f8306842a091428f73080c19a471180663d62320c68b0c811bd6014842701f602ba379c2e305ce322a376c55122c91b9e5ef820b18ed08c67f58c4283f307e40fb8577001208c2370ca150c92286a34dca010aa719244fe453b9f723a9a27dc3950c4a03cc79f44c388ae115425583f91ad10216312816d072a03cc6d881cd09e63bf2041c7fd010602142a9853b0ed61d746ed84c310ce39e4449837d0cc23ef2261c5530a76020c3fe808509f6379473c84c28cfb0aac7ad44fb8ed61d7480e8ddb0ebe359427d8f3510d514ee041901d0106154c04283a710be222429d889106fa1bcc84a86430cfa472441a467d8fa622222f2c3a70c86192c32487e7239220022a9c553100917561558d488aa7021404185050fe62024882875d1bb643ac73c880c8a773a7479588351aaa220a27dce9d1e5620b4757885a89871ff42418083037a07542c1857b10d6130c09885d11a51130e2c1857b0ba21e12086c0a3021911f6330901a810b021442480851082020c0de87fd096e0ea40e987eb0a861dac3ae84830dea21344378513096e0ea42c1857b0baa0d1c6fe884d19f2065443740c5837a0752041c085018a020c42440c58cfa370c06281d8838f0a3c6e540c581062224041867d100a073c0e3885f08fa22441d383851c2e03147e6883521b60cfc3cc8eed0c96220c27d8cfd031a1342062c7c1100a217c0078017104a031415780a3183230ac1418375069a372a23ece79038f020c0428848810719f428280850ffa0e9c0418841038e1f341a4847d0986159c3b0853b0c86) (ReplayFast.packedGroup 6 0x12d42918207041e2c945968ae5060e224c8068b3310f22cbc22b895316510be6180830300062d340f385e905f22e22180c003169a079c2f482f900c22dd217cc4b9096e16ec2d48592829f0a4459e4063963210a458a40618672000c5a6804989de13c414882930669000e001804900c20be41aa406180920c6c001830100920ce4030821b171e053c5c280631711053e25a8d8d07ee2e22024c0030092053c164c2f905e62c8a0a7c00300922db417a8b248093000c024814f05922c4401481e9046e022c16d8b6d05ee2e24449898305720c3436386fd190207bc2cf8ba6861b02bc2fc8b8a859308dc0a780290006022c16d82fd05e62dec2cf81ef0df61bfc6c786c90e960aec0579041083a18345bb414f83d6000c10d82a9013609b41798b7e80c3000c03082f905e6053c164821316e618bc5bb42c9965e18bc59541b18052009c583414f8006018417982f9009207a44498b2d04262dd2030c061170e18bc5c54061800607a402488931711000e0248003161a2d7401382370116086c0308b2103621bfc364814f17a202cc0558b01083a03d40838fc316c1053e11b80270436022c0308b2103621bfc36484b509da13940a7830d16c2041c057841d084e2d9436e83c5001a00e4449840a83630b240d8430d829e086c045823700c20b6c18683570b5a403a1abcb2114562d92186cb21004e08dc045821b0552026c20e844104e22d9464086ff0d921d2c15d80ae829f086c11b80611642009c16d8b5f0b4207bc37f8731029e2da418381b184262d6a0a7c4b5097e183c05284250f7a2d84096821515d50186181830f16b62da40308b5f00c62d8a030c06104322baa030c4b5201a2d8a024c003009201840a782f906062ce41068b5a829f000c5ae806100920bd459e820d16d901860248003029e018459280490006053c03082071679053e59c820716410186179806103622c8a030c213040e2cea024c00300922c44586814f05f2084c5834049800608dc04582db004e0c3402482f505ee0bcc5c68b25171e40b42cf8bf08093000c013830d009201841ab82fd16f6084c599435796da0c6e1098b2480c30c0417c8b8e8093000c013830d03ca086c25c84b7096a012417c8b890b8216a403085ef0b262e147a286031afd0126013823701160b6c18d902d0e061bf41aa804916450d561098b3486371b645bc430d846e022c10d8b6716ba40b438186fd05922d6c1098b2116c60c3c5b481e50b8216a403085ef16be099c6bf42c985b60c0c1838b2100922da20a7c003046e022c16d8b0d16362c3c81682f505ee1c0c5838b1d0dfa40f2024c59f03dd000e11b808b05b6053c1a98003005201245888b1305920c1c58e859f03de1bec6c7902d16360a641038b08859301240018213161d01260018029046e022c16d8139009240b4824870280930b24001814f061a01241038b4880930d4c18d820700922cfa18dc029046e0b6c1038b4516762cf44438b4b0b3e07bc37d8d8f106a41dc5a3430d859204e40018029029e0d4c11b82db061a2dbc5c183071d6e2e5a186c2c905320c945bc42c98426000a024c29d15fd000e1648003009206c61068b1e8093000c58382c906720b0418d814f06a62c9c14c8b31009208645724049804e08dc045902d0e0e1b240f2864306a62c9c570835506ae086c04d85310a5a12dc25784b50976014c14b809915fa007407c8bd1007202bc0d88b29083a10a420f84250ea62cac3cf812d0d2a1ef4476879b00f22262001c14f06a6000c02486b30592000c0248339029e0b0416d84ef09e20c3c5d68351046e022c58d8bab02720c3411090350e050c362ee8ba504ce0dca024c2c906720b041624003859208dc04582db205a1c0c3868003041a2c24823830c8007022c11b902d0e0e184c0a78353000607cc0f880490b822e24133862b174101260f1808b0436077c04d85310a5a12e425b84b50976164c2f7860304ce1b745888b83170a009c09c83a30d760124609801c8007022c11b902d0e0e1c0c19c821b1afe0864001905915de2bc4187806315ed000e04581df05b62c5c5c48b99004e04e4187800317450b2611b808b05b60b242b885b7205a1c0c383870d0d6e2c3c5b68139061e0b1c5bd46b78d9208dc045821b03be0aa404d82db096a0c0c1858b11171e009c09c8003170a3d146bf841d04e602bc2208107170d000e31c870d0746000c35d45b7829e0d4c2db83030d672e0c14c8b8c8b6f053c1a98b6f05322de2164c2c90ae32c8c5928b07060e04e4599823701160b6c16386b90e0a41048168b2f166241dc59642c9858208dc04582db058a0c0c1858b11171e04e416386b90e0a41048168b8b171a41dc5c442c589de13c4199414f846e022c0a782c5059215c45878b6d061e1acc5bd457186060c2c58886b3171d0b265918b25160e0c1c10e8b330e061c3441942c5829e08dc04582db03d600a41648139058a2c3a164c5710592088a162c23701160b6c5888b07060e00a458e859f03de1adc37d42c395da0c0c577414f846e022c16d814f0b6e0b0a0a7c2370116053c1098b11160e0c3c2db8b1d0c720b6c3ba82c516120a6458946b79b1e08720a7c14f16362e3435b86d984262cc235bc23701160c3c5d586b3906616de35c870504390c3659e8b4b061e2c7a0a7c08b046e40b4381814f162e))) (q (q (ReplayFast.packedGroup 6 0x1a24187837106a6232c1aa89ed0d1229241bc8d0286ab14dc1ca830c86a70e44005830f06a627b434486f114910d4e07a868906e214dc0ec816d039a42cc14582b719810c3e1aa854f06a60e4c335868900161a1433c852706ae073c1818301061e392c55f8900861f291c53088c922320d1c1874357a23a0d4a1aac5270cf21a24342800b0cd60d4c1c9911d0606264c1808e4b0c9226421a9c00b06a60d5476387271c0e44444c9435586aa153c1a9800b0cf20d5c6dd87171ba617b488c869103a605f47018f99058f04e401386bd058d0d5e1a9835686ab1a2400586850cf2149c1aa43578e423b1a1a9c68900161a1433c852706a60d564c389e5148e3e1472581d3027e19241808a4486a70de44b089eb033e44943b589e90ebe074c2888194863b0b7c628431b8c9639943cf879d0dc61cf4797430f856a424a005cf2500150c0e0b890cb031a0cc2180c5111b2107e667586570b4a33a20f6ced11c8106562a786790a4e36ec6e981b71dc21a420bac0412339002e00587211155002e005868902ea06540fc89f706ee36ec6b28eaf142e07b44948e7d0a86286a0f6c6890d0a149c0f641f986ee1a14344852706f2355454581f9127a07b62888d91219607b20fcc14720ca387c39188aa832b05d434483710016065419f81f907220d3c67241f99aaa3a9434286890a4e2b642888d9121960e440f6c18d1b5d065619f81f903da24a43428527032a193439b41f9872233920f6c33f028e451c6a64195832a06346c8400b872614dc0bc81cd06061a241b881ed056e002a0f6c537072605e40e6866b066e0a6c859400b8c7e002c344868521960c6a0bac66b07221a14344830102ea0ce44d283710a6e19e40f688af056a07e44b78179066e18fc865800b061e0c6e622831b233a32ea18dc68518d20bbc65d8bf3197d0c3e1c8866b0cf21a244d2868502ea0ce445782b503f225bc0bc8537039a0c0e14590b283f306f41bc81a107321c7c0e8871502e20d64160833683db26941b8830d12de0de418182bd130607b463c81f9061d0c360bc80e103990c0e64a8cb7040e083c63c8cff233e2f82180c3910d1226941b8853706760c041938323060625bc1bc830d06360adc65b431b857a09e44c181ed18f20c3e0fb8fe7007a3092186c689134a14dc1c88301064e0c8c0ea8303839a0a0c070828f115e0ad465b8caf06a6326a180cce506f225bc0bc81cd0506038465882c9856a22ba161c3891e9508be341837b0736375426b872683630d340cc4061839604740ea404988522e12016c62b175100563158b8c8007000c5a68015041a083c024806104aa00b2030c049002a081c0018b4d00c22c9412b814e80930054103804905920054107820d03ba01240018b4d01360b0c0d88b1116da2e2c5c68b8905ea0c2c2ed85b905f22d745c78b850c72165c25f83a30eaa1cc43ad41b184a20c0c82c8b74829f168c387402d9ffa0b0a00ac015005a2d1c024862b169100b6016800300c71b6c5a6402d802a12d458f82410426085459d8b4515ce40345a0802d084a43345a1402d85b62c7c58480270b4207bc37f87310c1e2d2c1838b3c802b01240018b4d05b612d40318027002a06c4117828f0b82053c43c830104260854186900d061e00b431586ff160a2e74364808901f210a4057430f85b62ddc5cd82f3060e16845b2903f174d0c3616d8aed15ea0bcc183802d15d6410c57b43018b82053c164cb310c562cba0a7c1e7097212dc0a7422f855a00540d88063004e000c5a681e7097212dc101822f0b26165459682db042607bc5ba86fb05e60c1c3858b63208e2e8a117c1b100062d34117822906e506c600a831d097212d46b98b88802b018c0018b4d03ce026c29684b50a4606c4164830d06020a3411391bb1afe16cc22b801517162e3c5c2824512a5005625c84ef09e20054828430d80062d340d882c9061a0c3c5778af515ee09441228d7f157a2bc2187c30d00062d340d882c900c613c42728219061e09441818d7f16f606645bb8b71048a301a187c02701362e2c5c78b6d17120bd414782f916ba2c0c5c281e10272022402583a3097e1ac4396875a861b0c3c1858bda860312dc25d8037204d0be629684b50a463d146c683f708a90b260f384b9096e179c2d78592836317040d8821916ea0c0c5c441b18b822bcc2ba8003169a079c25b84bb006e014c82781fa80c70b6c0018b4d036201240318ae304322c3c1818b1080c7079c04d85310a5e14b425b84bb09de13c4291803700a60074147828d045a089c8dd86af039a2c4c6bf85af1632018c22b8245144627841bf8a388363079c25c84b7096a06c45838241042a2c5c571828f0b82403457d8b15011203e42d081ef0dfe1b240578063029f179c760404980062d3417c8049160e081c1488b088093000c5a68295009101861038b2c80930be40d8806100062d3425a80490466053c0ee820715fa2c941648b21011203e4027825702722cbc1078ae5165a403459483a3085225da0a7c04904660be40d8806100062d340a7825706020c1c1488b1f16962bfc5a3808901f235e437f86c9015e1bd420e842916862d041868039042a2b9a186ce811689012617c81b100c2000c5a68049029e0b6c18082f3060e0a445a58b39208a2c7a180c2911675012617c8003169a01240f3809b0a5a) (ReplayFast.packedGroup 6 0x7060be85431112159c2b4856309b2126c54b81c10f7a04fc260479586f21e52465ca511f6e2ac2463c00b1be108be2a188c7068e19341178a18918f27f476d8ab290ff381c43f477591321dd46d2875d1bb606b400c88ab15661a0c78f8f330c262aa445fd16f03b122ae3b4872910ad1dd60d68775113344740e948898eba1d7c38a8dbb110f374c16347758a86251c78589588eb71dd44ac41ad80321d6c0d689a1135e141444387bd22fa1d746ed89d71cf227648758f3512d6404c4e64887935e073c4b5887b0eba376c4eb8e7921d6276243dd01f0fce205e24189bb1c5627320d6c1ad1d4629ca40ac34d238e29120d6c75b003221ec0d69013039e1ef424d8e17019e150c73c8abf110e2aa20d6c54313fa06b43de841703da27a220bcfcd0cfa278a0d6c9fd102e20542a180b901ba27a443f87690e5222aa06ec38302d60b2c73740b98172105c0d680dd2315221e5598883a36215a243fc5630ad2281c2418e2b142121f66c788be90f71d6c1c1887b10fa3f3474e834d068e33bc1be867d147921f643d8e790ed61d8439e887d067e3a941be8add1e8219c243eca651bca298a43dc76b0ebe374c5588e79156619ec73f8a511f9a1efc3a54879a39e1e7a3adc75b0eaa26823adc5430eb61d5453983490ed61d743af87691bb6374c39481d315160e8488e8a8d186e18ac790483395623bdc52844e39d7a138c8b048298906118a3e0c603045209ca3baca651dee2b723adc9390eab3a640e9475381723b4a39bc4f51e391cc6883851f0f7d18ce22182768b970dbc1128e3880332a8400c85cb141618cc55045cb95922a842e58951138a198e0e791d88b972a841a48ac90a0a3a7c389439fa2fa377c1cf41ed867e4662002c3491c821c8c70f873d0e42374c6dd854f0d0207b43228e031f321a4c0a0809d0be6191c84384e30cc600142e5401980322b2a396c2bb1d2918ce5658ac90e5a29fc87986130c4a2b14241919108be1da43198729146a3f344558a588e5b2b242f6c379056e1f0200cc01915990b1e0cf85ed0a9e393c5168f991d620b1a00cc01915911cae15a87bc803300645058de5138900661c78179003229fc6e190131e3a1ef456280cf090a3c9c7a1875c80330dec30e8ac8801b00640068bd48e3300f48ce4713a35a159a18ec42710dd0b861708cd718e60bac67142e5863a336a170c2e118ee0b9467e470f8a4a14a404c470d846e3292385ccc10e1632a230fc61f18ee31bc10c8bc68c3f187c5ef821317b1187e10b861e836b06740b38dff03691c2e11b8c2a8e0b21f4382870b046e30a2385cca70e0b091411c8c0c885f122c1d7842e8c2321ec3084241846a090460846f58dea31ba308c6110e0a091c4824705980208f460542dfa36e0b7c62146f5993e08ec60c46e98a863e540dc46e3981231bc11b8c6682bb062c01a815c8a3b147437182eb05da310a371cc4b05de31da36ec4f109de0cc236cc2a9021203f45fd46bd85523224121824118651aee24d86368d7314dc6d146b782de45c2359c5411f72123c7a846b1882a3b7a357c48f1c751a9e2a78e008d4b1a241b6461190f631b464e823b182d18062cc859f0c22180234ac5430e56351a170c2dd05c2322a326c1a106f244da31fc179071e3d2a2dbc54f1df5167e2cc802b0761165e12e8d7e8b2b15442ae45718b52174229dc0831f8e189a285cfdb17d1135e0cf908e896f194c70844af8d0a1a1c6f98fca883f1bbc88043c5892a142c2344399833e153c87e8e4e86af340c7fc8cda85e30cbc72742df98ee0b7c63941f9891e1c647dc41eba2ea14ea0c0c1951f8905960b883e1066d002e344837103f206041cc819f0a9e002c29b85330cf2149c20f81eb09d605941788a53078a15543af8b911b76374c35f81d303b206e4349809b084217c4526845507263f8a178c1471cfe25220b2c00b030207e41cc841f033e153c0b241eb883e19e4005818103f20e64232819f0a9e1a142938d91027e05960db8dbb0ebe0f140fc81810a9e0e640cf81b70dd2387c389868906e2002c29b864b1c8625241ab8e2f068605944ff82f1072636ac0e681eb03b20a5408a811b1a25107e33c800b030207e41cc841f08cb42142328e4314a5119623284ff1fd9119673f8aae86a70d4c463441f801606040fc83990a9e067c2938685060204fc0db8dbb0ebe0f1437787a11ccd0f168888a528733060400586890cf2290c73f8a7483f3002c0c0868906e207e448a8989078a192c3f987ef0d0a1a1c297855f02e20e647d185930b4a346a1e2c9890c9614447b1439986e234521a9c18d18810c3e060845683f3002c4c4817d03021a241b8864b06860d3c34281f88303002c4d9818121cd0c0e2d385a51c1106060c086a50d4e0c3c00586850d12149c4a5830306022ac40a68352830306040058ab486af0d0c7eb43538cb20dc48428c4e8303002c187835303010d562a18fe88303189428381470d4e1a241aa8357150e120c6f687611c3e06021abc3431d110d56344853702ca059c0e689f706aa41a21a9c68906a60d548348a7686ab141c2a1868909060d5c543435386a6141c2a1868906aa0d5e7ae8e7c86ab033c28388d501c627dc0b38f0c86a7033c31286130936141c0a386891bda41a43ae8761150e1d1470f846509c206061a18180861f2954005c3910016)) (q (ReplayFast.packedGroup 6 0x74c88e8711203a24ac49f895b0ed61f1c294838f0a861d7c6dd8e03027e374c3b081790fb21f6c4ae86f71f7237a488d87650c8601a475584d30fa6253c1e0880f0f270ce43cd47119cf240740ec8dc312551bde49f895d12b63edc49a46bf89fe3c6c4f14673856e19ca179c2f3071919ce1a387928b3f3a6c33945499216399c46b44db892e1f0a1b6c68906d91166214859e8227044c388430d871e0c320e1c25d1efd05262a48148826f144449e40f98cf6153c1be8f010f4e374c34989e90ab606743308d5309b61afc21087a30f5a1bdc0e180f91b7606dc01382450112406c09b90951abe1162304c5510c1127ce2be91be93d3153c77f43119d560c4426541b182e206c24f2c5091ca1278e28483e890af19841a483a10e461bb639e90868d4f0d248a3885686370d24325831b028e147c2db86a70f123cb20adc15b0dd9059625a8eab060218f40b249e182a62b0a4bbc38f12ed27161c78d02932312dc2c9497782da055c0a9818d141e080486949539066020c70b81a90a2224a456186ed0c7d1c668e787268e1f1c648484475882211d232ec1590a2205ac0b8834d11da03740cc895309821974116811f0e1d12be2578e488fa713a427b87171c4d0d9e3e98d6b06ce164a4acd1c714d125564aa87bc8e9336ec6e987490d21255e3218da892ab35840e04953822e3f240ab819888eb11d47884951856e330a49ec1570dd91cde1c480f30e6e11aa1a2cdbb1ba636fc7dd418380ce0d140c14515814a2b3a0d9c5150366358449c875f027e147c1d68dd3224e1a4249cc0a51a8a1452494c15302ae039a1dec3bd09a11c5e294819b1ca90d661ac8717125124be1078c9892531c841cd491d88d6020a482c1e503ce0a7a481c1c115b124060418fc891db02e406e48d5839e2422465c531039910c6485843111991b46246806b1fe9118e1558a40821b121c086861908c61b42443c16d0f370e3c1988335059a080450744c58a9213123a6c0f308d913163cd874d098921ae0d483891f3520ce0798fa0902b09f465447c7871e3dd23cac6cf01ad1e0e0d483891c4d1dfe0058da28eb7181481147198eea1c82389c2450d250e5e681839719d9101e2d6840685e70bcc19b438d8cd60e4c833436d871a06a41b6401180660044063454d84de1c64139447d8c4a020c6f94431829a1dfa071c0e322d9105e7e68a668637153c0a3831a818b121c30c913080d31c4c23e8069018a1d6c3de80a5057610c43b587c70ed2033c39491930a9a385c20b89e88a9b1534052876b0ebe36ec7c982bb09261da436b87290f8e033c0b889f3102a0e3c0e6819b1cf604fc3ca4431814a0aec2a68a150f062a248098e1715aa033c2088d4b08621b4c51d87251f9a464c5304783833e06e46dd872109851d6e0e78ea31429031638980690eb60674062886b0ed61d7c6dd911f1ae228f47e68ea114c91d6e73c80c58de23a8c54440698e2611f403488330f7a0aec3ad8adb11ea2a240628a1502da06a41c481cd019e03cc56a8619090e118c764475b90661ef43ad8a15010a2b5424382bb068e36ac30986351b7a1e0a419c83310d6073c50a486b9ae22b6a419c1cf142a1d6e73c86f115111c4e5578ab100d214147f0875f1ba63ee453987610e7a1dd43a58e7915663dcc7e690848a033b2c7ec40df82f20c3407080df1df2103223ec47d00d220cc28089570e262b748e18e2515163a6450b471392ae39e45458db3223a285a280c47d00d23e9420e87130ebe1dd46e986b3091e17e4280886b0cf2221c73c875b1f9a28f2443ca8d10f7368c0e94833928e2ac44198da50ebe374c3ba8fb90e963f34539447d95b221ec5578955110e19ec23e81d91b862852443c8cb12720dec33287a71b761c5c44348cba3862a22444c29b069e0cd243dcadb203a21ea43fc54f22ce3a2c7ec487ba23a285242cc6670661205e2fe89828f2b0ae4088805d00d635a453d47418cc2124c2fc867b0a961d023bacdd31b763f3a372c19f223d198e78c8eb90f4e1b943cb8717058d06b6340854f0f7e39a488341a7834e18fa034c019035a0704034439f8a0a0e7a034c9af00d21bc44b5406980d21ef44d7849b203e1da439484c385763b92034c069135e463443d80e1139a1d8c8dc84830efa184c8984069898601a448e89d9135e073c3de849b230901a626189d90a0e198c3de849b1a821d743b08ddb0e6a1a0c3ea89cd082a03cc6ad8f3d00d226ea331c50713b21a0c4d7837b0cc61a843d68e070fce205c2b546638c2618648b789cc898727644b5903713ad07060d680190eea0704331854315621a043ca81cf0f7a08bc3af8dbb1ba628b47cc8693027e026c2f881cf072605b44658dab1b460d3429385330a6e130c22a846703991e5655886811566073c3de849b045e1d743b08ddb0e6a141479a884f1552184c20a80f31e7a45748af8a9688cb190c6db422f8a863e5a0e0c1ad033e150c00c81c1045e1e544f18a1700ca1a043df87bd10fe1e7a117cab10e961a043df8d810f3d07060d68775045e19ac0b8817d033e150c0e08a170ed6390c34089030eba1d7c444834d0e2a36ec6e9837703721a4c74783350d5a026c2f8828520d5070600c81ad0eea3c8c117866b02e2216442d89fd15621a04232834d03820ddc74783350d521ab41668201040638641488285237d) (ReplayFast.packedGroup 6 0x1b8614a8c3c8dbf022407b80aa8da7041445346b99b26341a2dbd153136915662db89a30ab2073c4d8891f0d72470c4ee46b98d720c322acc9a30b6e15644d881d9010a27741bd89c48da30ae466046a7a0222b042458ac68cfb122c47945598952343c47d85588a17041c08081090a1519ce1428c988cbb44fc4cc837f136917ae4c089c7115a03240538c2a8b6f25b44d186f11361163e2318ab48abb19244d744318c1a10c468b455991e612a456384871a1d147e306851f1a2d155e2a58c368a9327ec2fc8a008a431d9429089f106f627ea290c37d06fe29ba285cc3d0a1630aa28fc51f130617f44e4451f8bf63daa28ac28511a110c62188817159d14064ed85f9138d137611990030b5e32a4807808b1a3202ac26ccd952059118e2fc8aa2886317ec2fc8a36882f198433d8556882738a43ce43598c92251a1a2ca730c9229da197c233057d0cb633687b886370434555403b827600ea179c5ff18650bc6002874a835f00145298ab5000a06bc55b42af85721b42155d19714e1051e32581470b6e1e2436f8f2e801b189c233829e800b00340be81d31d4600340be911d001a05f474c8349000a0aac8e1887f15bd0aae006817d1d320aba07cc2ab19810016002800d1482470c5124005801a0014455876a800b0014006817d1131001607c82db001a001456f91c3082e2a3a002c00d02fa1de403482f1238636cc445888f143a00143e389090a520af435386730f0a04fc3218e730bad0bc67e682af801a2a4415b885681f300340be80f9001621ea07cc0f90019097e1038c8281f303e48e18a6906362b7a07cc00d02fa03e45478adf1cda3a6450d40f9801a05f418d8a4714d203e474c89ea834b05e41c9866b05e505ce0b981a51c4d092e3218649099e01a211ad13d0ed102e605c8070801b3a8c00641ad9faa0b7a006c235035a003437b837d01f20d1c1a68e5b19de0e0c5474235801a06b41a3837d01f2299c89a84d921f1003600681ad068e08d450a8eef143508d611a800d068e206c40c81ad0dee075472d865d13e908d600681ad13d6286c0d7c54f0cf6192c8858e64835b1bdc0d68235033a06bc56f8e9d072237c45478e8f0cf20de41a382c106b106be0d682350dee0d340b8824b1d3a0e443358df122720cd433c86850406199c75f854f0e42374c3b98a8906f206ba125c24b035a08d423183471f9a438454881af0735092e00681ad046a07540ce86f7068e2244446834d19da32d415e8373148214044768764846b1bdc1a68171001a206450e8a1b1d3a0e443358df113ea0cd434283470406199c37082f0835f1c7c39087151b76374c88d82c6835b231c56f8f2514d1027625f8068801b06b404e800c818b198487a409d8ed61d8439e8505068e198433a400d835a1bdc1a3800d013a08cc1a688f9071e0d3419681f510663e841658dcb010642fc141828f01ce0abc0d88cb5194200dc0198235046e300a04ec347001a0cbc1c7834d065a073c2ac8cef19da2df41bd837311a6212454782af056a153c33d8c4b074232d438f87250e52097c1258ddb0efa308c6508f21035e0274052821d0bbe03142098520865f0d341c78fa11b960a0c15b8cb4801b0d1c0e7838f0cc205b472d800d1092211c5238e85151225dc7428a8911a60ad41d087210e461c946dd873d0da6200453e8eab15023eec0cd81cd019e03cc2ae400d9f42033c41981cf001a0cbc1d084311dde1caa197cfb10e421c8c1a28dd30e7a10745138f7909fe240a006c1a9071e0cbc2c7832d18e200342938300865f3e840678833039e254c4128345074210c433d82b511923994325832e88630ad44834345904a1c843928dbb1ba61b4c1a28431119239944834431904a10c47328ad709ba2b3a218ca5f09ba296a1a2c8250a3e19ec0dc8515120d07d60a882cd1dad06b61a2867d0dee0d140d68431072a0d341968085010605b4335879b00120abc1c682031d1e0b3c74e82331be20dcc29b86671c3217ac0e681f50506287c4744431868a1bdc46381ad835a2352157c34d071e05b40aa8151110e039c50784f3031641fa0d6c431055e2b7c2a48a91033e06b22a4c34d1f42422414191808863028c534875115b60cfc4468adf0e1e1f6c4a98764858706a416143458dee10c41a244df853601e42064431871e05b446b8431039e1dac3af8dd31b761d742a1855509be0d3455f87d31216067c7018f93224a1a047218347027e1ef4349864316fa1444709871d08421d9226fc4310ed61d7c6e98543157e1522218cfa1019e39e441981cf0ed61d8439e875d0e8a141455f88c312161f1447f8fcd119a10c471e87bd09be254c7788764868b1bdc0b68345072a235e463834d071a37c429b81cd10530a6c6d5480f947e47221a2c6f7068a2a440e78909101e0d1c720872115be1a042a7819f1b76374c7dd911b0d221d9456d86430f85203e0e789090fb729a45488adf0a9e399c3d0872912b10d160e78e7914823f34484888d14d22b7c2a787990c962b6c4a98765068a1c844ac47d99ed209da3e9c1cf11ad15263e981cf0a911f4e0e788cc8f87154426746678d0e149c795851102b226422aec8d3150a3ab454041658aa2384c2ae82d90cce05923dfc54f1ccd1c4633d87be8def1bdc33087110a8643d23d1c61910511c460e981d90dee370c899893a8def))))) (q (q (q (ReplayFast.packedGroup 6 0x133c00344dd8102207c6158d190022107401084dd0b52176c13c8249193207ec6e28d7f03ba16e402082111a0e314467683a30b320c2c17a8d1b19b6142e30786390ead137663a8ca889b3220405940239a32345c0118be90863433410ec6291a1d008e6418d190102008c10e8c2b041632641418189187a32a482586de843b34640408011043a32a437b83fd8046166c20e8283187a360c38187090dfa361c36081ef0c5220e416d8d0f0886341c1da83b10c9e0f8c6a78d1a843b1bdc0c4c279010334540c4843107fa343c04080871982416411982691bf630ac1f183fb0fa6341a0c4cd15190633040088081086208742dd85a30bc607940c4443187fa343c43f8cc087fb020404383fd006e16bc2188467846607ea218c3fd010e10c468c83f31a2910c604083fd010e00442238c2b0882341c015841d086232a46238d148863022c26c80b287fb3454040808719820ffc3874081810234520c7c3fb0bad020604380811a2e33040c7887b07e70ffc252418f9982345c066c62b1a31020668b8cc110f6345c64183f31856033464c80811a2903361038cc08103021c1ff8c8300523304121859b00a6084c67683250646340c66d8081236a07bc37d86ff1b1e1b240668bd10c561b82040c18f01010fce0438d1519063304081821d840e3262081c0531091021e0438cc102062fa20c4c29b1bf6356c14c853a820734546cd892e810f345c68a888b198218ac68c80678b52362a008c011010e040c3ed8d15043a343c03383e31906040c0088087031230ac36885a3200a182c6838ca90476168421287c4843b021c39281028313098c87741039a2a040c66080870022311c82c9005195208cc1348d0718560624687881507c610c20c4c0110206021c82c826918564014683802b22aa0ffc07a83f2820734540818d0f198215640084103810e1c8c3bc8010819306440ec40878022021c85b8be919061e7400840ab8252098c06440879a2a02ac6878cc10022021c5f4888b031230ac66081030042137400840ab97d233040c48c2b0206008444583fd1a2a0f8c2398c2b002217c410e83f72006341c654870b011602ac36386c51b0e363c80b902d0ada0ecc7bd87630efa18c21fecbe91982062461581030042222c68a83f3985600448018ca90e16022c05586c51b1e40b46fd8d188313222c85c8010810f381443f4067843a019c24a821c80cf123c4db401187e6021c0958d17002230ac0338d0f084e087424d88a6810f3454043846700ce343c68b85a90c52362c68c40879a2e004461580671a1e109c10e8495136d019e1f9872507e604c40088c2b17d2345c2568067187a03dc4538429010d019e68a850b17d20fcc0088c2b1a2e08745c98b95050617ac64c83f707fa341c21488a700ce084448c8ced031239da285c01118562fa41f98d17043a119c09885ea88cf0fcc0088c2b1a2e0f8c40b87331a0d0fce68b8cc110f60fcc233812d17d1119e23983f301ea00446158d1719821d4423383e30f72021a233c0111856345c23386b887e733040088c2b1a2e0fcc687850b084e229a1f9c3f317d233040088c2b1a2e1b4c13b90191a0e200425646d387e62fa40088c2b1a2e3304122897b0e4212b21f9c0111856345c660824502061b4c453889d1a1e10a439580879032341a008cd17010e004409481211a1e211c04ac81f1a2900460438d1710ae3f6c01980c7002202543928d151a1e087480283f31a0e11ac21189c3090a229a42bc0c904b6211c1938d0e810f215c6608d1717d2222c065803d1952021c093887a810f08740638087012230f407e804b106a229c38386cf01b2116c23b84a91a1d222e5f487518ea233022acc62d0ab121fe3168d188e4b34541ff872490af345c660885710f718bc68748578e46048c25648498066048c826451f8936147a194c20b04f23262193cc8317d22e4c5ca8d150416085c64c8ced095212b48de832707ae0ca2423cc8317d2082c64c862910370a1468c4817902e343c40cc3f71a29205e3148d191a2a169c6c54815998230ac68787d320061c2a3e9c425020e00ac3e980b50ada1b1468a8d8f188e405c654480187c6166412287d30e46343a3edc5af04ba415a370cd190dc232a23e9c02b020e10947b880b48f8b00ac63183b08f7300ac122842908b2362405a479d9a2a082c3c4cd9b19311cce6418be900561164123873304161b2c64c86df050630f2218c08b005610c43628d151b1e12948168d188ef33304387c70f190510c6083843101691c3e103870f1a2912962dd8d7488cf343c0108103048a10a405a86c50d9a18ac68c84a508b6119c61e804b0112036228fc48f0a3d1c9609784ac8da3022c04487248bd712b46878105084e147e24a88e6843b147c660821d0bd6049c687862f0c5a345c68a8559a0ee346210ec21d19820adc4d8421d843a04ac2f54431884e109468b8f8f1a0d087661585eb0ab210c45f4802101ea0872203c6071b92101a28fc5eb057a147a2f5c8ad0bd61b423a8c215190508761198351044a32a4045821d1b2a02aa395c09b1a2e09dc21486b88e4b205461e4721884e10a468783f91a0d17ae4e388ad0bd6124c68784ad0e462fa4392826304ba30ac64180f70e411c962808d168e470ffc68a4721987a0a0c37b470f8b4638cc64c46f784163262369c4270da5) (q (ReplayFast.packedGroup 6 0x4442218c551222510be117875f1b76374c398417f878a05fc7188db6885718948734417869a05c40aa80790331104e2938da287fb1a040cf871c85e73cdc21740a7814e0bca1d8c3b113650fce0d0899887d727440028aac87932804002896e876b0e4425743b3840645220dac00503690ec600289a513be470c49040ada0fa409c05641118daa04421d1d02f05490ca60a8813c864f1264209430590a200143fb42fb93fa00144b542f7800a258a164c8cf000a2282148c8b3000a226a131c9f9000a259a129c8d9000a2292127c50907d507be3d5877d03dd091e34186610faa1a747df8944847b06744f7423b9ba601ba10eca9b06222a9210ac94306222502105c9691f72258a103c30505f507ee1d6873b1ba610aa0f7c619090e1a5a0efc5f90aad077637889a683b70e2c35241c3890e46ba0dac9c11cb6266a0c4c159036104a633d86611cb238f2082c101020e2eda043c10517f101be2a38772804b192426240238a8e192427f8e8c804313fc20b4007810e00940038be9050632641058c8304ba046c15f40079a2a00846878be9010e30f40948007000a008c68c845d00de238446e8d6f22f101be0108d0f187a008c68c845d004a168c0438007000a0af40378aab091e3b7454f8789000e00140438be9004a082c1088c8319da35fc0e190d11a0e346c2658c51097e2aa2011cbe9010e009401188308157123c46d40219a2a2fa40438025015630ac0108c3d0252062468c81b5057e08cc127825d064e32a420e8d831b2a3d3a0dac131010d06260438be9004a062415f802384ba008a0c4cdfb0bc6128c15e8d9c8253009407f80f71a1e02ac615410382ce141c78640ab888e02aa066c0cd1005036655d86a6819b001442e409587520eac48e408181022d4a013c0d9004e3232037c5a322de438c82a40259a2e01bc6608025012a0a44066406f804a09e404a4025800e345c04a8ca9020604a4660862f0c56343c68a8d1907e6129414d8be907c60fdc61e804b1a0e023441a80fd0b32009438187070432361c36186cf08b20ecc03781b501ad04a60818ca91a2e025440d85dd0c52345468785c10506207c6ba8c3d18560f8c1fb808d047e341c110870108b1040e68b8c83020633043178d0f1a2a08548668be88207001c0028ca91a2e320c11e874b04ea025440d8ca91a2e320c11e80950c523454687810302520c9c1fe8be8805300a465d418789ee458a02fc09304a6017a04ec3e30959025668a8095193233040038207041e08346418be919da16a441190d118a2346c2eb83fb0802341c268809c82c300dc855414f91c601ac54d40d9804e036463440959932345c04a814f02562fa20a7c20b190634540338d190262087204ac095193230ac0a78be91a2e0afc1198161049232a404585dd0442345438185d71b0e0f8c1fd84591a0d058668b827504fe34542188d18829f2e545c9820b0422320c68a8ced0ae216fc2de88c103b104960b681cc812b02541268124812b053c6548007000a345c04a823d0df1053e64c82bf04b6320c468820b01922fa20a2c49910ed04e664b8ce9041231f209acc7d17ca082c64b40d984162f4a05ac193030e13e2059c2c9136502c678181cc815b358c19940018162000405a408180062be2026cb8f170a12fc588403184863442014cc7d042a2f92013cc5b042a081c5e4401187c60f22003c007002241dc68a40239906082c33940119a2a345c0038081002216ec0118c99004e30ac0188d7500520204003827f195208fc0458011083a008426c40318022020400380231932009c6158d17083a320c123803119aa32a2018c08104fe001a014cbe907e60fec22940278b76345c20e881f190609fc65485dd047a14541058be9051630f4027808d0ece1c0c01380310269009e66c8d068047001c1428080800f3454040800700461f6c5f485af04ba3464008841d1b8a07ec6bf80411a0e31441d180271952077c2ef8029193216e41088ced03860bd468d8cdb0b3a142a014cd9b000d009e01186db000d008e68a80231906013400380811b3632640138ca9047630ac10580ad17d1009e0038c83009a053a011cd151906013468c8081002210740148ca90bbe008c64c820b17d202b461586d1004d02b609082be8047001c2d180811a32004420e82831c6630f41f18d830e061c1c6c386c9004630ac2268d07006216841d840298102001c6418d190022107413e8c3d015a09e464c804f11a235b461586d1005202cc36386c50d9a04d468384411a1e117407d80d8826b361c37e81db074616841da86b503de12f409a814505b6058462840ad990602041948be8809b001c68c8081002210741198263049e30ac65486d10bbe009e6308022800f020468b8007004e0134654823f047a30ac04ac09519050136119804d20b23452026cd171906091c6b68c2a804f001c1198d170102009c0268ca9047e0254615404d97d234540408279193201340ee8011083a207c2d48dc5185607ec6bf80210082341c62883a304fa30f407b8089015a1b1c6c386b50c1e04e41088d1b19b60bdc676402797d2320c37b8d17000e320c11e81891951001e0038d14804700a45ee40079a2e34640408011083a008c40f85a9185613745f4919f23a632a4045902d0e0e1b2405980b1004e00ac07a8c511a0e397c80683fb0aa2) (ReplayFast.packedGroup 6 0x18747f28e4b03f20ddc3ae86431bb63cd426c864902e2092c03485290aa207340798a9e80e305a403889150a0a07e44a18edb124e05e433087cf0fa2428c0c0864306b204fc10a85511c26134c71684e907821e4a038c06f02d207642a08507220a1d7c6e98c370be617dc3ae8ddb1b76428c0fc867b05b603d43228f1f0c26185c03889ab22de16da038c7150a0e15042aa8071033e06040f5835b028207842b9416980de05a400281b5134e0dbc4c282b10a0a3b9c88241b58d02001428281f90eca06d44918e4b0c8619243e189d8836b001428281f90eca0d441a490a30c922764188855108d206d20b4c06f05f608840be8307136a081c3a58505140617ec0ce90a902d21d7c5538dd30d1e192417e4221860e15044da894d0e9636942fd875f0ec200942268dbb1ba61dd439a8ab31d661a3c1108aa6860f0dbc53c42fb80de0bec4da850503f22a9c721912505fb092c2a88ab285f726d44a6850501aa369472181f903021d84553873504430c442a883c5153908762a08f0a84170dbc4cc4181a34244120a5c9430296250204fc5050302190c04f8344840f26d44a68a7906de1d2c21781bb839e23920d2c5510495068e4d1836f1301068627e9038832b07a40f3836d107906062a0892c82d317ec054848f225d050e24a8483028625020a5c22f0aca225c24181439c6a251206ac5071b4a1d7c6dd81f901aa070209ec3b50856020a06ac19f10d903464d985430a0a03443b79099043903460ac89b306de29dc0cf875f1b763eec55289b30a8614441888e1308ca2a6a059c90f06de244a04fc1590a22472470983ad127229ba038c3a509660ff2037c09f00de01c4047cab5000a276a038c09f00de12b44c183c906de01c400289a51b660de449083911be23a3c29382fd068e133c6f189d680e3027c03784ad13060f241b789b314ee02841c8834d1be219ac0b88e8f0a4e19e42998537040e0b0416682fd099e2ac4258819d0a862184431886510ce14142ad90a90eba1d7c38a871d1b760d6c04785e1145206e410d82210296050c04d87030d6a05a48d480cf01a2035404c88e3155a01c43128f4708e1028680e83c8813f027c00280a113b6028404f8005072a200c88e816d039e22b41a68df1034a3a3c29b868504060bf41a382b5039a199c14189d50c9232ca050c09f0142001488e8085039e0fac4578485203e1da439480b31dc902862a0809f000a44443af8dd3223a028474e8181027a26820c0c1590a2212d40428083072a05b4002855f0fd20d340d2866b1d1e1e6c1f082fd0779028688e81cf22221da4394875f1ba6150404f8de92236190c18784c30f79027e04f8ab5095a1d2c2e58a75136206545578649083e027c256874b1362172c53a819f156a06040e788e110be21747dd80a11545065604f8ab50302073c4708085155605b4256874b0b9629d434089b1033e153c0ca8aa31f76029437583990e7e190c407419582b214442a88eab1c26133454c8643060e0eb4284848107a21a440cc879f00ba1ce41f3409f895a1d2c2e58505013e26cc433886314ee150c0cf911d010a073c1f588e3090a15943af8dbb1f762a94050c16d072a0d346f8838d03ea14dc3428687040608040e6859305060a3c4f9409fa23a02140418395039e150428284ad0e96172c882875f0e76374c04f82c914e20284539813da2e61dca050c83d1332028432984ae8143056428891c91c260eb47d68a6e813f1414882875f1ba61cec3ae87450e2a0e5488e81cf010a05b42a084ad0e961a046f48773089a190c32286470be206543f889af11461fb44d6851102b2133c8e484851c26149c29483ad13561aa40e6842d0bea108406781a11fba028404f8461027a0f4c1ea81a31d9906562a08dd31bd2190c3408dbb072a073c0b6819f145a3e644aa813f013614448e481950e2e1aa40e681a1027b04f40f181e704e1068614586aa827b0214041816d072a41ac09e8f4b03e20f0c13882290375060688e806f80de060400284ad12be0dbc4b186810416068472586430c920bec187d129099d01be2568181034244443af8dd3041615040028e790cd605c41a68df107220cc4293867905fa133c03789a1068e1932105c181095a068480e8541000a257c486836f22220d244b1875f0ed21a046e98729089a446c2f882fb1c820a446f885330a4e1f743ef83b504160efc18741a183a600144b6898103aa0dbc4d181a106f219ac0b8834d0722081c26089bd068e14246da4181830213dc256874b03aa0af41b7866b02e20d346f8839122720cd419885270cf2080417e82cd099e1504888844d1c961d742f88649068a154c38a885b0342414c835418189ee12b43a591110ec2387c39e901d06de27bc4b28e430aa6067c4938df10302143c26e44f783aa12b43a5836f13fe29d480e81a1095a1d2c4d8854f06de29d4340885f10ba0af43358171069a37c41c8820709820cd419885270a6e3bd454c820104060bf426790531c322abc3b987970f3e1c543a7906b1096181455144dd944227e226cc55d0f8626aa262c6430f861a6a25fc5ff0152153c2b2875f0e76374c7a98f168867153c00280a90bfe447c89586eb0dde146c39f87a108661a3c1d686430c924724557443182b210c2256c2331cf20dca217c54f085d0ef628783bc88bb152c518444da2d2))) (q (ReplayFast.packedGroup 6 0x3e841c48833039e033c04188dd11c61dac74189290a0a1d74462874502d60b0c0ad88db08ee11d425f88d90e9643dc02341b781aa00140db81ba83bf19ec0ef41b781aa00140e788e30f5e1ef20d9c06501aa073c16441438a8606ca077c1b703ea05b41c7820b01ce283c279807520fd03a68bb917a80cb150c282800501aa03bc123814300d203a42b2875f1ba6067c0f080651cce00144718d61154901960f08505000a091c03288c5149a210c52a41e18a86141400280d501de091c0a1806901d215943af8dbb214e3aaa074c49b01563aac09b815301d1050e12380ef00ca067c2a18555000a12c40f0822f0936050c3ae87630efa37dc6ed8dab14ae1a0c3ea871d149e03cc20791ca83c3091c0328005028623120d3c241000d03be2eb835104823452074c7b5090602ac07488dd01de356a074c4730936120c05587d711ba00740748d5a80cb091c16d83e30a0a067c06a8005034e04fc0ac806911be238c032822f09360ae43c68f070ec61df40f0872e8157126c05541a781aa0b6c289816d02fa150c002834d03ea06dc110876b0eba1d7c38a8dbb1ba6069c8928de9058e01a4321837723921c5c1d38f4a834f0d3411086b7036e07d443381a700390b6e01085d71a290afe289816d072619ac6d5834d066a1adc15f41e18c6e176c0f042bf82da137c0cc42ad83d2078c16d4247839e035606a81d883f312d42ca41df80e21daa0dac87903bd050e0a6869481ab03543bf8142829703841c482a48287050c06a8dc3036a00140a541b58286150c8e6414b94ae0d5453c414381c200144a680d51262150c6e187c7071e24dc294819b0a6a1a0c7f28e6b0eba1d844a38ddb048e3c7c3ea84730c26251478a84711e7a1f344a084e70ced035674c81bd000a052c2838da50eba1d846ed873d01aa20ec41f8a77223a29e430e83810e363c847b986170c2a191c322876c81ab052c3e385350a5244740a180210a8600141568da50ebe374c28385430d023e1c0c08e4f013603543498007027e190c2f881d909a6384415e812d0072143c22a82be829700144a58937223a253400285050a86052c0fc875d1bb606d40ec42bf9b261f620a5c5630295050e0a180051296150c88e82ada39a2ae20a1c143057e00840958006828700143a581431b4a1d7c6dd8dd30042150c00281790f8e1e0c0cd911d037233048728712828700143a580210a86252c21785fb055a225c8398cbd12821834251814319710c5e16788588583190c16082fa862b190c09f82f282ef02540bb414581ea0512188c021035d0c3e01087fc860f00846f542fd80422fca17dc02106310bce010831e85b7008418b42ab80420dd2120c02106e108ee01088ba8443008484b421d80422efa10ac0211729082e1a68886840f41f43cd41ef80423aea06fc38f01bd07ae010831483c310a430040e781e6020c07341cd8d1a3dba054c0a90dca17f417941b78a26105a0d2c37d034906d64a187d5071e251424f824682973f840a5416986fa05a20a7c805000a217a068c971000a280a047c005134d01c611d875e80df1bd412086e2804301c4047806f00e2008405ccab7000a2772010c02100e202e4051814f01a206d42ea89b0836b028c002819d0e221e5c33081d51bb63cc42198f350c262a8c8b78aaa829f01c401080b901461bc40be89b106fe00140a784bd0cc502e601081d2814727fc002896c8043028c038802101a208cc1b98fa11066073c06781b5000a22b405c89ce8043028c03881cf0042001472b88ac804326c447084d7154619842a7867b00422abc2a883110496279454c41b593620c6c47041a38a5239d20a7c9b11cba2aba068c1a3000a1d2c1b78a74817307bc79a40a380e2028c05c8e99134502e603880a31362247c33d837b2389028e038800501463a6453a40a380e20d441b981d9000a25246e68aaf0f8e14d405187a70f52374c39e8e1f03be2a8c188912c81470e3c15e80e11e6a3c8455586131c2a45bc152846304ae175c69a407180de01c4086814f01a201c41e480a3000a0df405c89a506de260c15881a5873a05a638f87a51af6376c28c85170d3d02e615b91228147219c43189b30a863b6c0ce8a7706de05ac4c1876b0ebe0d340b882cb1b7628a40dc911f070604fc0518aa5217e066405c88e2829f074c068c06f00e20344086cab9000a277a068c14f01a201c4282810d000a26947d081cf1066033c45783eb22fa070c3ae410d94ee26cc1b78fa1039e20cc4c180cf11c604341f5414194ee3e8441980cf0281053e0688071029e3a644d2414f800a3a6453b40d180e203440a789b30a0a19943d68e07039e45f4457414f80e201bc0688351076105065588e0f155903463418351000a150c0cf8373028219840e788e3045e35843ae875f0ec203445528ddb1b761cf439a8ab10faa3c7c0db8aad0c2603cc8ae84151e7a053c35f8a9a8283150c00291cd1295031607988fc8167246448b8e2b123501c60b480710a820312038c06f02d201c405981690cf615042268e4b0bf617e43a5836f04160d140d28a6e81670504002867b0a8219842268fe50bf61d8437680b2828319ec2a0844d1fca17ec2fc875d0e96376c1b78f1f14de184c45f82aa80e305a410e807106a205a433d854100de1e2c0a085050c3a392c0fc84c50a41050633d85410a0a) (q (ReplayFast.packedGroup 6 0x4e009886710b6192400d88530b1a15ec32a85890c0e3872009c57b0036162430381ed0b1a195404183ab057a004c6698d3b057617e469c87bb1e2a4362009c00500250af617881ed00360b1c15e42f18af6006c2c4860703da163432a8d2705e10af62bd85890c0e163432a82bd20de1eec3de85f90c9234ca163c2a9003607b40a7836b1f2e1d843b1873d0efa0b1c2fc86ba858f460c00c41ed800a202200dc41d029e16342bd865500361fcc42d83671ace20b40108d1a803715ec18785f1029e0dac2c686550106003c00d8591000a004c163808304e607b424d90731a5e12743fa436b8a7a1504442430f883a0c3c0098367829e00140e0864910cd004e007801b002e004c40486490ffd0c3e0a7858d0af61954187836706d6334c0f6806503a90dae2c6857b0caa020c2c1857b22b2173c69c436781060e9c24f910c861f16342bd86550556346a178cd3b20da008468b41c7838e0c1a165c2bd01a50b1e24f82c7012909d63e880050f9509ce3d980050f6d08d6382827301a507b63f982bb0f65071613a8ca301a506fe0b4837d1a99034e17881bf0e96034c4af837d06f2261473c897481a7034c48789810a0e1d2c0e280e7915615aa069c74b01ce26140df80d306fa073c4af40e7837e260c073895f0e960de44ba866b02e20c3c8638973056e25f419d898109061c641d041bf9302260c0df89750e960aac30e89851d0e257c80e90951d3a25ca0dfc74b037e243c07386f112bd06fe0df817d203a257c0e2c0d30906123c24a897d12f638d44bc41bf8e9608d480f40e7839e034e4c080d30e960754073836b0a7a13ec80989851e1625d2069c74b113a26044be8485203e1d746ed81bf130a034c332897481a725f40df8985113a2604069895f090a407c3b486d70ec21cf470b80cf038a3df44bc41c582f21e0c3f187e101de25cc330833f1c9a039c1b541bf913a25f44c080d312be1f8c3f081bf0c2646e487480cf03b2002c077898312f2150426d41bf92fa22744c08485029b117c89840d3837e07140698613130a0de4879897481cf158425a82f113021f8c3f080e7004207640b689830a8244443af8dd3029a190c32986511bd225d40d48385059639841b3414d869a0564288814c81cf0bc44c0889d01ce25ec29f897303da1d2a073c2f112e626040ec80e712ea3edc4c140e7826e1f8470b89e101cd0dbe38f87270e8a381c810436b8e9600144bf43538cd605c40f481e320fa44e41a6838721be0d14120835286b72a8c00289c686b300144e1435590ba01943f74345905600143f243318cda160419a833306ba432a18fd1951a6d0c6e18d8cc5199218a4665431b979a18b43178d308633301463f842718f50c568b789d0845f198411742db847e327a169c64b0d1d0b262a89116858f039448042c18d0a3ca215fc4a11a4905160a2851f0cfa23aa123c8a700ca23ca117c3411d2d08ae2a283151e99082e6498bcf042e317a104d09b230d07ee0fd84f507be10320fdcd5d08e214d405841eb8582393a0f0c209178d077e344877706d506ee03281ae836f350471084e2836b0c248a741b3888218ca0d0c9cb0bf2277a0cac84d0ed505fe241849b11510536179814d05f505961b2822a82b71944169414d85fe23da0a0c48f0bf246443af8dbb1ba628a43478643027e07ec268410b891e06d2052c5050149035624a84690a0a05fa052d0a312ae060204fc27704e607cc6d04085806e00d41794071892a343a032c0471cf2011c06a808501aa027c0328005008e091c467849b000a0904052877f02b201c2052c4ab1a1d027e02380d5010a01940028047048e233c117875f1aca29cc7578a431082065406a80ef00ca00145388247119e08bc3b087351d5229b2038c841032a0afa023c047000a21a40384047808e027c06a849b10660292074c14d1e9902962a185690eba027c34c80d5000a01c442a8fa1019e1e8a023c69901aa001402381cf0f69027e0328005107a1a64038406b80d60fb2038c06501aa1584002804700e229e455c81a922221d7c6dd809f096a14440528a571cfe3acc0a18679070a04fc0b28764814b027c002807100ca29e402380f501d1027e00280711572019453c80d515661e647848a57027e05b41c2834d05960c5c0f54071808e03540b68561000a01c4288809f03523e8441980cf010624a40d08aad0cc21dac242875d0ebe1da43a2873b0dae05040ad8a9b1d562a940528ef11f5a042c1e783ad00ba2f2c204882709a1056e25a8475202a056c55241418ed61da436b80d510660014556848501063e84067816d0a8605ac161813702822a920d0c0d51f4220cc0418929019e06a428880f50ac200148888e830eba1d140748a4f0342292c75581431499068625a8475202a29340adc40f0aa20b64345853881d30354419808302da05ac161813701de008400280e9094e343a0a0c0a51daa3e7a04fc04700ca03540028a7721ca3a0c04f8a4280e3011c06a800502b620cc041807102822ac43b5875f1aca3abc0778a54828301c406a88330106001474181df01de2942038c0d500ca00140a080d510663e8406780f5000a03a42a181a10ace1d743a281b30cf601c20d9c005155207047798a9680e3150c038856682b701940028a77068a4394725404781aa00140dd80d5036e14440b680050366) (ReplayFast.packedGroup 6 0x140238ab700e20c4468c40718c2618640718aaa809f0c54027861301c60ef42db80710786036a038c1e301bd013e03889b1009e125424189a91c5626b2027c071136226d4427804e80e30384027807104660b2c05980d702ee0c3425189bd039e1a8c48f417781c20b2c0f18473076211cc07080df071e05dc1e240d786f6385c4d140b3809e08cc16580710cf603840f1841d01ae11cc24a84830762073c05991890eba376c350837706f605dc70b899e84670aac2fd8d191a2e16bc11940d783c6037c06b8315825a0384044800681af34b42528d2880e3277403889d30906035c4e084a301b7036c165830d856e331a06dc2ab1a1d035e4ee804f0a82158c3b1877d056e3b8a038c9dd093e105470a873713820904038404f809e14a4186404f8756277c0708089009e184c30c83148113385c120404f87a60b2c1ef80e1075626cc07a81bd083a0e5415b8c1919a230e400080890d8a1b3406d80d708b6013c31385c719210f4e1ef82ab07aa435c1f3846705560f4a1f3c5750aee16a43138d3687bf030415583d51a320e742ba85770b6a1ac431343d58b5e08cc68c43d3806e001a1e2c3c3139e11fc4de43c3892a120c4dc43bf8c6e40042b543bd93ba18644e743b58a6a0c32149c29301610ec601e803702650eae002806515690ea660d8bfd05ce30d21d3cd470c9e15ba119c23317750e961198fee81a73f0406940bb8176034a0d9c1b301a505960b280d2874308cc75a439d84664182178c2f101a50e6e43580d28733153406943958f82034a089c23302250e1e1198434870308cc569437f84663fca1bcc23320ad07be11981ee86eb3a4c0694373a22a034a0ffc23303fd0af615e80d285a308cc1684371846641621b6c23320e90dae1198fe686cf180c069426784ce034a134c26901a5097612e80d283e307c4069426184c2034a12cc25901a509ae13580d284cb0994069425b84b6034a061c0c301a5095e12b80d284ab0954069425184a2034a124c24901a5093612680d2845308a40694227844e034a0fbc23303ed09de13b80d284e309c406943538c0a034a0f9c1f301a509b613680d2855708cc15540b7816e034a05ec0bd01a507ae5fa8eb90c4204fc3cb81ea868b05e41ec40c18182034a007c00f01a50cf67e680d2813f0e0c85a40318062111c680400f801e027a0fdc00f03f502ee00780ba866f003c7ef4165801e0592077c00f01dd02b600780ac8163003c0584331801e24a2187c00f141d0bc6007875a840f003c10340df801e037a175c00f0ea5037600780dc85ab003c31f42c7801e3d2a161c00f05850afe0078eea857b003c8294275801e358a139c00f0c35089600786688423003c6b5420b801e1032104c00f0b250076007801c83bf003c0ef403198fa00c465d41f9844a034a0f6c9fb000a25a20d6c501000a163a0c2cedd153211fc5554043830a010c1558267004206b20c2c0430556099c28e404380860614155826704c2008432c81ed1a72078615b908480870614155826704c2008402190b119f207b41098c86835708245c04043830a0aac1338241004215440218fd305c20d841b181ab059210ec1058cf883571f3467c4043801e0aac30282410042006c42282ab04d6099c30182410d16010c2c0818504c2189c0d582110c7a33e48ca8c8705ba33820d5c2ab04ce09042a8826108721904120868b096a18ec31e84c703c214e400782410042006c295861f006a01543bb40438aa20904010841503f20d840d581a905c2010c228849f03a909be73c8240846345e48cd88e0830b06142c084c88423190412041e197022cdc16e8b6a830b003c1558021003607843ad85c1066206140bc81d28417082429c8bb305d62cd2104cb3705d62ed20f0c24100420aac133826103c20b8416a815d0c3d07b66378cb505d6334a0f0c0212161076e0108fb08337096c6bf414f84161b9c10881e0825314147f040cd91f60334241848711e5033647d88ef09362b1a00dc01b019a20ac09487cf06861fbc0328bc5102104a600d8863003620ac06683531d0621a2063c5410a0a04a2053c0050fd1006e1a2814f019a150405380050fd2076c3e48507067a159c8cc875d0ed21ec46bd872907420e6c1548377120a006c06780e1018e1f740cd90fe83b700140f381e903b61f741b681cf1f4220cc40580cf0ff605fc44141db800a39e40df880a818f079c0f481da814f001440380c7014e031c066834503da0014104880a83db00141bd80a71015031e06680c70bda053e002880682071cb48be40c7800a1f72053c66b03ca07a41c98179066d02563798230810709bc47480d28037079c0f2858501ca0a7a00bca53000a264a009ca55000a2652007c01b0b12160c2bd8607001e004c2e7801710ce214c2fc8d34802f00142bd800f0026006c2c4860710121fe42fc80168027004c15f8082802f160c2bd85cf1a69003e2bd801b0b12181c007858d002e07640638273029e025400288090ff2179435980a70bf234ec3f580d31f9a195a04ac273001e005c00d80c70af61624303886710a61d1c3f9401b8026463c2a88083074e0eac00d8451093e076200dc01b029e004c8c782750a1a020c1d48447087a025430980cf02062024882875d1bb63c84312880c8207001403281031025006e0098551231e020c1d386b103b1)))) (q (q (ReplayFast.packedGroup 6 0x2cc06f889f1326126c8c2899681bf001407389971b8602cc0e789931222141c841801b0fce3f8406f40e7800a073c48880051326141c0058f390c4a263c24180e681bf263406f898a80d7126403541c1850a439a0bdd1a3032d027e0bd809e80af079402b41bf8c2209c20cbcfab04d90656110801a831b0e0c1b2821106d2073416b8208830b0b04333417f855a07ba0bbc179040d05862e48276820b084420d820881132a5400289b8810f2d345a98239171501c603489a080b7016c00e401f80e2007c0828089177901c6038808682972f9c5e98243178502461c3825480af024402b801c820b041436c801e828b304411c8c32820b1b64082411d91c20194451410b8a821d22084c0172222192c88487608203397c0b0819881ff04ac08f827081f70034010801b057a0074138811b013103660c581d8815715841a2409585be005a044c10101f62ee2038c0ff00e1021e5fd8109010d010e01090c2801b0364010834f01b20634021836706a6095c13382610042006c00b80ab021602545f5851d01121604191813d06420032044c04301561104010835304c2099c12b810b012a2fac00b851d00360bc419085c70b76188c2e2829f01120384255834f0a2606442044089828a02240c88409023a12aa0a2c143032e1d620a1c021069d025622284410042005c16f81430129042e02180ab088a1104133801702160b7c04a8021028719642668511069d042e12b826704c2005c0a1863d0215050e021835304ae099c1308021002e195c085c10b0a3902ae02183530156099c0108017190a314c17782e31a5e2fac66e410b86460c8415040c582160a92021c14304ce005c010804321620252044c11d03ad010e04481d3002e06340214095812a31cc0628ce282870904044825704c2005c1ae83632182010c0ea8323053e0a846f880e52049022604481430156099c00b80e101e612a406c81d9031a321462982e319b9050e1c7826104ae036419182a1053e03cc2f190c104de189a06cc043002d03161778c488157052c0a2835b02ee051405580e301b203142398499090e05fc0a1915d141105fe002874d139d05de0a280ab000a03644564145828a02ac00280d902fd051606c80c508e605dc6ac80f308da05120bbc14b0156038c06c80c50466457424d88b6829702ac07180d9018a11cc0a58177092206146ac8290830b05dc23b84910156001406c88a882ef02ac00280d9092622b20a5c0ab000a03640a58177091a26f20bbc0d90156052c00288ac8297124424482528157031406c814b015608c20a5c48f09262382055c14b032a4574055414b954645740ca40d9818a008400d80d902ee052c551835306ce26c41208185035d052e06c80c504ae0984071814a82ef0364062841d037e00140718479091605dc07089cf21c626f20bbc47302ee42b4504414b8482052c05141bf81b206fc2458a98837f0364062847308f242b455540d9891e03620c2c22521e1036612080c504c203648b7837501c2061424183eb0be2008400d801703a60e9c5f181c11399036612080c504c203640728374819b00140328a6f154e3b6c0f640c5819a076c062847304d6098400b82410086126c24a81bf01ca04cc0c8901303a506fe12982470522038c45188db037e0d4c20a8608848f3e4412342338936125445a40cd83b603340628473004206bc120835b1362105407187370145076e06280cd091e124c2458311115a26c44de80e31e2a0ed405140c5819a03140ed80d9891e120c1ac80d883b70d6c1888479139d041e07189b0818b11cc1358261002e0084062829d020e04cc16c8184820f0a8c1c48240818b03342f1825704c20e8c1198195000a0f142f1862705460654002826b04c2005c0108f61099603140ed8c3519a6041c45640c58936120c06280c711fd0a8e0ca80e30286126c24188b88467095c06685e304c20e8c31385c50b76170c239802101c208cc151851309d62222151c021002e0b642054195832a2aac24388e0832b126c24188dc828706542438142837f005c7c681c0830b061400283c482ef05dc23c819481b3123c2418a9e819b18942f18473002e00841518353037e036406682d980f60d3c02142a38042006c09e4233830a038c119819508fe2822119c495090628120dfc353080e03620caca1301c62aaa0bbca0d01c62a8a0a1c8bd01c62382081c5050205042e19282a281c7090473c800501c635c44ee40e381c609bc0028017037e277a071c0170c96440c00b40dba38e005a06bc1530039005e06b8021002d035e01080e301b600840718a5504de295c33d8e4b210a190c888875f1b76042c4628241037a035c2888641131228a40a1813f05b22932085c24101c600840858e7914ad042e01080e314aa44443ae8ddb02ee065479a810b0c26293c8b78a4c82ef0084071898881b7036c032898881c7001401083470482038c06d91211cf2265a071c241000a00841a385051b86040c44f40db8042279c002896081af141401086990cc2036c06b91050c3a1d841be873d210e249206dc021203a279a06bc9ed14d6389449940b3930e001452140718db22fec07b8c14809f29d400289a2808f013c023831100e202cc20a8e15094a3452059c04f000a011c18881e301c2001c01b8179071e001c105812d00e606146874071809e) (q (ReplayFast.packedGroup 6 0x2e4c5ca8d150bae144c1ec8bc10ba2132468d85a71a2e421452a85f90592293207ecc8319da1f340c5821717d103ee2be858b0c0e016a07cc5e7043d035e0208cc081970aac16540bb811621f411140ad984e1c3465d409983f2090204ac1070145021e4378425063a33ca040c00512da0ad40e788ac80b306441a74057819e082a025c2950525010e48a8065129100ee01d819f047900ee1f98964806b020400680170042090402182e102760d7c025803b02c609c401a82cb001a005c170835f04e20d7484f8283029d012e120801700860b841af808102760034320805709e60164025800d0042006c0ae81d3059609c415e811520fd0166010801b03aa385c19881d880af005c170835d06be020409d800d00b2075470b817903b20cd40ab828300ae09c202cc641002e0b841ae836106be020409d81ab001a012c25a80210036074c0b8851102ae43547d184f900b2021c07d852506060412025c1cf1c2e046c025408782ae035a040c0170a3a025431e82fc80e70cfc1a1891480cf26c4031c1091365012e01090cb06be2fbc0df40418d7a01040a28c2b06fe018a020c245046e345c656801706fe34ec03380410b0e012a033c2451a2e00840fb4063802e00840fb83810b0e0ea202fcab513660194818405b83c6079c041405382221e02028cad11a15013608e81d4803322bc00c88b080130024233404b99be0b9c62b4015802a239400288b0809317a42f18082805f201c0028862805b1d74094401983aa150400c80051e16228200cce17070a0064063800b060e0a3c4104019802a031c44a8307067a09f407c40158032238c08480148033005400b8005018e22ba00ac699062222b2001c003008a00bc0af80031b32006425a8015005900be001802d096a3d140f184410032366401084ed09ca102c449804a805b000c25a802f201a433c0168f4503c612ec05d80191b3200845a98aef0402083c59e402f800600bc6cc402d8006366401084b51e8a14b4291881908a9006600190cf008a12d47a285b503c614c425d85970336006412482f907f200b414282830bde45fc102402d8a6200b4145917f00b500b627684ef0091006625a8f450a5a148c2cb825b08a900561e68066800700b4010801516a600b4010800306120bfc00c804d16da17c40f981e3097208345c48b3d0b82082402882290bdd014614c86dc809b00b400182ff061213bc27886dd066601341468b4c809b00b40018309002a00845a98b6d005a000c17f8021061200640208b8b04d2086c27784f106661b74298852d09760a5c04c80ad17ad012e5a98b8d0c5a2e1a00ac02d003207cc00182ff0612078c124825d002a2a0c1624015802a13b4272840900060064298824904b601040f1852d0976014c00e828301310066016800306120c4c17f8019005f00845c440198b5205fa00ac02d00060c2417f82c4800700b400c830b09e200546b484e509da1014001802116a604c40ec4015800600b401080150fb62d4a00ac0190b660de4001802d003216cc01083e3170a2d4c5c5825b23a62be45a6845901162fb2001c02d00420f8c0f18003002a2d340258051103a2e241ff8b11170a2c0c5c58b87005e166441a84231eda1c0a025c02d0552019a00ac02d0552018c0334003805a006427284ed0812000c2d9802115f20e74010800315f20aa41349079002900f641a80fd00961e543834019807a006402f84ed09ca207c12d84090242297201ec02d007a00845a9403d803200b4010804d00e6049c0f184bb09da1394202840306e200f2039c4b505721ef2031c05f019501262e685ee807b01cc15e4019805a019c01e84b5005a008427284ed00c6102402f801900920b4412e4063805a018c3ed806780420202031c02d00be008425a803d003201265c5804915f100f60168021009900b6016836d03c600f4016803709da13948cf840300c6094403385310a5a12ec27881d900ea007404c8061061e0752033c5310a5a12ec039811901320072031c4b9096a196c0168037219200f4031802d006e078c25d823500ce01d4113801c80cf018c5a984b503c20d3c3e68b7a805b1394276840900be46cc27284ed0812018c0338baf005a2d5a031c05f09da1394031840502620754298852d09e212a407982892139018e27684e5006e467c201812f00c642ec29884f11b9e0742031c0370a620db4124852d007a078c25d8075003a0264141823b0a5e12e427784f1050e0594846403d89da139401e881f04b60db4204403d807a13b427281fd09da13948cf84030246017c52e826521ba2d4c5c784b503c1017e0e1805f074a017c0e1852d0a460dac22b405f83860534251852d0a46017c22b8021065e07340314015971600545a9405f829a111c01081c309460cbc02f8086839b2be411b8b52838714b429181c308ae00345c941c3829a128c0ea826504b62d4c15b82b90239053629684ed0a4613942278451080a100c1b8826881cf05648eb405b89e213b425d805a81bf2624005c8c7000a265c0058d7112c1002e00280df113e002c70b80cf01ce265c0a689111326126c80f875d038620cc4c7414d800a039c4cb800b1c2e033c06f889f0692404c723898e81cf002c70b81a9002e1dc2005c0e7000a002c27d898e8017001406f889f1326126c073800b1e72184c0a640e7800a) (ReplayFast.packedGroup 6 0x31607680fe8123144c00540098122002412a40498092042404181ab02260314041857f0992321c67c82131999044e7ed811306cd06ae041857f099200a20a5c119010606ac0a58093023e0e820d5c05d000d069e07a832e82430a2c09041a5955600144e7419b861606d20cbc1190b5605120c9c7c703a5051608c90c50211050e0a2808082770f5c005410585de041200cc143003205f40ec410b821604ea0a1c17503a903ee7d7800a810f0ddc356404d810e03ea00cc04d000a0062001c4b500063632010c07b001500360a1800d0db600820c6c99f000a29c20bfc4151eaa002a0bdcf571d8905d60ba911d069a1dfa0bac38d105244ea0b7c1f10231059609481090b5e181a044cad102c901ce2fc80228017002c1318073000a0224378899a8113022403980051cf22702005c1bd011201cc00289c1137e13ec005410b85620692044c16f00e702244d4807304c61dac3af8dd302ea2a6c0bd8a4b02fe29b40d38681224a3ee40c98a9702162a4a0bfce79067a1c4454e417b8ed61d7c6e987bf1d0629b473c8a9c82eb01cc0e9416f800a26fc002816f0112150430e8f0b06ee0df44cd82630016073c079909e82df05d4002899b203a05ba0bac0052386245a0b7ce9904c5022654c80051379002e131800b000a022488e89c0811300144de85411e163a644cd400b800a26f42a0816d01122704063800b069a3c2c30e899b06ee071c78e4089800a26f40b789bb0a2212d40b68561011219ac1f081cf071a094c19c872d1e4d05be002816f1cf2266a0b7c649000a390c4de41658bfe008a080c38f00c500de1d78100806700cc01b811882c70eac4d940ed81da0bbc057411b9b0a046a09dcd71037a075409d82cb000a07741c18950827700141bb865d059607e419e87850766132409d40fb99e233dc214886e8003000407d405180020142056c0010159016e000805a809300040244139800204e20b0c0010319052e000814a80630004018415f80020e6a0abc00103bd053e0008318801f000400740d38002034a0a6c001036500a60008028828b00041cb414380021c2a09dc001073104d6000817a825f00041ab4129800208d2091c0011c71048600088f0823b0004468411b800246d208cc00102c1045600083648223000420c41098002065a083c001184d04160008d0c8207000468341018002341207fc001190503f600081c48107000404140ed80023142071c0011899036e0008b9081b3000465d40d7800230aa065c0011a2903260008c98817700045f440af8002346a04cc245004502562fd8022811b0004676408b800233048e88c2a810300046604073953201944d4406f800204d2033c3472295018e0008d0280b3000465440418002339a01ec0df0016019452940358002097c66040278002009a00cc0191159008e0008d16804300047f8401b80022e4a00bc0011a1d00560b780550331001e0008006801b035c000c01b002a073c0a180210046005c01a8073003600540de809919420aac0068cfb00022f7c01e80e1187500d600a81cf0035008600d8015039e008c010801700e60d3c1558cb504b200d201ec08d0079008e00d80210efe06ea00dc01b002e008c4b2809504820f240638e7901a1008e00d80e300cd006e120801b004239e40d7401b82120f2400b876b0ebe359475787610e7a001408485050036008480e8f5f027e090455885111cf204343308d9901fa391200dc2ab002a006c165804080370aac00a809b0182006c00b80a303da14147f0875f1ba6422c1e4401b904a001400b819d037236ec377875f0f421dac55a846305a500560ea82411c2e090401081d500b206ec00a81d902da06f400d8017019e072c03189b113b6277419f864b004619844ea901301da27844e7830f026e02044e380db0b3e11ec208871f09aa3d9a031c02103aa01640dd801700c60cfc01081d500b206ec03181030029016608281d48003000403780af055601640458035806a33e2057c08b00b20aac0578035190d02be155801705d2022c02c803518a9022e10e800180020084045919f1861022e00080591846005c0108c0905d20b745fe8c1b0276057202cc02100b1010604c804080df047c06c404180de0102000c00101160322000c08b0002005c05780d905bd02be057808b019618f406c80210482195c1a885b10202003404c801719f6328467a8c4b0bba02ea065c02100b2022c000801701b21472057c0010132026c037832f0117022c0068001013203fa045c00101360264065806e8083003413840018136008411d8037233e010400690ab1b320444045810701ea34d40578000820f008401b90ab013608ec8cf80d900b2041c00b8d3905da3152000c0010d8e1b2c6c386c1022a3482045c08b013608ec01080c901fa041a045c111006e00846cc90ab013608ec020800d233e03d404580af825a21d2045c08b001a348401580af0d8e1b2c6c386c11a6a045600b85dd1a8634e2088c021233e02646554041804207fc02041078132008465a8ca1046e0034138919f19f1010604c8041199e0b6c60c410580421dfa04cc2ab0131011e0e9804703b103f619c80fd02030d0400b40fd800a33b43e68171020a03f40808d1b05da31440ba8d148203040472f85111aee0b9207ec00519da1f340828c8305d203f4628410582e2))) (q (q (ReplayFast.packedGroup 6 0x1a2012c17d021a0d2c00990a10146001442e817d009e00940a38aaf007a0e3c88e87c702e614a40468033019200d4023819a806705e41c7820104060c3c07d806d019602ec7ff85a30065013e09580068083126400b403b8882004201bc093205500b619e800880330e0c004c00902fa013c02080190fce1d8439e8735002615041a48e37203a00b47ce8661014e01c406a8413011d00b628391050ec21cf41a486490ce100660208009009e00640c684831156386a00cc04f0012006401680410a0e029c0b3917d0ec2387c0c1402d827600640538041009e0394085803708d6184c3128415011e0344647802c803300240be8019031a04ec01d810d02150066004817d0f8e14c40bc8561009e120c70d875d1bb601dc00c84f90cd6023c79a8012803300240be87c70a6e021402784831c361d743a285350a520e3c0b9817900b60f3c06c830f1bea0344088810d003202fc22840858c26186479c808e80ef013c0048e1b0ec61df402080dd00e214f40db9131239a038430991b9011d015e20a80f480830024027899900ca40a201dc1ab01e64292004c04f019e00248188041016601944cc803b011e031c009404180ca26640048041001e01c415a834720b900ee0208009002600ec27d818d1e4e1d8439a866b02da231c754834d02ee02447b2404180b600ec020807100ae0e4c0b88df1118e0644196818480af0104038803b00ca266402d808f0322004c06380b30cfe07d432184cf010a14a416a40418082023c3d78012809b01d41874041801200ec03289991a8e1da436b87610e6a1cf40b8805d00b60e4c05084fb031a121415a8f49021e01d403c8056807740c400440378276042c237400f8a220622004c00700ba008400780b3001211cc0278503006e034483d87610e7a1cd48d240378012008402e819d009e06340bd87e68013002400780b3009e008403b811f0322062c01b90c9221d00de24a80408013013c068800f0166008424480370676047c03b812b0322062c09a80410012366402640378042140c068853f091215943af8dbb1332019401d8e0b01a2003c0598021133203a4539851100ca029c281853f091215943b0873d00ee00dc082864309a2054c0ae4105a1da02ca01bc4890a0600446cc85b10b5a053c0828f5e801f008403b805d036626640958117025a047c027850321521d7c3b0873d0e6a06d40688489006e004c3ba81b9002215d42bc85ad001d06e68e486431cc500de2448a7302be00da0dac5031d8a063420a8a2f08d506ce0278021025604b415b8495228a3312043c08701c2074a0d5c0f31bad03d609d846a80ff03d403f409d81ea02720b1c0f502c5043607a81d88033043400c410b82160062010c02100310306060801883530b2c00c40bf817e00620cec49f0031049e0938018826304c400c412b82560062096c12d00310396072801881c3038400c40b7816e006205ec0bd0031047e08f801882eb073c00c407780ee006208bc1170031012e0f3804a82d308fc63a4089883a02220abc11502ad02a603280a882c70f8c255416187c60f2a0afc3e3078d002e202800a82930fdc005413387f2002a089c3b7001504461dc800a821b128c005410b8942002a084c3f10015041e1f7800a82030eec00540ff8802002a077c3fb001503b61ff800a81c70fd4005407580ea002a03cc07900150376287800a81b30f6c00540d194de00144ce40cf926e001448940a785ee27ba047c08f14f1016e053883c801f016c00740ab87ba3ea2054c0a9033a02ac00386e903aa026c095800c81570e0c06982d703f2044419e80a90a0a074c7da8300815339e428285430ace1d7c6e980d1002636b461b8643000a001c2a481d30316394a050c6490025026613f81fa803f007c043c1330031010602080e2801316bc004407b89e2232a02fc48308f22a8a017c0d90132041a00dc371000d004e00d8005156a01ec086801b000a00bc032854307921e2c53b808700be006480e822f00260c1c11680dc810f006c002807b021a01941e485430f160e0c53b407b918e006c00280a1069a19ac1c88171066a080474782cd005e0cb4043851302c60f240ce8ab51be214bc33c81851b4e2ac41f58873154a017c356801903820a6c03d84a305d604ca043c3910cd61ab400580870036001402f8019231a0fac1e88ab5092a150c28185670ec61df43b0873502c60f24309901d1dc6093c1a685d7043233e2043c01b000a2a94043801b000a2ad400584950a86140c2b387690dae0abc00c80a10a2205642eb81b1025a34a2050c01b000a058c05040878cd6006c0028ab5001612542a185030ace1d8439a875f1aca058c1e4819d005e2ac4438882f106e3d340a483eb0c8604fc4a5834d1d3a08ac17d8a77059e02a40f9827307ca021c6f3401b8036002c080810d136602ac00c80cf0792276c24b9185134a005c076901307d503b622d84aa819f26cc0808d71021902ae080810d136603b40e789db02160f2200dc101021a26cc00d83c906fa276c0b48ec6803703b428980cf003602aa067c101021a198407689db039e00644d9802f01de037c3a1833f134a36e47d081a9202605844eb80cf07d615e4198848506020dbc29380fe820304040ba83c8820326cc3788e79134903fe848815e81db1d544d989a503a62264086837b0201) (ReplayFast.packedGroup 6 0x5c33885f909261dea00fc0090351005e00e80098576002424d8347073e0ddc80f87630efa1d8439e8505077e18d433a86130cbe19843568028802b002c0094009801200ac249866b07221ab43128015002d002600482bb11ea02e2004c02b0026022400480b90e82069400f9030801300d400440038006065a016c00302c9000600180008057000c1ad4029800601e2013c0030609008600191b2803b000c038400f80061d92006c00303d9002e0018ad10129001600c802080070014001804100060014005800d00cd002e8188002800f00b40424005801e001c00580050186000c00e807f00ba0aa404d847302c603c430980530c690076003800b000a096c12680270186000c048810900520074818402981da01d403e8138803b0a04141801d006d009e08680028013009c004402580a20022011c09f001100860698008803f404c004401b8d120022008c2d70011003e00182b90101002e002800f00160d4c00885a9019500460128118801f0014007800b06a6068c0018dd72061002e005806100060434002800f083a022c081800701ae0a0413d802b0322047402c825d011e008a005c0030016004400ac163000e03b40654011810a001400780032062043441980f3024a35440458007034609740c5801e8017000c818800b02c6105407980ab1ffe032a005c003021a40c4034800b02da0014007804303ea0c5c196815505e2068c163400b869a0432002c00700220dc403285f100160012008c065001600cc018400b834e000a002c003056600142238cc88007000c0968006800b02b436d802e8007032c01485a3003603040d48015099245146c585bf0b82000c00280390016021c0e980ff002213e2005c0910042002a01cc5230a5a114200dc04f0052006c019c5a3043e03e402440298052047c003402988a6063c00340158b7a1742001c0030352003c00a84990926121c24d835b02fe0692013c123206100560078016802303840e482a68007003c18f800f002245146cb800301de009a008c5ad0b4e0c6a007c00300220524099806f001e004408380e3002a0a0c13c8281005200cc08680378ac205b47d084f900120cac0974033a062003a014c015001e40c400ec283050201ea00ac003002204cc0a48028801f000c007401180060044007c131029a003a008c003206200e400a801d02be058400884430afa00cc07e4015806e000c01f809d088210dc0a680fd04fa058c05585d3002900e601c83c1013900e604e801d002240c4001844301fa079c019c27d006500de08680030072062c0c8801d002200dc2d88f3b01fa09f401c8003021a062c0c880370b62007479d80fd0022065481880338066058a01bc51d05e60212019c27b0131007e08d80c48023000c0a68010803b16b401d4015986230fc07b8bf680230464041803f006d003e0938131023216b40a2400380063662002cb9f16b218b45d84003800a003c0f180030b6a01140088f4502b2010a007c0031e8a00142da8045002200cc0074005802a0014046401580063d140cd85290325000e0018899008d000e003818b03c6000c02180070066000e00a85b5008a05842678643000e017419e8009042a000c1d68013003a007c284805d016a0f3c1f487350bb21d843c791110ce20d1c03b401f8a12197c33781750f0e1e3c3c88d7b0bb2381c1f4911109c201dc6e880a2803b16d4022850900be085400183ad00fe015432f866f0f1e176403540158b6a01142a881610892112c21f8015003a00840d48129012e007a00ec0170936121c0d280eb00ad00562da80450aa2058400a8021000d00562da80450aa2058421f852903c6007400a903102a20134033401d83c60bd4194803d000d00562da80450aa20584224843f0a52017c0f1903102da066401e900d003a0054194401d8096474c18d40158aa216d4022805f206205b40cc900d0892112c21f8129024240c4294804503c602c42258449025216d4022855102c2017c10a800303c60a04166801d007a061c00a4067802e126c24381a4800b0014033408f800a05a2042c00501bd01e600281a080ef00144d84071800a26aa036c005136901a60f481e7022a04bc0044065812a004a02fc0910a22058201ec0790079016e05e816e80a30e2c0ab404d866e015a01ec075003900d60fc8008804b09f407e400d81e6015a002c005004a00d40198006800b00f40128035000a0d540b6800d001205ac1618155008500360128035007a00141aa8013001a237c09f804382da02440d881f5071e01e4026403d801a12f432c80130c9202ba01ad145019500ce8188020804b00940028032801b0094002800d0067010c0e9400d800a00cc557800d118e00340028035001200f45518013033e001406d845d08562aaa01ec00d000a2174218813c806b05640068511000a21741c5815b1aae189423e8aab086212dc329805f035a0dcc268805120760402006c005156e00d405181af0026003c1a690310256417c0f5800d005900d60dd817502da001455b885d002600d4419816b15560b0c3a08137154500d600980050012135c551855101ce092c1d68113064e289a019c0330a2201a2019c065000a141400980330012428c0c0916b0c8604fc03480351c22149c2a481411be2033201ac0a9014a0022012c17d004a01940e940338152)) (q (ReplayFast.packedGroup 3 0x24000800b006a06a40028011001e006c15f866b0aee008c01680bd0049003e00e8019000e0034007837d00c5001e00e80090002002c0d4838f0285000e000808d068e01dc2a5848f0ad21d7c6e98fb90a96123c2b4875f1ba6002c84580068003000400a801f002d0006001801300020ce404082b7003a01dc2fc854b091e15a469d8f9f0ec6192c330877d010a01b4357834d0c2636ac0e940178052000e01080ca800300bc00080cb0b4a190c19c8021228a37042e8801701ba12d47b085bd0b7e0854185814b09f2000c02d80b704e900be32183390196004c0108017012a06a2014c01300e6007200bc2b90026) (ReplayFast.packedGroup 0 0x10006004a000c013003a0004003800d0bda00aa000c027003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24628 : (runProg 6 (evenMask 217) (s24628,get4 s24628 0) p24628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h56 h60 h64 h78 h80 h84 h87 h91 h96 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s24628 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4168 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z5275 u96 96) u126 126),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1883,Z6934,Z1883,Z1883⟩,Z2759⟩,⟨⟨(R Z191 u84 84),(R Z4656 u112 112),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1179 87),(R Z5727 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2056,(R Z7459 u30 30),Z2056,Z2056⟩,(R u45 Z3115 45)⟩,⟨⟨Z363,(R Z4889 u112 112),Z363,Z363⟩,⟨Z1342,Z6126,Z1342,Z1342⟩,⟨(R u43 Z2246 43),(R Z7772 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3517⟩,⟨⟨(R Z588 u16 16),(R (R Z5097 u78 78) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z6568 u64 64) u128 128),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,(R u113 Z2512 113),Z3831⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4340,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1065 u23 23),(R Z5454 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1953,Z6997,Z1953,Z1953⟩,(R u87 Z2831 87)⟩,⟨⟨Z260,(R Z4757 u78 78),Z260,Z260⟩,⟨(R u87 Z1196 87),(R Z5762 u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2082,(R (R Z7596 u64 64) u128 128),Z2082,Z2082⟩,(R Z3235 u64 64)⟩,⟨⟨Z391,(R (R Z4919 u78 78) u126 126),Z391,Z391⟩,⟨(R u91 Z1387 91),Z6306,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u45 Z2312 45),(R (R (R Z7826 u52 52) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3615⟩,⟨⟨(R u45 Z634 45),(R Z5142 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6674 u52 52),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2532 49),Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4516 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R Z5502 u112 112),Z1107,Z1107⟩,⟨Z1981,(R Z7193 u30 30),Z1981,Z1981⟩,Z2942⟩,⟨⟨Z289,Z4807,Z289,Z289⟩,⟨Z1254,(R Z5797 u112 112),Z1254,Z1254⟩,⟨Z2176,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2176,Z2176⟩,Z3328⟩,⟨⟨Z460,(R Z5012 u96 96),Z460,Z460⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6374,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u45 Z2332 45),Z3677⟩,⟨⟨(R Z747 u16 16),(R Z5164 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1775,Z6758,Z1775,Z1775⟩,(R u113 Z2605 113),(R Z4032 u112 112)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4581 u96 96) u126 126),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1136,(R Z5638 u112 112),Z1136,Z1136⟩,⟨Z2018,Z7411,Z2018,Z2018⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u87 Z334 87),(R (R Z4863 u96 96) u112 112),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1311,Z5895,Z1311,Z1311⟩,⟨(R u43 Z2223 43),(R (R Z7731 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3434⟩,⟨⟨Z509,(R Z5060 u78 78),Z509,Z509⟩,⟨Z1498,Z6510,Z1498,Z1498⟩,(R u109 (R u107 Z2421 107) 109),Z3760⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5214,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,(R Z6848 u30 30),Z1833,Z1833⟩,(R u49 Z2700 49),(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4184 u78 78) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z991 20),(R Z5280 u112 112),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1887,(R (R Z6945 u64 64) u128 128),Z1887,Z1887⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z4704 u112 112) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1183 87),(R Z5738 u112 112),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2060,(R (R Z7485 u64 64) u128 128),Z2060,Z2060⟩,(R u109 Z3147 109)⟩,⟨⟨Z372,(R Z4897 u112 112),Z372,Z372⟩,⟨Z1347,Z6178,Z1347,Z1347⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7782 u30 30) u52 52),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3525⟩,⟨⟨(R u80 Z597 80),(R (R Z5117 u78 78) u96 96),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u87 Z1612 87),(R (R Z6582 u30 30) u52 52),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2516 113),Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4368,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1072 87),(R Z5465 u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1962,(R Z7005 u30 30),Z1962,Z1962⟩,(R u56 Z2843 56)⟩,⟨⟨Z267,(R Z4761 u78 78),Z267,Z267⟩,⟨Z1201,(R Z5768 u96 96),Z1201,Z1201⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R Z3260 u128 128)⟩,⟨⟨Z395,(R Z4935 u126 126),Z395,Z395⟩,⟨(R u91 Z1395 91),Z6322,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2317 109),(R (R (R Z7836 u52 52) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3619⟩,⟨⟨(R u109 Z660 109),(R (R Z5148 u78 78) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6698 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2552 113),Z3883⟩⟩,⟨⟨⟨Z88,(R Z4536 u112 112),Z88,Z88⟩,⟨Z1122,(R Z5606 u126 126),Z1122,Z1122⟩,⟨Z1986,(R (R Z7247 u64 64) u128 128),Z1986,Z1986⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z297 u78 78),(R Z4833 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1279,(R Z5823 u112 112),Z1279,Z1279⟩,⟨Z2201,(R Z7678 u52 52),Z2201,Z2201⟩,Z3378⟩,⟨⟨Z472,(R (R Z5016 u96 96) u112 112),Z472,Z472⟩,⟨(R u60 Z1432 60),Z6390,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2336 45),Z3688⟩,⟨⟨(R u80 Z756 80),(R (R Z5170 u78 78) u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1780,(R Z6797 u30 30),Z1780,Z1780⟩,(R u113 Z2616 113),(R Z4050 u78 78)⟩⟩,⟨⟨⟨Z159,(R Z4586 u96 96),Z159,Z159⟩,⟨Z1140,(R Z5646 u112 112),Z1140,Z1140⟩,⟨Z2043,(R Z7425 u30 30),Z2043,Z2043⟩,(R u107 Z3042 107)⟩,⟨⟨Z341,Z4870,Z341,Z341⟩,⟨Z1321,Z5982,Z1321,Z1321⟩,⟨(R u107 Z2229 107),(R (R Z7736 u30 30) u52 52),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3454⟩,⟨⟨(R u43 Z530 43),(R Z5065 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1515,Z6526,Z1515,Z1515⟩,(R (R Z2459 u16 16) u64 64),Z3764⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5241,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1861 u52 52),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z1861 u52 52),(R Z1861 u52 52)⟩,(R u113 Z2720 113),(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4214 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z997 20),Z5292,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u45 Z1892 45),(R (R Z6970 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u65 Z221 65),(R Z4708 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1187 87),(R Z5746 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2064,(R (R Z7511 u64 64) u128 128),Z2064,Z2064⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z379 u16 16),(R Z4908 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1352,(R Z6198 u30 30),Z1352,Z1352⟩,⟨(R u107 Z2272 107),(R (R Z7787 u30 30) u52 52),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3560⟩,⟨⟨(R u80 Z608 80),(R Z5121 u78 78),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u113 Z2520 113),Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4440,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,(R Z5472 u96 96),Z1093,Z1093⟩,⟨Z1967,(R (R (R Z7030 u52 52) u64 64) u128 128),Z1967,Z1967⟩,(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩,⟨⟨Z271,(R Z4767 u78 78),Z271,Z271⟩,⟨(R u56 Z1216 56),(R (R Z5777 u96 96) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7643 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3317⟩,⟨⟨(R u80 Z399 80),(R Z4981 u96 96),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u91 Z1409 91),Z6338,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2324 109),(R Z7843 u52 52),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3639⟩,⟨⟨Z689,(R (R (R Z5152 u78 78) u96 96) u112 112),Z689,Z689⟩,⟨Z1754,(R (R Z6708 u64 64) u128 128),Z1754,Z1754⟩,(R u113 Z2556 113),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4558 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1126,(R Z5611 u96 96),Z1126,Z1126⟩,⟨Z1991,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1991,Z1991⟩,Z2982⟩,⟨⟨Z305,Z4853,Z305,Z305⟩,⟨Z1286,(R Z5831 u112 112),Z1286,Z1286⟩,⟨Z2205,(R (R Z7686 u64 64) u128 128),Z2205,Z2205⟩,Z3392⟩,⟨⟨Z488,Z5030,Z488,Z488⟩,⟨Z1466,Z6454,Z1466,Z1466⟩,(R u109 Z2360 109),Z3715⟩,⟨⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R Z5176 u78 78) u126 126),(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨(R u43 Z1789 43),Z6812,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4084 u96 96)⟩⟩,⟨⟨⟨Z172,Z4600,Z172,Z172⟩,⟨Z1144,(R Z5710 u96 96),Z1144,Z1144⟩,⟨Z2048,(R Z7435 u30 30),Z2048,Z2048⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨(R u87 Z345 87),Z4877,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1333 u30 30),Z6002,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2234 107),Z7748,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3460⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z5072 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z6542,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,(R u49 Z2499 49),Z3773⟩,⟨⟨Z926,Z5260,Z926,Z926⟩,⟨Z1870,Z6870,Z1870,Z1870⟩,Z2734,(R (R Z4151 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4234 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1006 20),Z5302,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z1931 109),(R (R Z6981 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2795 56)⟩,⟨⟨Z244,(R Z4749 u126 126),Z244,Z244⟩,⟨(R u87 Z1192 87),(R (R Z5756 u96 96) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2068 56),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3211⟩,⟨⟨Z386,(R Z4913 u78 78),Z386,Z386⟩,⟨Z1356,Z6218,Z1356,Z1356⟩,⟨(R u45 Z2301 45),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3595⟩,⟨⟨Z615,(R (R Z5138 u78 78) u96 96),Z615,Z615⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6634 u52 52),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u49 Z2528 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4468,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1099,Z5487,Z1099,Z1099⟩,⟨Z1972,(R (R Z7117 u64 64) u128 128),Z1972,Z1972⟩,(R u49 Z2902 49)⟩,⟨⟨Z277,Z4777,Z277,Z277⟩,⟨(R u56 (R u20 Z1220 20) 56),(R (R Z5788 u96 96) u126 126),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7654 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3324⟩,⟨⟨(R u1 Z414 1),Z5006,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z6358,Z1413,Z1413⟩,⟨(R u109 Z2328 109),(R (R (R Z7848 u52 52) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3658⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5158 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1770,Z6719,Z1770,Z1770⟩,(R u49 Z2588 49),Z4016⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4566 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,Z5626,Z1132,Z1132⟩,⟨Z1995,(R (R Z7292 u64 64) u128 128),Z1995,Z1995⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z323 u23 23),(R Z4859 u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1305,(R (R Z5855 u112 112) u126 126),Z1305,Z1305⟩,⟨(R u43 Z2214 43),(R Z7703 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3412⟩,⟨⟨Z501,Z5046,Z501,Z501⟩,⟨(R Z1489 u30 30),(R (R Z6492 u64 64) u128 128),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3741⟩,⟨⟨(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112),(R Z5182 u78 78),(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112)⟩,⟨(R u107 Z1818 107),(R (R Z6828 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z4118⟩⟩,⟨⟨⟨Z182,Z4628,Z182,Z182⟩,⟨(R u87 Z1175 87),(R Z5716 u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u56 Z2052 56),(R Z7453 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3105⟩,⟨⟨Z356,Z4883,Z356,Z356⟩,⟨Z1338,(R Z6066 u30 30),Z1338,Z1338⟩,⟨(R u107 Z2241 107),(R (R (R Z7762 u52 52) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3467⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5093 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1575,Z6558,Z1575,Z1575⟩,(R u113 Z2508 113),Z3826⟩,⟨⟨(R Z931 u84 84),(R Z5268 u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1876,Z6889,Z1876,Z1876⟩,(R u56 Z2748 56),(R Z4160 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4170 u78 78) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5276 u96 96),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1884,Z6936,Z1884,Z1884⟩,Z2770⟩,⟨⟨(R Z192 u84 84),(R Z4676 u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u87 Z1180 87),Z5731,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2057 56),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u45 Z3121 45)⟩,⟨⟨Z365,(R Z4892 u126 126),Z365,Z365⟩,⟨Z1344,(R Z6134 u30 30),Z1344,Z1344⟩,⟨(R u43 Z2247 43),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3521⟩,⟨⟨(R Z590 u16 16),(R (R Z5100 u78 78) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z6570 u30 30),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R u113 Z2513 113),Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4348,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,Z5456,Z1067,Z1067⟩,⟨Z1955,(R (R Z7000 u64 64) u128 128),Z1955,Z1955⟩,(R u87 Z2832 87)⟩,⟨⟨Z261,(R (R Z4758 u78 78) u96 96),Z261,Z261⟩,⟨(R u87 Z1197 87),(R (R Z5763 u96 96) u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2088,(R Z7597 u30 30),Z2088,Z2088⟩,(R Z3236 u64 64)⟩,⟨⟨Z392,(R Z4920 u78 78),Z392,Z392⟩,⟨(R u91 Z1388 91),Z6310,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2314 109),(R (R Z7829 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3616⟩,⟨⟨(R u45 Z637 45),(R (R Z5143 u78 78) u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6682 u52 52),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2549 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4520,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5598 u96 96),Z1108,Z1108⟩,⟨Z1982,(R (R Z7201 u64 64) u128 128),Z1982,Z1982⟩,Z2946⟩,⟨⟨Z292,Z4812,Z292,Z292⟩,⟨(R Z1275 u27 27),(R Z5802 u112 112),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2177,(R (R Z7666 u64 64) u128 128),Z2177,Z2177⟩,Z3353⟩,⟨⟨Z466,(R Z5013 u96 96),Z466,Z466⟩,⟨(R u60 Z1429 60),Z6378,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2333 45),Z3679⟩,⟨⟨(R Z748 u16 16),(R Z5165 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1777,(R Z6784 u30 30),Z1777,Z1777⟩,(R u113 Z2612 113),(R Z4044 u126 126)⟩⟩,⟨⟨⟨(R u20 Z151 20),(R (R Z4582 u96 96) u126 126),(R u20 Z151 20),(R u20 Z151 20)⟩,⟨Z1137,(R Z5641 u126 126),Z1137,Z1137⟩,⟨Z2020,(R Z7414 u30 30),Z2020,Z2020⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z335,(R (R Z4866 u96 96) u126 126),Z335,Z335⟩,⟨Z1315,Z5962,Z1315,Z1315⟩,⟨(R u43 Z2224 43),(R (R Z7732 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3437⟩,⟨⟨(R Z510 u78 78),(R Z5062 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1499,(R Z6514 u52 52),Z1499,Z1499⟩,(R Z2456 u64 64),Z3761⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5216,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R Z6850 u30 30),Z1837,Z1837⟩,(R u113 Z2708 113),(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4186 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z992 20),Z5286,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1888,Z6959,Z1888,Z1888⟩,(R Z2783 u120 120)⟩,⟨⟨(R u1 Z200 1),(R Z4705 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1184 87),(R Z5741 u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u56 Z2061 56),(R (R Z7488 u64 64) u128 128),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z375 u16 16),(R Z4903 u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1348,Z6186,Z1348,Z1348⟩,⟨(R u43 Z2251 43),(R Z7783 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3553⟩,⟨⟨(R u80 Z602 80),(R Z5118 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u87 Z1613 87),(R Z6586 u30 30),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2517 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4430 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5467 u96 96),Z1076,Z1076⟩,⟨Z1964,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1964,Z1964⟩,(R u56 Z2844 56)⟩,⟨⟨Z268,(R Z4762 u78 78),Z268,Z268⟩,⟨(R u20 Z1212 20),(R (R Z5769 u96 96) u112 112),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R (R Z7626 u52 52) u64 64) u128 128),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 Z396 80),Z4936,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u91 Z1401 91),Z6326,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2321 109),(R (R Z7839 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3620⟩,⟨⟨(R u109 Z663 109),(R (R Z5149 u78 78) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6702,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2553 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4548 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1123,(R Z5608 u96 96),Z1123,Z1123⟩,⟨Z1987,(R (R Z7256 u64 64) u128 128),Z1987,Z1987⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z298 u78 78),(R Z4836 u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1281 91),(R Z5826 u126 126),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2202,(R Z7679 u52 52),Z2202,Z2202⟩,Z3380⟩,⟨⟨Z477,(R (R Z5019 u96 96) u126 126),Z477,Z477⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6394,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u45 Z2337 45),Z3708⟩,⟨⟨(R u80 Z758 80),(R Z5171 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1781,Z6800,Z1781,Z1781⟩,(R u113 Z2617 113),(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4588 u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1141,(R Z5652 u126 126),Z1141,Z1141⟩,⟨Z2044,(R Z7429 u52 52),Z2044,Z2044⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u87 Z342 87),(R Z4871 u112 112),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1322,Z5986,Z1322,Z1322⟩,⟨(R u107 Z2230 107),(R Z7739 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3455⟩,⟨⟨(R u107 Z542 107),(R Z5067 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1516,(R (R Z6532 u64 64) u128 128),Z1516,Z1516⟩,(R (R Z2460 u16 16) u64 64),Z3765⟩,⟨⟨Z883,(R Z5242 u112 112),Z883,Z883⟩,⟨(R Z1862 u52 52),Z6857,(R Z1862 u52 52),(R Z1862 u52 52)⟩,(R u113 Z2725 113),(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4216 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1000 20),(R Z5293 u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1913,(R Z6973 u30 30),Z1913,Z1913⟩,Z2787⟩,⟨⟨(R u65 Z226 65),(R Z4732 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1189 87),(R Z5753 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u56 Z2065 56),(R (R Z7530 u64 64) u128 128),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z380,(R Z4910 u78 78),Z380,Z380⟩,⟨Z1353,Z6202,Z1353,Z1353⟩,⟨(R u107 Z2277 107),(R (R Z7788 u30 30) u52 52),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3566⟩,⟨⟨(R u80 Z609 80),(R (R Z5122 u78 78) u112 112),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u91 Z1617 91),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u113 Z2521 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4448,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5475,Z1095,Z1095⟩,⟨Z1968,(R (R Z7033 u64 64) u128 128),Z1968,Z1968⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z272,(R Z4774 u96 96),Z272,Z272⟩,⟨(R u56 Z1217 56),(R Z5778 u96 96),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7650,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3318⟩,⟨⟨Z402,(R Z4989 u126 126),Z402,Z402⟩,⟨(R u91 Z1410 91),Z6342,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2325 109),(R Z7844 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3641⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5155 u78 78) u96 96) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1755,(R (R Z6710 u64 64) u128 128),Z1755,Z1755⟩,(R u113 Z2557 113),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4560 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,(R (R Z5612 u96 96) u112 112),Z1127,Z1127⟩,⟨Z1992,(R (R Z7282 u64 64) u128 128),Z1992,Z1992⟩,Z2992⟩,⟨⟨Z309,(R Z4854 u112 112),Z309,Z309⟩,⟨Z1287,(R Z5837 u126 126),Z1287,Z1287⟩,⟨Z2206,(R (R Z7687 u64 64) u128 128),Z2206,Z2206⟩,Z3395⟩,⟨⟨Z489,Z5035,Z489,Z489⟩,⟨Z1477,(R Z6458 u30 30),Z1477,Z1477⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3733⟩,⟨⟨(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R Z5177 u78 78),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112)⟩,⟨(R u43 Z1801 43),(R Z6820 u30 30),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R (R Z2677 u84 84) u120 120),Z4100⟩⟩,⟨⟨⟨Z174,(R Z4604 u112 112),Z174,Z174⟩,⟨Z1145,(R Z5711 u96 96),Z1145,Z1145⟩,⟨Z2049,(R (R Z7443 u64 64) u128 128),Z2049,Z2049⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u87 Z346 87),(R Z4878 u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1334,(R Z6010 u52 52),Z1334,Z1334⟩,⟨(R u107 Z2238 107),Z7750,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3462⟩,⟨⟨(R u107 Z551 107),(R Z5089 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z6546,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,(R u49 Z2505 49),Z3774⟩,⟨⟨Z927,Z5262,Z927,Z927⟩,⟨Z1873,Z6871,Z1873,Z1873⟩,(R u56 Z2736 56),(R (R Z4152 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4236 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,(R (R Z5305 u112 112) u126 126),Z1042,Z1042⟩,⟨(R u109 Z1936 109),(R (R Z6991 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2827⟩,⟨⟨Z247,(R Z4751 u78 78),Z247,Z247⟩,⟨(R u87 Z1193 87),(R (R Z5759 u96 96) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2069 56),(R Z7569 u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3226⟩,⟨⟨(R u80 Z387 80),(R Z4914 u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1357,Z6222,Z1357,Z1357⟩,⟨(R u45 Z2309 45),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3609⟩,⟨⟨Z618,(R Z5139 u78 78),Z618,Z618⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6638,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2529 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4513 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,(R Z5494 u112 112),Z1101,Z1101⟩,⟨Z1975,(R (R Z7136 u64 64) u128 128),Z1975,Z1975⟩,(R u113 Z2921 113)⟩,⟨⟨Z283,Z4778,Z283,Z283⟩,⟨(R u56 Z1221 56),Z5789,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7655 u30 30) u52 52),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3325⟩,⟨⟨(R u65 Z440 65),(R Z5007 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1424 20),Z6362,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2329,(R (R Z7851 u64 64) u128 128),Z2329,Z2329⟩,Z3670⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5159 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1771,Z6725,Z1771,Z1771⟩,(R u113 Z2602 113),Z4020⟩⟩,⟨⟨⟨Z139,(R Z4568 u96 96),Z139,Z139⟩,⟨Z1133,(R Z5627 u112 112),Z1133,Z1133⟩,⟨Z1996,(R Z7402 u30 30),Z1996,Z1996⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z324 u23 23),(R Z4860 u96 96),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1307,(R Z5856 u112 112),Z1307,Z1307⟩,⟨(R u43 Z2218 43),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3415⟩,⟨⟨Z505,(R Z5050 u112 112),Z505,Z505⟩,⟨(R Z1491 u30 30),Z6494,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3756⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5185 u78 78) u112 112) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),Z6833,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2682 49),Z4120⟩⟩,⟨⟨⟨Z185,(R Z4632 u112 112),Z185,Z185⟩,⟨(R u87 Z1176 87),Z5719,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2053,(R Z7455 u30 30),Z2053,Z2053⟩,(R u45 Z3108 45)⟩,⟨⟨Z357,(R Z4884 u112 112),Z357,Z357⟩,⟨Z1339,Z6102,Z1339,Z1339⟩,⟨Z2242,(R (R Z7765 u64 64) u128 128),Z2242,Z2242⟩,Z3488⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5094 u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1576,Z6562,Z1576,Z1576⟩,(R u113 Z2509 113),Z3828⟩,⟨⟨(R Z932 u84 84),(R Z5269 u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1879,Z6895,Z1879,Z1879⟩,(R u56 Z2749 56),(R Z4162 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4172 u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z981 87),Z5278,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1885,(R Z6937 u30 30),Z1885,Z1885⟩,Z2779⟩,⟨⟨(R Z193 u84 84),(R Z4688 u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u87 Z1181 87),(R Z5733 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2058,(R (R Z7478 u64 64) u128 128),Z2058,Z2058⟩,(R u109 Z3143 109)⟩,⟨⟨Z366,Z4893,Z366,Z366⟩,⟨Z1345,Z6158,Z1345,Z1345⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7776 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3522⟩,⟨⟨(R u80 Z592 80),(R Z5101 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1610 91),(R Z6574 u30 30),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u113 Z2514 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4352 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1070 87),(R Z5459 u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1956,(R Z7001 u30 30),Z1956,Z1956⟩,(R u87 Z2833 87)⟩,⟨⟨Z262,(R Z4759 u78 78),Z262,Z262⟩,⟨(R u87 Z1198 87),(R (R Z5766 u96 96) u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R (R Z2096 u112 112) u120 120),(R (R Z7600 u30 30) u52 52),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3248⟩,⟨⟨(R u80 Z393 80),Z4924,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u91 Z1391 91),(R Z6314 u30 30),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2315 109),(R Z7833 u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3617⟩,⟨⟨(R u109 Z657 109),(R (R Z5146 u78 78) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6690,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2550 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4532,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,Z5602,Z1111,Z1111⟩,⟨Z1983,(R Z7229 u30 30),Z1983,Z1983⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z294 u78 78),(R Z4828 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1276 u27 27),Z5817,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2178,(R Z7673 u52 52),Z2178,Z2178⟩,Z3372⟩,⟨⟨Z469,(R Z5014 u96 96),Z469,Z469⟩,⟨(R u20 Z1430 20),(R Z6382 u52 52),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u45 Z2334 45),Z3680⟩,⟨⟨(R Z749 u16 16),(R Z5166 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1778,(R Z6788 u52 52),Z1778,Z1778⟩,(R u113 Z2613 113),Z4046⟩⟩,⟨⟨⟨Z152,(R (R Z4583 u96 96) u126 126),Z152,Z152⟩,⟨Z1138,Z5642,Z1138,Z1138⟩,⟨Z2021,Z7419,Z2021,Z2021⟩,(R u107 Z3037 107)⟩,⟨⟨(R u87 Z336 87),(R Z4867 u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1316,Z5970,Z1316,Z1316⟩,⟨(R u107 Z2226 107),(R Z7733 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3451⟩,⟨⟨Z512,(R (R Z5063 u78 78) u96 96),Z512,Z512⟩,⟨Z1513,Z6518,Z1513,Z1513⟩,(R Z2457 u16 16),Z3762⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5236,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1858 u52 52),(R (R Z6851 u30 30) u52 52),(R Z1858 u52 52),(R Z1858 u52 52)⟩,(R u113 Z2713 113),(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4188 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z994 20),(R Z5287 u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1889,(R Z6962 u30 30),Z1889,Z1889⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u1 Z206 1),(R Z4706 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1185 87),Z5742,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2062,(R Z7503 u30 30),Z2062,Z2062⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z377 u16 16),(R Z4904 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1350,Z6190,Z1350,Z1350⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7785 u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3557⟩,⟨⟨(R u80 Z603 80),(R Z5119 u78 78),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1614,(R Z6590 u30 30),Z1614,Z1614⟩,(R u113 Z2518 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4432 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1082 87),(R (R Z5468 u96 96) u112 112),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1965,(R (R Z7021 u64 64) u128 128),Z1965,Z1965⟩,(R u56 Z2850 56)⟩,⟨⟨Z269,(R (R Z4763 u78 78) u112 112),Z269,Z269⟩,⟨(R u56 (R u20 Z1214 20) 56),(R (R Z5772 u96 96) u126 126),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R (R Z2101 u112 112) u120 120),(R (R Z7629 u64 64) u128 128),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u80 Z397 80),(R Z4956 u96 96),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u91 Z1407 91),(R Z6330 u52 52),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2322 109),(R (R Z7841 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3632⟩,⟨⟨(R u109 Z664 109),(R (R Z5150 u78 78) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1731,(R (R Z6705 u64 64) u128 128),Z1731,Z1731⟩,(R u113 Z2554 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4552,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,(R Z5609 u96 96),Z1124,Z1124⟩,⟨Z1988,(R Z7259 u30 30),Z1988,Z1988⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z299 u78 78),Z4837,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u91 Z1283 91),Z5827,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2203,(R (R (R Z7681 u52 52) u64 64) u128 128),Z2203,Z2203⟩,Z3382⟩,⟨⟨Z478,(R Z5020 u96 96),Z478,Z478⟩,⟨(R u91 Z1442 91),(R (R Z6446 u64 64) u128 128),(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u45 Z2338 45),Z3710⟩,⟨⟨Z776,(R Z5172 u78 78),Z776,Z776⟩,⟨Z1782,(R Z6801 u52 52),Z1782,Z1782⟩,Z2626,Z4080⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4592,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1142,(R Z5708 u96 96),Z1142,Z1142⟩,⟨Z2046,Z7430,Z2046,Z2046⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u87 Z343 87),(R Z4874 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1323,Z5990,Z1323,Z1323⟩,⟨(R u107 Z2232 107),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3456⟩,⟨⟨(R u107 Z545 107),(R (R Z5068 u78 78) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1518,(R Z6534 u30 30),Z1518,Z1518⟩,(R u49 Z2491 49),Z3769⟩,⟨⟨(R u20 Z894 20),(R Z5245 u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1863 u52 52),Z6863,(R Z1863 u52 52),(R Z1863 u52 52)⟩,(R u113 Z2726 113),(R (R Z4149 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4230,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1001 20),(R Z5298 u112 112),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u109 Z1918 109),Z6976,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2789 56)⟩,⟨⟨(R u65 Z227 65),Z4738,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1190 87),(R Z5754 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2066 56),(R Z7531 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u80 Z381 80),(R (R Z4911 u78 78) u96 96),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1354,Z6206,Z1354,Z1354⟩,⟨(R u45 Z2299 45),(R (R (R (R Z7790 u30 30) u52 52) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3589⟩,⟨⟨(R u80 Z610 80),(R (R Z5125 u78 78) u126 126),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u87 Z1618 87),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2522,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4452 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,Z5482,Z1096,Z1096⟩,⟨Z1969,(R (R Z7036 u64 64) u128 128),Z1969,Z1969⟩,(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩,⟨⟨Z273,Z4775,Z273,Z273⟩,⟨(R u20 Z1218 20),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7651 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3321⟩,⟨⟨Z406,Z4990,Z406,Z406⟩,⟨(R u91 Z1411 91),(R (R Z6346 u64 64) u128 128),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2326 109),(R (R (R Z7845 u52 52) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3654⟩,⟨⟨(R Z693 u16 16),(R (R Z5156 u78 78) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1756,(R (R Z6712 u64 64) u128 128),Z1756,Z1756⟩,(R u113 Z2558 113),(R Z4010 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4562 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R (R Z5615 u96 96) u126 126),Z1128,Z1128⟩,⟨Z1993,(R (R (R Z7286 u52 52) u64 64) u128 128),Z1993,Z1993⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z318,(R Z4857 u126 126),Z318,Z318⟩,⟨(R u91 Z1292 91),(R Z5838 u112 112),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2212 43),(R Z7688 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3397⟩,⟨⟨Z499,(R Z5042 u112 112),Z499,Z499⟩,⟨Z1483,Z6478,Z1483,Z1483⟩,(R u45 (R u43 Z2383 43) 45),Z3735⟩,⟨⟨(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),(R (R Z5178 u78 78) u112 112),(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112)⟩,⟨(R u43 Z1802 43),Z6823,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R (R Z2678 u84 84) u124 124),(R Z4104 u112 112)⟩⟩,⟨⟨⟨Z176,(R Z4616 u126 126),Z176,Z176⟩,⟨Z1146,(R (R Z5712 u96 96) u112 112),Z1146,Z1146⟩,⟨Z2050,(R Z7444 u30 30),Z2050,Z2050⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨Z353,(R Z4881 u126 126),Z353,Z353⟩,⟨Z1335,Z6014,Z1335,Z1335⟩,⟨(R u107 Z2239 107),(R (R Z7753 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3464⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5091 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z6550 u52 52),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,(R u113 Z2506 113),Z3813⟩,⟨⟨Z929,(R Z5263 u112 112),Z929,Z929⟩,⟨Z1874,Z6872,Z1874,Z1874⟩,Z2742,(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4248 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1063 u23 23),(R Z5306 u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1943,Z6994,Z1943,Z1943⟩,(R u87 Z2828 87)⟩,⟨⟨Z249,(R Z4753 u78 78),Z249,Z249⟩,⟨(R u87 Z1194 87),(R Z5760 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2076,Z7574,Z2076,Z2076⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z388 80),(R Z4915 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1358,Z6226,Z1358,Z1358⟩,⟨(R u45 Z2310 45),(R (R Z7807 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3613⟩,⟨⟨(R u45 Z622 45),(R Z5140 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6642,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2530 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4514 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,Z5498,Z1102,Z1102⟩,⟨Z1979,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1979,Z1979⟩,(R u113 Z2928 113)⟩,⟨⟨Z285,(R Z4779 u112 112),Z285,Z285⟩,⟨(R u87 Z1230 87),(R Z5791 u112 112),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2155,(R Z7656 u30 30),Z2155,Z2155⟩,Z3326⟩,⟨⟨Z455,(R Z5010 u126 126),Z455,Z455⟩,⟨Z1425,(R Z6366 u30 30),Z1425,Z1425⟩,⟨(R u45 Z2330 45),(R (R Z7852 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3672⟩,⟨⟨Z724,(R (R Z5160 u78 78) u112 112),Z724,Z724⟩,⟨Z1772,Z6736,Z1772,Z1772⟩,(R u113 Z2603 113),Z4026⟩⟩,⟨⟨⟨Z141,(R (R Z4570 u96 96) u112 112),Z141,Z141⟩,⟨Z1134,Z5631,Z1134,Z1134⟩,⟨Z2006,(R Z7406 u52 52),Z2006,Z2006⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u87 Z329 87),(R Z4861 u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1309,(R Z5862 u126 126),Z1309,Z1309⟩,⟨(R u43 Z2221 43),(R (R Z7722 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3418⟩,⟨⟨(R Z506 u78 78),(R Z5056 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1493,(R Z6498 u30 30),Z1493,Z1493⟩,(R u109 (R u107 Z2419 107) 109),Z3758⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5186 u78 78) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1827 107),Z6842,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2688 49),(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4644 u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1177 87),(R Z5720 u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2054,(R (R Z7456 u30 30) u52 52),Z2054,Z2054⟩,(R u45 Z3111 45)⟩,⟨⟨Z359,(R Z4887 u126 126),Z359,Z359⟩,⟨Z1340,Z6110,Z1340,Z1340⟩,⟨(R u43 Z2243 43),(R (R Z7768 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3491⟩,⟨⟨Z565,(R Z5095 u78 78),Z565,Z565⟩,⟨Z1582,(R (R Z6565 u64 64) u128 128),Z1582,Z1582⟩,(R u113 Z2510 113),Z3829⟩,⟨⟨(R Z933 u84 84),(R Z5271 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1880,(R (R Z6916 u64 64) u128 128),Z1880,Z1880⟩,(R u56 Z2750 56),(R Z4164 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4182 u78 78) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z990 20),Z5279,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1886,Z6942,Z1886,Z1886⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z194,Z4692,Z194,Z194⟩,⟨(R u87 Z1182 87),(R Z5736 u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u56 Z2059 56),(R (R (R Z7482 u52 52) u64 64) u128 128),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u109 Z3145 109)⟩,⟨⟨Z369,(R (R Z4896 u112 112) u126 126),Z369,Z369⟩,⟨Z1346,Z6174,Z1346,Z1346⟩,⟨(R u43 Z2249 43),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3524⟩,⟨⟨(R u80 Z596 80),(R Z5116 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1611 91),(R Z6578 u30 30),(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R u113 Z2515 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4364 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1071 87),(R Z5464 u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1959,(R (R Z7004 u30 30) u52 52),Z1959,Z1959⟩,(R Z2834 u120 120)⟩,⟨⟨Z263,(R Z4760 u78 78),Z263,Z263⟩,⟨(R u87 Z1199 87),(R Z5767 u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2097 u112 112),(R Z7601 u30 30),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z3252⟩,⟨⟨(R u80 Z394 80),(R Z4927 u96 96),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u91 Z1394 91),Z6318,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2316 109),(R Z7834 u52 52),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3618⟩,⟨⟨(R u109 Z659 109),(R Z5147 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6694,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2551 113),Z3882⟩⟩,⟨⟨⟨Z87,(R Z4534 u112 112),Z87,Z87⟩,⟨Z1114,(R Z5603 u112 112),Z1114,Z1114⟩,⟨Z1985,(R Z7239 u30 30),Z1985,Z1985⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z295 u78 78),Z4832,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1278 u27 27),(R Z5818 u112 112),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2197,(R (R Z7677 u64 64) u128 128),Z2197,Z2197⟩,Z3375⟩,⟨⟨Z471,(R Z5015 u96 96),Z471,Z471⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6386,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u45 Z2335 45),Z3684⟩,⟨⟨(R u80 Z755 80),(R (R Z5167 u78 78) u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1779,(R (R Z6792 u64 64) u128 128),Z1779,Z1779⟩,(R u113 Z2614 113),Z4048⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4584 u96 96) u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1139,(R (R Z5645 u112 112) u126 126),Z1139,Z1139⟩,⟨Z2032,(R (R Z7422 u64 64) u128 128),Z2032,Z2032⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u87 Z340 87),Z4868,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1317,Z5974,Z1317,Z1317⟩,⟨(R u107 Z2228 107),(R Z7735 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3452⟩,⟨⟨(R u43 Z519 43),(R Z5064 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1514,Z6522,Z1514,Z1514⟩,(R (R Z2458 u16 16) u64 64),Z3763⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5237 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,(R Z6852 u30 30),Z1859,Z1859⟩,(R u113 Z2714 113),(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4212,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z995 20),Z5291,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1890,Z6967,Z1890,Z1890⟩,(R Z2785 u126 126)⟩,⟨⟨(R u1 Z213 1),(R Z4707 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1186 87),(R (R Z5745 u112 112) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2063 56),(R Z7507 u52 52),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z378 u16 16),(R Z4906 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1351,Z6194,Z1351,Z1351⟩,⟨(R u107 Z2270 107),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3559⟩,⟨⟨Z605,(R Z5120 u78 78),Z605,Z605⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6594 u30 30),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u113 Z2519 113),Z3862⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4436,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1083 87),(R (R Z5471 u96 96) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1966,(R (R Z7026 u64 64) u128 128),Z1966,Z1966⟩,(R u56 Z2856 56)⟩,⟨⟨Z270,(R (R Z4766 u78 78) u126 126),Z270,Z270⟩,⟨Z1215,(R (R Z5774 u96 96) u112 112),Z1215,Z1215⟩,⟨Z2102,(R Z7634 u30 30),Z2102,Z2102⟩,Z3263⟩,⟨⟨Z398,Z4960,Z398,Z398⟩,⟨(R u91 Z1408 91),Z6334,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2323 109),(R (R Z7842 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3635⟩,⟨⟨Z676,(R (R Z5151 u78 78) u96 96),Z676,Z676⟩,⟨Z1742,(R (R Z6706 u64 64) u128 128),Z1742,Z1742⟩,(R u113 Z2555 113),Z3970⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4556 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1125,(R Z5610 u96 96),Z1125,Z1125⟩,⟨Z1990,(R Z7263 u30 30),Z1990,Z1990⟩,Z2965⟩,⟨⟨Z300,(R Z4849 u96 96),Z300,Z300⟩,⟨(R u91 Z1284 91),(R (R Z5830 u112 112) u126 126),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2204,(R (R Z7684 u64 64) u128 128),Z2204,Z2204⟩,Z3388⟩,⟨⟨Z483,Z5028,Z483,Z483⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z6450,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,(R u45 Z2339 45),Z3713⟩,⟨⟨(R u80 Z808 80),(R (R Z5173 u78 78) u112 112),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1784,(R (R Z6805 u64 64) u128 128),Z1784,Z1784⟩,(R (R Z2675 u120 120) u124 124),(R Z4082 u96 96)⟩⟩,⟨⟨⟨Z163,Z4596,Z163,Z163⟩,⟨Z1143,(R Z5709 u96 96),Z1143,Z1143⟩,⟨Z2047,(R (R Z7433 u64 64) u128 128),Z2047,Z2047⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨Z344,Z4876,Z344,Z344⟩,⟨Z1327,(R Z5994 u30 30),Z1327,Z1327⟩,⟨(R u107 Z2233 107),(R (R Z7747 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3458⟩,⟨⟨(R u107 Z547 107),(R (R Z5071 u78 78) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1550,Z6538,Z1550,Z1550⟩,(R u49 Z2492 49),Z3771⟩,⟨⟨Z908,(R Z5258 u96 96),Z908,Z908⟩,⟨Z1864,(R Z6869 u52 52),Z1864,Z1864⟩,Z2731,(R (R Z4150 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4232,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1003 20),(R Z5301 u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 Z1925 109),Z6978,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2792 56)⟩,⟨⟨(R u65 Z232 65),(R Z4741 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1191 87),(R Z5755 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2067,(R (R Z7534 u30 30) u52 52),Z2067,Z2067⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u80 Z384 80),(R Z4912 u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1355,(R Z6214 u52 52),Z1355,Z1355⟩,⟨(R u45 Z2300 45),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3591⟩,⟨⟨Z611,(R Z5126 u78 78),Z611,Z611⟩,⟨Z1630,Z6622,Z1630,Z1630⟩,(R u49 Z2527 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4464 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,(R Z5483 u112 112),Z1098,Z1098⟩,⟨Z1970,Z7112,Z1970,Z1970⟩,(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩,⟨⟨Z276,Z4776,Z276,Z276⟩,⟨(R u56 (R u20 Z1219 20) 56),(R (R Z5782 u96 96) u112 112),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7652 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3322⟩,⟨⟨(R u1 Z408 1),(R Z5002 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1412 91),(R (R Z6348 u64 64) u128 128),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2327 109),(R (R (R Z7847 u52 52) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3656⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5157 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1768,Z6713,Z1768,Z1768⟩,Z2575,(R Z4012 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4564 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,(R Z5616 u96 96),Z1130,Z1130⟩,⟨Z1994,(R (R Z7289 u64 64) u128 128),Z1994,Z1994⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z321 u23 23),Z4858,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u91 Z1293 91),(R (R Z5845 u112 112) u126 126),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2213 43),(R (R Z7696 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3399⟩,⟨⟨Z500,(R Z5045 u126 126),Z500,Z500⟩,⟨Z1484,(R (R Z6490 u64 64) u128 128),Z1484,Z1484⟩,(R u45 (R u43 Z2393 43) 45),Z3739⟩,⟨⟨(R (R (R u80 Z828 80) u96 96) u112 112),(R (R Z5181 u78 78) u126 126),(R (R (R u80 Z828 80) u96 96) u112 112),(R (R (R u80 Z828 80) u96 96) u112 112)⟩,⟨(R u107 Z1815 107),(R Z6824 u52 52),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z4116 u126 126)⟩⟩,⟨⟨⟨Z178,Z4624,Z178,Z178⟩,⟨Z1147,(R (R Z5715 u96 96) u126 126),Z1147,Z1147⟩,⟨Z2051,(R (R Z7452 u64 64) u128 128),Z2051,Z2051⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨Z354,Z4882,Z354,Z354⟩,⟨Z1337,Z6022,Z1337,Z1337⟩,⟨(R u107 Z2240 107),Z7755,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3465⟩,⟨⟨(R u107 Z556 107),(R (R Z5092 u78 78) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,Z6554,Z1572,Z1572⟩,(R u113 Z2507 113),Z3817⟩,⟨⟨(R Z930 u84 84),(R Z5266 u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1875,(R (R (R Z6877 u52 52) u64 64) u128 128),Z1875,Z1875⟩,(R u56 Z2745 56),(R Z4158 u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4252,Z35,Z35⟩,⟨(R Z1064 u23 23),(R Z5433 u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1950,Z6995,Z1950,Z1950⟩,Z2830⟩,⟨⟨Z251,(R Z4755 u78 78),Z251,Z251⟩,⟨(R u87 Z1195 87),(R Z5761 u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2079,(R (R Z7577 u64 64) u128 128),Z2079,Z2079⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z390 80),(R (R Z4916 u78 78) u112 112),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1359,Z6294,Z1359,Z1359⟩,⟨(R u45 Z2311 45),(R (R Z7822 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3614⟩,⟨⟨(R u45 Z628 45),(R Z5141 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6672 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2531 49),Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4515 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5501 u112 112) u126 126),Z1105,Z1105⟩,⟨Z1980,(R (R (R Z7166 u52 52) u64 64) u128 128),Z1980,Z1980⟩,(R u113 Z2937 113)⟩,⟨⟨Z286,Z4805,Z286,Z286⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z5795,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2175,(R Z7658 u30 30),Z2175,Z2175⟩,Z3327⟩,⟨⟨Z459,Z5011,Z459,Z459⟩,⟨(R u60 Z1426 60),Z6370,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2331 45),Z3675⟩,⟨⟨(R Z746 u16 16),(R (R Z5163 u78 78) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1774,Z6742,Z1774,Z1774⟩,(R u113 Z2604 113),Z4028⟩⟩,⟨⟨⟨Z146,(R (R Z4572 u96 96) u112 112),Z146,Z146⟩,⟨Z1135,(R Z5633 u112 112),Z1135,Z1135⟩,⟨Z2017,(R (R Z7410 u64 64) u128 128),Z2017,Z2017⟩,Z2999⟩,⟨⟨(R u87 Z332 87),(R Z4862 u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1310,(R (R Z5868 u112 112) u126 126),Z1310,Z1310⟩,⟨(R u43 Z2222 43),(R (R Z7729 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3433⟩,⟨⟨(R Z507 u78 78),(R Z5058 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1497,Z6506,Z1497,Z1497⟩,(R u109 (R u107 Z2420 107) 109),Z3759⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5192 u78 78) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),(R (R Z6847 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2694 49),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4648,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1178 87),Z5726,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u56 Z2055 56),(R Z7457 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u45 Z3113 45)⟩,⟨⟨Z360,Z4888,Z360,Z360⟩,⟨Z1341,Z6114,Z1341,Z1341⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7771 u30 30) u52 52),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3495⟩,⟨⟨Z579,(R Z5096 u78 78),Z579,Z579⟩,⟨Z1588,(R (R Z6566 u64 64) u128 128),Z1588,Z1588⟩,(R u113 Z2511 113),Z3830⟩,⟨⟨Z934,(R (R Z5272 u96 96) u112 112),Z934,Z934⟩,⟨Z1882,Z6933,Z1882,Z1882⟩,Z2754,(R Z4166 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24628 ok24628)
