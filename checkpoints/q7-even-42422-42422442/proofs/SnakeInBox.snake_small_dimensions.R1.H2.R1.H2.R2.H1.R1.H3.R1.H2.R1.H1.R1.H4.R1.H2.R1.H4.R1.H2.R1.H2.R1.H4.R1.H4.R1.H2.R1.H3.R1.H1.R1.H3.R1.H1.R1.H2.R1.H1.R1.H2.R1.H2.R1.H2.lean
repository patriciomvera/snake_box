import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s28408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 8191210140627843104910) (lf 900803493189877784) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 116560312827956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 8781713129760258621496) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325703) (lf 107213927677976) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999397) (lf 7822338305145354944536) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523139599) (lf 7600923351756606799930) (lf 44535523139599) (lf 44535523139599)) (lf 8523735119)) (node (node (lf 13892722831) (lf 864790088998453300) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 918839882200645660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9002984002601856041108) (lf 828737101985349640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846315707)) (node (node (lf 954862087250813060) (lf 6862873421732043227152) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819325083) (lf 927828392979054622) (lf 12819325083) (lf 12819325083)) (node (lf 8389369933) (lf 130852622024752) (lf 8389369933) (lf 8389369933)) (lf 3522847))) (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 8264898033328603856920) (lf 303139) (lf 303139)) (node (lf 99135754527523827993837576) (lf 9371846808334429126708) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040911015)) (node (node (lf 1006739467) (lf 954870333587488792) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 954849988058529820) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 927847084676726848) (lf 53331750412365) (lf 53331750412365)) (lf 1657385142991847472)) (node (node (lf 10035389073414974177288) (lf 13087801408) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412501) (lf 139646433460252) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728663) (lf 936836692819181580) (lf 1728663) (lf 1728663)) (lf 17114816751)) (node (node (lf 31337759285257) (lf 79173158928400) (lf 31337759285257) (lf 31337759285257)) (node (lf 12886425772) (lf 112161460944936) (lf 12886425772) (lf 12886425772)) (node (lf 12986944728738600517712) (lf 1044942876427747396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162419))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 8264952076524132401176) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 12483264570) (lf 1663051) (lf 1663051)) (lf 128108407095464)) (node (node (lf 42333143932939) (lf 13087244316) (lf 42333143932939) (lf 42333143932939)) (node (lf 15906218155) (lf 102266124582940) (lf 15906218155) (lf 15906218155)) (node (lf 6510223377) (lf 1144030862041382996) (lf 6510223377) (lf 6510223377)) (lf 68727329169461)) (node (node (lf 10134659219) (lf 1335420) (lf 10134659219) (lf 10134659219)) (node (lf 12416622757) (lf 98966650126366) (lf 12416622757) (lf 12416622757)) (node (lf 729113) (lf 1062937482922655764) (lf 729113) (lf 729113)) (lf 3260675)) (node (node (lf 101715631349897) (lf 1008900884195442704) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325151) (lf 12081004596) (lf 17114325151) (lf 17114325151)) (node (lf 843843) (lf 936838887815643172) (lf 843843) (lf 843843)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 1035920284480454790) (lf 8264979098121896673304) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082885) (lf 116561923440716) (lf 114912724082885) (lf 114912724082885)) (lf 1941613)) (node (node (lf 918828891648401546) (lf 98967589773364) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583311) (lf 12885426204) (lf 16040583311) (lf 16040583311)) (node (lf 942163) (lf 7674512142180183867400) (lf 942163) (lf 942163)) (lf 7986815033)) (node (node (lf 46731190509573) (lf 109964250021960) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825541145) (lf 10604216350) (lf 3825541145) (lf 3825541145)) (node (lf 1810635) (lf 9003056024455457079316) (lf 1810635) (lf 1810635)) (lf 3375385)) (node (node (lf 12550627475) (lf 139647641436176) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 927843789363068986) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 936849882931986480) (lf 1990851) (lf 1990851)) (lf 3440973)))) (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 106113677910169) (lf 1143997876691763224) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 7084387492795500675124) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9003074071839315427408) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499205) (lf 10939990040) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128457) (lf 8265096191712208519192) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 900822188377571386) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144045712696983758)) (node (node (lf 10671480967) (lf 927840490224205876) (lf 10671480967) (lf 10671480967)) (node (lf 133603213598867) (lf 927851479636181020) (lf 133603213598867) (lf 133603213598867)) (node (lf 974937) (lf 7674674271766769500168) (lf 974937) (lf 974937)) (lf 14020088513050675347548)) (node (node (lf 1677910023) (lf 7600743184681767469072) (lf 1677910023) (lf 1677910023)) (node (lf 16845856947) (lf 1144001175227432990) (lf 16845856947) (lf 16845856947)) (node (lf 15101305037) (lf 1044932980823097394) (lf 15101305037) (lf 15101305037)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 918828892184739864) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 7822347327737772490804) (lf 110514274869385) (lf 110514274869385)) (lf 860263)) (node (node (lf 5033287691) (lf 1144021517937393688) (lf 5033287691) (lf 5033287691)) (node (lf 1342130965958639626) (lf 11274616860) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5436465225) (lf 918844283468480584) (lf 5436465225) (lf 5436465225)) (lf 16577896691)) (node (node (lf 114908697059469) (lf 13423370312) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 7527028273677414498334) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023575) (lf 828739301008605196) (lf 2023575) (lf 2023575)) (lf 9408965512754617893054)) (node (node (lf 10330573028832560988168) (lf 86871082516496) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244511) (lf 139649252048936) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 1062963872007028816) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326259))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 125905424130181) (lf 109961363914776) (lf 125905424130181) (lf 125905424130181)) (node (lf 13893214411) (lf 113262583201856) (lf 13893214411) (lf 13893214411)) (lf 7315742763)) (node (node (lf 9887797105876965343236) (lf 13087522846) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739076749) (lf 11543740444) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 116009215295500) (lf 123709085573321) (lf 123709085573321)) (lf 134706416615604)) (node (node (lf 12013756563) (lf 878307492936286266) (lf 12013756563) (lf 12013756563)) (node (lf 12148056213) (lf 7600869293167915466782) (lf 12148056213) (lf 12148056213)) (node (lf 15101272265) (lf 6789140490831622602772) (lf 15101272265) (lf 15101272265)) (lf 3514795)) (node (node (lf 7969714099905612644488) (lf 6862999522521609830416) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926223028280) (lf 927840490828185652) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 7674674287159932289060) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 810737552788455440) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 7527136356769936703512) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 116562057658446) (lf 130306155323589) (lf 130306155323589)) (lf 8389501005)) (node (node (lf 17043571204103) (lf 102266125443130) (lf 17043571204103) (lf 17043571204103)) (node (lf 130854635782286) (lf 14227767324) (lf 130854635782286) (lf 130854635782286)) (node (lf 1990867) (lf 1044923083607834632) (lf 1990867) (lf 1990867)) (lf 1693418338862694456)) (node (node (lf 83418980840616371454885892) (lf 1008919579315667022) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115288604825) (lf 7527109338470707314718) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056395) (lf 1044925284241702948) (lf 2056395) (lf 2056395)) (lf 3490073)) (node (node (lf 10478164980977407000588) (lf 864770301614358544) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 918844286689706056) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1044949469739221040) (lf 7852597349) (lf 7852597349)) (lf 3408207)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 7084261376612771282968) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512007) (lf 7379562419573154644020) (lf 13490512007) (lf 13490512007)) (lf 7449944167)) (node (node (lf 110511187435657) (lf 864780748853870616) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402149) (lf 756691601501437980) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532684431) (lf 9371900854828492554298) (lf 131405532684431) (lf 131405532684431)) (lf 7449944113)) (node (node (lf 7600770206283894702214) (lf 98966986260532) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061900174174208146) (lf 954875276826345500) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 679959) (lf 7674728314962298044424) (lf 679959) (lf 679959)) (lf 14020088513050675347548)) (node (node (lf 10671562903) (lf 94567663894544) (lf 10671562903) (lf 10671562903)) (node (lf 9224227823600260169882) (lf 7379508369780556333096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 1044936279357980728) (lf 778319) (lf 778319)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1144008873553674264) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 9371900851529957670964) (lf 128107668906181) (lf 128107668906181)) (lf 860201)) (node (node (lf 13624254603) (lf 98966985670684) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 918826688060915740) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436465169) (lf 954873080487510088) (lf 5436465169) (lf 5436465169)) (lf 16846315699)) (node (node (lf 114909770817673) (lf 13826023502) (lf 114909770817673) (lf 114909770817673)) (node (lf 101716973740197) (lf 810742501530304542) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385289) (lf 828750301896310798) (lf 5973385289) (lf 5973385289)) (lf 17047486656)) (node (node (lf 101715094462613) (lf 92368640737296) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691405471) (lf 7527136365566029725736) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101206689) (lf 1099005863165591656) (lf 15101206689) (lf 15101206689)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 123155503644696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8634004080183119200394) (lf 139650862661696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7181262891)) (node (node (lf 95117487743115) (lf 918823944785068062) (lf 95117487743115) (lf 95117487743115)) (node (lf 11476983951) (lf 864790088797028380) (lf 11476983951) (lf 11476983951)) (node (lf 114912724066449) (lf 107762877620292) (lf 114912724066449) (lf 114912724066449)) (lf 2023543)) (node (node (lf 29139004465171) (lf 900825483422752832) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 9371756724247253647390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007709) (lf 6789203541226405904404) (lf 1007709) (lf 1007709)) (lf 3375377)) (node (node (lf 7969822190145161560200) (lf 102264245534736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575609) (lf 13423181896) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 828753594659766310) (lf 1876131) (lf 1876131)) (lf 3375433))) (node (node (node (lf 13745036271621) (lf 13087408144) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128487) (lf 864774699660869656) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960629901) (lf 123159530176596) (lf 130306960629901) (lf 130306960629901)) (lf 130307833233580)) (node (node (lf 43432789794823) (lf 116561320181844) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362477585) (lf 864793387331960860) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632900) (lf 738665108900970504) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523849851)) (node (node (lf 99516071190661) (lf 1144030862041055267) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845361676440) (lf 7527136360068471586846) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 828755800662409258) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 1279072873654419468) (lf 7600977371862391160848) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681115943859833552900) (lf 1144027566593523790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 7674701319752812838968) (lf 7315693637) (lf 7315693637)) (lf 3539279)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 92369177608216) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120437257) (lf 864790092823658548) (lf 44535120437257) (lf 44535120437257)) (lf 16577798375)) (node (node (lf 7379454313395251101828) (lf 900809545872900120) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828755251310133384) (lf 837756396002066460) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8781650092566125265038) (lf 900825486912454720) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7315529777)) (node (node (lf 26939175854089) (lf 12483584058) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638579221) (lf 113258019799068) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038938879508502) (lf 9002947931467330224136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14093884496544902398014)) (node (node (lf 711652314142883974) (lf 864770297587531792) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953493677) (lf 9371756729744811786280) (lf 12953493677) (lf 12953493677)) (node (lf 1827023) (lf 1044939577892864062) (lf 1827023) (lf 1827023)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 7379508360984463310872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560226109437932765320) (lf 112162668904506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108541542600)) (node (node (lf 13624500363) (lf 109964249595932) (lf 13624500363) (lf 13624500363)) (node (lf 11611234469) (lf 92367298560028) (lf 11611234469) (lf 11611234469)) (node (lf 5436448785) (lf 1144026463994871884) (lf 5436448785) (lf 5436448785)) (lf 8389566549)) (node (node (lf 936836693155233928) (lf 14228676692) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12148170901) (lf 918828892587393054) (lf 12148170901) (lf 12148170901)) (node (lf 794713) (lf 9002947934765865107470) (lf 794713) (lf 794713)) (lf 3195139)) (node (node (lf 101715631349909) (lf 837764098355052560) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117023) (lf 7822347321140702724136) (lf 140200686117023) (lf 140200686117023)) (node (lf 942181) (lf 747687701318516772) (lf 942181) (lf 942181)) (lf 3162431))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 1324114368224616482) (lf 7379535382582227583000) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928551661581) (lf 123158724870216) (lf 59928551661581) (lf 59928551661581)) (lf 16040943819)) (node (node (lf 112709673787525) (lf 11275624488) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040419471) (lf 954862082686615580) (lf 16040419471) (lf 16040419471)) (node (lf 941365585509941392) (lf 1098994321514725456) (lf 941365585509941392) (lf 941365585509941392)) (lf 8523800691)) (node (node (lf 46731190542357) (lf 107215269625920) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 112160789856286) (lf 3825639449) (lf 3825639449)) (node (lf 1007691) (lf 9002866873271107174420) (lf 1007691) (lf 1007691)) (lf 3522833)) (node (node (lf 3959676955) (lf 113259361976336) (lf 3959676955) (lf 3959676955)) (node (lf 1581217) (lf 15033794656) (lf 1581217) (lf 1581217)) (node (lf 1892515) (lf 8560226090190170095654) (lf 1892515) (lf 1892515)) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 918841536031588368) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 8265042148516679974936) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898132620) (lf 139653010145376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130307430383788)) (node (node (lf 9731956871) (lf 12080930868) (lf 9731956871) (lf 9731956871)) (node (lf 63225878454323) (lf 954865381221548060) (lf 63225878454323) (lf 63225878454323)) (node (lf 134704470204565) (lf 6789149491433807593480) (lf 134704470204565) (lf 134704470204565)) (lf 8523833403)) (node (node (lf 810731505810817156) (lf 684626310076760080) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957843482) (lf 7600959365160463040542) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321693) (lf 101165807632432) (lf 6510321693) (lf 6510321693)) (lf 3408159)) (node (node (lf 10551960982613777399822) (lf 94568200765464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 105565196386356) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 8707800052675719594040) (lf 6778560549) (lf 6778560549)) (lf 3473749))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 8191210140627843072142) (lf 927825091356753944) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 123157382692916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 9003074058645175894072) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370119) (lf 810731499300347928) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 918817895189413912) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556239) (lf 7822284280641524072506) (lf 61028197556239) (lf 61028197556239)) (lf 17114718443)) (node (node (lf 10671480971) (lf 878307492533633076) (lf 10671480971) (lf 10671480971)) (node (lf 11289920815357025861650) (lf 954868679756480540) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002017000365523092) (lf 936823494652854280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846250171)) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 16845889723) (lf 954849990743326750) (lf 16845889723) (lf 16845889723)) (node (lf 6241755165) (lf 134151156957232) (lf 6241755165) (lf 6241755165)) (lf 3178789))) (node (node (node (lf 1335431) (lf 3228003) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 11543969816) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 7600977391653600460852) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16577781927)) (node (node (lf 2885787659) (lf 89620399226904) (lf 2885787659) (lf 2885787659)) (node (lf 58827831861259) (lf 86869740339228) (lf 58827831861259) (lf 58827831861259)) (node (lf 5436465229) (lf 954868682440998976) (lf 5436465229) (lf 5436465229)) (lf 1657384043480219696)) (node (node (lf 10035389090457605750796) (lf 13422362659) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638464533) (lf 92369580261406) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826967) (lf 1062937482385784844) (lf 1826967) (lf 1826967)) (lf 17114783983)) (node (node (lf 10330428896601853558792) (lf 1143993478645252112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12483723436) (lf 116559507521576) (lf 12483723436) (lf 12483723436)) (node (lf 12986944728738600517712) (lf 1062957274937262148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195187))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 810731504132325400) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302231115) (lf 139650460008506) (lf 5302231115) (lf 5302231115)) (lf 1925227)) (node (node (lf 15944059559941) (lf 139651063988252) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125901) (lf 112161729380380) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858317001) (lf 950373879711924232) (lf 114912858317001) (lf 114912858317001)) (lf 134706483601589)) (node (node (lf 10403094675) (lf 1597564) (lf 10403094675) (lf 10403094675)) (node (lf 12416622741) (lf 7084360459103108497438) (lf 12416622741) (lf 12416622741)) (node (lf 15101272277) (lf 1071944682177413140) (lf 15101272277) (lf 15101272277)) (lf 3293443)) (node (node (lf 119307817394313) (lf 94567664680976) (lf 119307817394313) (lf 119307817394313)) (node (lf 1581121) (lf 837768498280611892) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1044925280483147812) (lf 942187) (lf 942187)) (lf 3473729))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 837753101896597528) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 123158993305676) (lf 130305886871749) (lf 130305886871749)) (lf 8389501035)) (node (node (lf 918828891447050372) (lf 1409059) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 104465014505614) (lf 13422362652) (lf 104465014505614) (lf 104465014505614)) (node (lf 679955) (lf 87970057420808) (lf 679955) (lf 679955)) (lf 7852597305)) (node (node (lf 46732801187861) (lf 954875284275494988) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511056563710483300376) (lf 139648580960286) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056413) (lf 9003074038853966594068) (lf 2056413) (lf 2056413)) (lf 3408153)) (node (node (lf 12550627467) (lf 7084387473004291375120) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1008908582655885370) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1044936275599491120) (lf 1990819) (lf 1990819)) (lf 3457357)))) (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 123705863954585) (lf 774706007527112728) (lf 123705863954585) (lf 123705863954585)) (node (lf 5302198343) (lf 7527109350565335220276) (lf 5302198343) (lf 5302198343)) (lf 16443547813)) (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 954846692208443416) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 918836586887086138) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449976937)) (node (node (lf 113810124955783) (lf 954862087988478004) (lf 113810124955783) (lf 113810124955783)) (node (lf 837768498751226002) (lf 954873077803057180) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 729111) (lf 8560117987306438590472) (lf 729111) (lf 729111)) (lf 1711436586065756268)) (node (node (lf 2080563219) (lf 7822104113566684741648) (lf 2080563219) (lf 2080563219)) (node (lf 12550758555) (lf 11544100904) (lf 12550758555) (lf 12550758555)) (node (lf 14832804045) (lf 1062947379332612146) (lf 14832804045) (lf 14832804045)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 927836091439497240) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 927840487606960180) (lf 114912455614601) (lf 114912455614601)) (lf 860261)) (node (node (lf 9597722763) (lf 107212987154460) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 837761893560287260) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535523123217) (lf 7822347338732888768584) (lf 44535523123217) (lf 44535523123217)) (lf 16846332147)) (node (node (lf 88520417992841) (lf 13691543628) (lf 88520417992841) (lf 88520417992841)) (node (lf 11363716797751741530132) (lf 7822176178857304195102) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798002143725928598) (lf 7674674273965792755724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114603713)) (node (node (lf 10330573028832560971784) (lf 7084261372214724771856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956091) (lf 7084387486198430908456) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305041) (lf 1098992669026058320) (lf 15101305041) (lf 15101305041)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 112160387203096) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 116561118134336) (lf 15772262603) (lf 15772262603)) (lf 7449960523)) (node (node (lf 9887797112474236461066) (lf 878304192522305566) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 15906218125) (lf 139649520484380) (lf 15906218125) (lf 15906218125)) (node (lf 114912858284177) (lf 1062926485121818636) (lf 114912858284177) (lf 114912858284177)) (lf 134706416484532)) (node (node (lf 7748434236364146507923) (lf 1008913531397734458) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154597) (lf 7822230222052832739358) (lf 16443154597) (lf 16443154597)) (node (lf 15101272217) (lf 9002749779680795328532) (lf 15101272217) (lf 15101272217)) (lf 3178765)) (node (node (lf 7969822190145161576596) (lf 7084360451406527102992) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926223028272) (lf 1144013272942362676) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 8560118002699601379364) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 9663963152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 7600923333064909127704) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 123159127523406) (lf 114912724033677) (lf 114912724033677)) (lf 130307900154029)) (node (node (lf 43431850270727) (lf 107214867365946) (lf 43431850270727) (lf 43431850270727)) (node (lf 130854635749518) (lf 15033171996) (lf 130854635749518) (lf 130854635749518)) (node (lf 1728659) (lf 1062937482117349384) (lf 1728659) (lf 1728659)) (lf 1693418338057388088)) (node (node (lf 99516071190675) (lf 1008922875703066708) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532881064) (lf 7822257243650597011486) (lf 105565532881064) (lf 105565532881064)) (node (lf 1663131) (lf 1062939682751217700) (lf 1663131) (lf 1663131)) (lf 3375389)) (node (node (lf 1279072873654468628) (lf 7527172381168909221904) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 55530505183301) (lf 1144026467081896012) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 1098992666072973360) (lf 7047258181) (lf 7047258181)) (lf 3440975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 7379409281792660979736) (lf 106113677861009) (lf 106113677861009)) (node (lf 13893165191) (lf 7527136372163099492404) (lf 13893165191) (lf 13893165191)) (lf 7047274535)) (node (node (lf 110512261177481) (lf 864774695835664408) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160359) (lf 94568603435036) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297862) (lf 1144016568390221882) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449747505)) (node (node (lf 1187857) (lf 107214464319540) (lf 1187857) (lf 1187857)) (node (lf 1089973376418857106) (lf 112158508154908) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974919) (lf 8560226073697495678984) (lf 974919) (lf 974919)) (lf 1711436585663037532)) (node (node (lf 10268893319) (lf 810727101253779472) (lf 10268893319) (lf 10268893319)) (node (lf 12953542837) (lf 7600869298665473605672) (lf 12953542837) (lf 12953542837)) (node (lf 1040479) (lf 1062950677867495480) (lf 1040479) (lf 1040479)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 98966247473176) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595131529) (lf 1144013269855338548) (lf 128106595131529) (lf 128106595131529)) (lf 7047028777)) (node (node (lf 10403045515) (lf 286748) (lf 10403045515) (lf 10403045515)) (node (lf 12550758539) (lf 927833887449874460) (lf 12550758539) (lf 12550758539)) (node (lf 5436448841) (lf 9371900862525073948744) (lf 5436448841) (lf 5436448841)) (lf 2007157)) (node (node (lf 720655664502898824) (lf 14227767331) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740181) (lf 11544018974) (lf 101716973740181) (lf 101716973740181)) (node (lf 729173) (lf 1044923084010487822) (lf 729173) (lf 729173)) (lf 1835200)) (node (node (lf 88520954929289) (lf 7084306408210998558736) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117051) (lf 864783495753891880) (lf 140200686117051) (lf 140200686117051)) (node (lf 8302034753247350751392) (lf 1071986464424575084) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3473789) (lf 13221798021) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 10201563160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (lf 16040960235)) (node (node (lf 112709673787531) (lf 954849988058570782) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040419495) (lf 900818886352863260) (lf 16040419495) (lf 16040419495)) (node (lf 123709085556881) (lf 127554087092307) (lf 123709085556881) (lf 123709085556881)) (lf 974963)) (node (node (lf 46731190509587) (lf 918839888039215168) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515577) (lf 102265185058846) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 9002812830075578630164) (lf 761883) (lf 761883)) (lf 3408145)) (node (node (lf 1269787) (lf 105562780467216) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 13691617356) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 1044926379994775590) (lf 1925351) (lf 1925351)) (lf 3408201))) (node (node (node (lf 22541666230281) (lf 864780748316999696) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174537) (lf 7527172385566955733016) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132676) (lf 14228095060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1067481769849749676)) (node (node (lf 87420906365067) (lf 123156846370912) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369129474381381648) (lf 900822184887795740) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 102762089264516544363790356) (lf 7674584199774221926408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389615731)) (node (node (lf 117108257235077) (lf 1144030862041055299) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 7600923336363444011038) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 855777398426681386) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 1302559) (lf 1143993478646038544) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1144030865128407124) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 8707718987882426777656) (lf 7315693605) (lf 7315693605)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 864779649745617040) (lf 6862945483724127797272) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729259970569) (lf 7527172400960118521908) (lf 57729259970569) (lf 57729259970569)) (lf 15638257863)) (node (node (lf 7379454317793297612932) (lf 900803493190197272) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044936279962468516) (lf 900806791724777500) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092016033906830) (lf 7600977398250670227520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7047094321)) (node (node (lf 26939175837705) (lf 12482797626) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864371) (lf 1144027563506122780) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777863) (lf 8707908112678497615880) (lf 1777863) (lf 1777863)) (lf 14093884496544365527102)) (node (node (lf 1253401) (lf 900799095143366672) (lf 1253401) (lf 1253401)) (node (lf 105565599989932) (lf 102265856147496) (lf 105565599989932) (lf 105565599989932)) (node (lf 2089183) (lf 1062953976402378814) (lf 2089183) (lf 2089183)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 7527082313574408159256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262138234951729288) (lf 113262180548666) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108541542568)) (node (node (lf 7453250302387237781643) (lf 112163272884252) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1144006672784883740) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223433) (lf 9371900865823608832078) (lf 6510223433) (lf 6510223433)) (lf 8389566517)) (node (node (lf 936836693155217544) (lf 15033720928) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16443154611) (lf 1008900885134966814) (lf 16443154611) (lf 16443154611)) (node (lf 6510288921) (lf 828750302298963988) (lf 6510288921) (lf 6510288921)) (lf 3219847)) (node (node (lf 101715094446217) (lf 900814493138354192) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325087) (lf 8265096200508301541416) (lf 12819325087) (lf 12819325087)) (node (lf 827459) (lf 6789149506826970382372) (lf 827459) (lf 827459)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 10847144904496058220550) (lf 7527109335172172431384) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 13422788680) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943787)) (node (node (lf 112711552868493) (lf 954855490918711336) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819161231) (lf 98964368424988) (lf 12819161231) (lf 12819161231)) (node (lf 1008921229322190992) (lf 7674476113383164837896) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114783987)) (node (node (lf 46730922074117) (lf 918844288233209928) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953443865) (lf 113260301500446) (lf 35737953443865) (lf 35737953443865)) (node (lf 614427) (lf 9002893894868871446548) (lf 614427) (lf 614427)) (lf 3178773)) (node (node (lf 10671579283) (lf 116557896908816) (lf 10671579283) (lf 10671579283)) (node (lf 12953526433) (lf 1409148) (lf 12953526433) (lf 12953526433)) (node (lf 1990891) (lf 828755793683021866) (lf 1990891) (lf 1990891)) (lf 3244363))) (node (node (node (lf 84122371432583) (lf 107212048400400) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786647049) (lf 900803496679899160) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 17046683772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1957999)) (node (node (lf 113809185431687) (lf 13087703092) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289668610479358230546) (lf 102262903357468) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9003002018649834406084) (lf 7674593206973476683784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114816755)) (node (node (lf 954846693886673028) (lf 774702708455309328) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104749883086422042) (lf 7822320294045380313118) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820749) (lf 104464342564912) (lf 6241820749) (lf 6241820749)) (lf 3440927)) (node (node (lf 86441664369572064459407374) (lf 810731499300290584) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377247941) (lf 109963242962996) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 9002947957855609290808) (lf 15906709733) (lf 15906709733)) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 8191210140077751713934) (lf 954846689523630104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 12080611380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 8707908152260916215888) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 810731500307120152) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 7822347312344609701912) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465414) (lf 864793391358541882) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718439)) (node (node (lf 113810124955787) (lf 918833290969448500) (lf 113810124955787) (lf 113810124955787)) (node (lf 102816485367955) (lf 105561438289948) (lf 102816485367955) (lf 102816485367955)) (node (lf 729171) (lf 1044909887320358920) (lf 729171) (lf 729171)) (lf 1144052310303654074)) (node (node (lf 1677910035) (lf 7379382255796850196496) (lf 1677910035) (lf 1677910035)) (node (lf 12550824107) (lf 9371900839435329765406) (lf 12550824107) (lf 12550824107)) (node (lf 8389369885) (lf 828760198708920370) (lf 8389369885) (lf 8389369885)) (lf 3195173))) (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 837764098891923480) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 918833288352202804) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15503777959)) (node (node (lf 5033271307) (lf 107212585271320) (lf 5033271307) (lf 5033271307)) (node (lf 1342104577679573002) (lf 1144001175226662940) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 44535523155985) (lf 7600977402648716738632) (lf 44535523155985) (lf 44535523155985)) (lf 1990771)) (node (node (lf 10035389090457605750792) (lf 13423108168) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864357) (lf 7084306415907579953182) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023623) (lf 1071944681640542220) (lf 2023623) (lf 2023623)) (lf 17114783935)) (node (node (lf 10330573011789929414664) (lf 774706006990241808) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12886376620) (lf 123156577386536) (lf 12886376620) (lf 12886376620)) (node (lf 1585320401457348696) (lf 1098986071956291652) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227955))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 102264782405656) (lf 99517145063557) (lf 99517145063557)) (node (lf 7181295691) (lf 109964048269376) (lf 7181295691) (lf 7181295691)) (lf 7449976939)) (node (node (lf 42333143965709) (lf 756694358199435294) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611185293) (lf 113261241024540) (lf 11611185293) (lf 11611185293)) (node (lf 123709085573325) (lf 1004417075240370184) (lf 123709085573325) (lf 123709085573325)) (lf 134705544077493)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (node (lf 16443187381) (lf 7379508364282998194206) (lf 16443187381) (lf 16443187381)) (node (lf 14564368585) (lf 1098966279941685268) (lf 14564368585) (lf 14564368585)) (lf 3326211)) (node (node (lf 119309428072601) (lf 1144008873016803344) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356228145) (lf 864790096044884020) (lf 35738356228145) (lf 35738356228145)) (node (lf 876611) (lf 6789203550022498926628) (lf 876611) (lf 876611)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 9371783742546483036184) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 13691224140) (lf 112713566560397) (lf 112713566560397)) (lf 8389501029)) (node (node (lf 918828891648401540) (lf 1409187) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130854635782310) (lf 13690830876) (lf 130854635782310) (lf 130854635782310)) (node (lf 1745107) (lf 828750301493657608) (lf 1745107) (lf 1745107)) (lf 1693418338862825560)) (node (node (lf 83417800140907063963435012) (lf 112163273277516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288703129) (lf 7084387480700872769566) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 90170691289124) (lf 1810587) (lf 1810587)) (lf 3424537)) (node (node (lf 837756402512576650) (lf 7379562399781945344016) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663171) (lf 102266125123642) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1062950674377408560) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 106113677910161) (lf 6641539518842936737816) (lf 106113677910161) (lf 106113677910161)) (node (lf 6912811079) (lf 7600896326860307644468) (lf 6912811079) (lf 6912811079)) (lf 15369543845)) (node (node (lf 110511187370117) (lf 13087473688) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168335525) (lf 9371900836136794882072) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300559) (lf 927843786141843514) (lf 114912858300559) (lf 114912858300559)) (lf 7449976881)) (node (node (lf 13892706439) (lf 954870335466537012) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376486105250) (lf 109959484866588) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 680007) (lf 9002839845076273135624) (lf 680007) (lf 680007)) (lf 1711436586065756252)) (node (node (lf 2080563207) (lf 711647907975233552) (lf 2080563207) (lf 2080563207)) (node (lf 105015911211163) (lf 98967321215016) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160135106764) (lf 1098976176351641650) (lf 123160135106764) (lf 123160135106764)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 954857689203769368) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 9371873829932193398836) (lf 128107132035269) (lf 128107132035269)) (lf 7047258185)) (node (node (lf 10403029131) (lf 92369915805724) (lf 10403029131) (lf 10403029131)) (node (lf 12550774955) (lf 864783491727163420) (lf 12550774955) (lf 12550774955)) (node (lf 6510223439) (lf 8265069196502723313736) (lf 6510223439) (lf 6510223439)) (lf 16443662515)) (node (node (lf 114908697059465) (lf 13691805772) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716797751741415444) (lf 8264898036627138740254) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777753) (lf 8560226075896518934540) (lf 1777753) (lf 1777753)) (lf 2080992)) (node (node (lf 88520954929301) (lf 711647914283483152) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705567) (lf 8264979106917989695528) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101304993) (lf 1062977066146562152) (lf 15101304993) (lf 15101304993)) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 113259898847256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 123158187999296) (lf 13758980235) (lf 13758980235)) (lf 7449960491)) (node (node (lf 9887797112474035109892) (lf 864780749256523806) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1062944631225090188) (lf 12080021532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573265) (lf 104464342736958) (lf 123709085573265) (lf 123709085573265)) (lf 1103514964915290292)) (node (node (lf 1220629) (lf 900825483422728227) (lf 1220629) (lf 1220629)) (node (lf 16443154581) (lf 8264952079822667284510) (lf 16443154581) (lf 16443154581)) (node (lf 14564270233) (lf 9002776801278559600660) (lf 14564270233) (lf 14564270233)) (lf 3244301)) (node (node (lf 7969822186296669536392) (lf 7379508356586416799760) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047669808) (lf 12483657786) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 9002839860469435924516) (lf 1990885) (lf 1990885)) (lf 3293509))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 7822284261949826400280) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629957) (lf 13825441870) (lf 130306960629957) (lf 130306960629957)) (lf 130307497500845)) (node (node (lf 43432789811215) (lf 112161730093132) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477609) (lf 1015836) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 1071944681372106760) (lf 1744981) (lf 1744981)) (lf 1693417238545760312)) (node (node (lf 117108257235091) (lf 1008922877850550356) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532881048) (lf 8264979101420431556638) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056347) (lf 1098968479770247204) (lf 2056347) (lf 2056347)) (lf 3391773)) (node (node (lf 1279072873654468620) (lf 7600959357463881646096) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681079912863791333380) (lf 954876382243618894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1062977062656868400) (lf 7047258149) (lf 7047258149)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 123705863905425) (lf 7526983234382605828120) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486430125394151096454) (lf 7600923348458071916596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927719)) (node (node (lf 110512261243017) (lf 878307490654584856) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 810734797835190300) (lf 128105521160357) (lf 128105521160357)) (node (lf 8191291231262545068174) (lf 7527172407557188288576) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7315726417)) (node (node (lf 9346855575561) (lf 1144021519816441908) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 1144026463994478620) (lf 1482805) (lf 1482805)) (node (lf 581655) (lf 8707800026287440527368) (lf 581655) (lf 581655)) (lf 2089087)) (node (node (lf 10671546515) (lf 9663905808) (lf 10671546515) (lf 10671546515)) (node (lf 12953542829) (lf 8264952085320225423400) (lf 12953542829) (lf 12953542829)) (node (lf 778271) (lf 1071957877122252856) (lf 778271) (lf 778271)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3506545) (lf 1409392645) (lf 1409392645)) (node (lf 10773132748219717271556) (lf 6862999526919656341528) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8560262142083443769540) (lf 105565599039546) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7047028777)) (node (node (lf 11476787339) (lf 1335324) (lf 11476787339) (lf 11476787339)) (node (lf 15772115115) (lf 954855485616750620) (lf 15772115115) (lf 15772115115)) (node (lf 6510223437) (lf 1144024264971616328) (lf 6510223437) (lf 6510223437)) (lf 8389566579)) (node (node (lf 936828446616682632) (lf 14228414548) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025331) (lf 837764099294576670) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973385241) (lf 7674611224670521081870) (lf 5973385241) (lf 5973385241)) (lf 3162371)) (node (node (lf 101715631349911) (lf 7822176171160722800656) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953575583) (lf 7527172394363048755240) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1099008062188847212) (lf 843877) (lf 843877)) (lf 3506491))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 139648178307096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551710733) (lf 113263120072776) (lf 59928551710733) (lf 59928551710733)) (lf 15906726059)) (node (node (lf 112711552835723) (lf 954849988058832926) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819193999) (lf 918833285130780700) (lf 12819193999) (lf 12819193999)) (node (lf 123709085524113) (lf 129753110380627) (lf 123709085524113) (lf 123709085524113)) (lf 1040503)) (node (node (lf 15944596496389) (lf 1008913531800387648) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543157) (lf 105563719991326) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 7674674278363839266836) (lf 680011) (lf 680011)) (lf 3440913)) (node (node (lf 2080612379) (lf 109960827043856) (lf 2080612379) (lf 2080612379)) (node (lf 12953575609) (lf 13825835086) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 7674674288259443916838) (lf 1990887) (lf 1990887)) (lf 3424585))) (node (node (node (lf 40133852274697) (lf 878307490117713936) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999399) (lf 7600959361861928157208) (lf 57728185999399) (lf 57728185999399)) (node (lf 8117504253868195217548) (lf 139652204838996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130307833036972)) (node (node (lf 9731956875) (lf 123158389948512) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 918836583665713180) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 8560027915313891016712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615723)) (node (node (lf 117110136316053) (lf 1144030866671910996) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576115755) (lf 7822284265248361283614) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 1098971778305130538) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 10551960965571011592206) (lf 711652306021744664) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 139649520484476) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 7674728341350577111096) (lf 7852564549) (lf 7852564549)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 7084306412609045069848) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485877828) (lf 7822320306140008218676) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638257831)) (node (node (lf 7379454317793767399558) (lf 900827138058944536) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044936279962468488) (lf 918821190502694940) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1712209) (lf 7822338327135587500096) (lf 1712209) (lf 1712209)) (lf 1657385143260479568)) (node (node (lf 44531361882121) (lf 13087752250) (lf 44531361882121) (lf 44531361882121)) (node (lf 29140480991253) (lf 116556554731548) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023641) (lf 87970325856268) (lf 2023641) (lf 2023641)) (lf 115457101795695841518534718)) (node (node (lf 31337759301653) (lf 918813493921284112) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565599989932) (lf 105564391079976) (lf 105565599989932) (lf 105565599989932)) (node (lf 1826975) (lf 1098982773421408318) (lf 1826975) (lf 1826975)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 7600869289869380583448) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262142083443769480) (lf 116560715481146) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1049465172316979368)) (node (node (lf 1155085) (lf 116559171977244) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 98967589650460) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 1008922873085821012) (lf 53331750363153) (lf 53331750363153)) (lf 7852564565)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 94568604205086) (lf 134702322573477) (lf 134702322573477)) (node (lf 729161) (lf 882793497827508244) (lf 729161) (lf 729161)) (lf 3227907)) (node (node (lf 119307280490633) (lf 918828891647868944) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325179) (lf 9371900844932887904296) (lf 17114325179) (lf 17114325179)) (node (lf 876647) (lf 8560036937906308562980) (lf 876647) (lf 876647)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 11342766215) (lf 7600896311467144855576) (lf 11342766215) (lf 11342766215)) (node (lf 100344237589254090412032012) (lf 139651399532616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15772246187)) (node (node (lf 774698310208405636) (lf 954870334661230632) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583335) (lf 1144013269854748700) (lf 16040583335) (lf 16040583335)) (node (lf 1008921229322158224) (lf 7674485120582419595272) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114783975)) (node (node (lf 46732801155093) (lf 954873085252239432) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543145) (lf 116558836432926) (lf 4362543145) (lf 4362543145)) (node (lf 1007643) (lf 8560226080294565445652) (lf 1007643) (lf 1007643)) (lf 3227925)) (node (node (lf 10671579275) (lf 123154966773776) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 17047060606) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 7674674290458467172394) (lf 1925315) (lf 1925315)) (lf 3375437))) (node (node (node (lf 92918464454791) (lf 107212584484888) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128485) (lf 9371846792941266337816) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898083468) (lf 7379562422871689527354) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449960527)) (node (node (lf 10671497359) (lf 864790088797028387) (lf 10671497359) (lf 10671497359)) (node (lf 11289920815357093109794) (lf 1144016568389681180) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 8117540287063797563540) (lf 8560036922513145774088) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114816747)) (node (node (lf 954862087250813074) (lf 6641512492847125954576) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819325107) (lf 8265060166213724373022) (lf 12819325107) (lf 12819325107)) (node (lf 8389369941) (lf 127554087092272) (lf 8389369941) (lf 8389369941)) (lf 3473695)) (node (node (lf 8191075032088930599054) (lf 10200776728) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747289221) (lf 112162266251316) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 8707908139066776682552) (lf 16443580645) (lf 16443580645)) (lf 3539285))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 88521357598865) (lf 83571205439512) (lf 88521357598865) (lf 88521357598865)) (node (lf 8412670172895966150788) (lf 139650057355316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 9003056057440805912656) (lf 15906676901) (lf 15906676901))) (node (node (lf 92918464454789) (lf 10200834072) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 927825094444171288) (lf 57728186064937) (lf 57728186064937)) (node (lf 100948774286038799349235726) (lf 7600959380553625829434) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718415)) (node (node (lf 13892706443) (lf 918841538447507508) (lf 13892706443) (lf 13892706443)) (node (lf 133603213615283) (lf 918844280247222300) (lf 133603213615283) (lf 133603213615283)) (node (lf 729159) (lf 7674647250169005228040) (lf 729159) (lf 729159)) (lf 68727732084845)) (node (node (lf 2080579607) (lf 7526956208386795044880) (lf 2080579607) (lf 2080579607)) (node (lf 12550824091) (lf 1008893186271871006) (lf 12550824091) (lf 12550824091)) (node (lf 15101305045) (lf 855781796473192498) (lf 15101305045) (lf 15101305045)) (lf 3227941))) (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 900814493675225112) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 9371864822732938641460) (lf 128106595147973) (lf 128106595147973)) (lf 1908841)) (node (node (lf 2885804043) (lf 1144003925751349272) (lf 2885804043) (lf 2885804043)) (node (lf 1342130966965346338) (lf 810740295393411100) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 53331750412361) (lf 8265060189303468556360) (lf 53331750412361) (lf 53331750412361)) (lf 7852679219)) (node (node (lf 10035389090457605734408) (lf 13422362691) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864341) (lf 7379454321087469649950) (lf 64325255864341) (lf 64325255864341)) (node (lf 1630359) (lf 1098966279404814348) (lf 1630359) (lf 1630359)) (lf 17114718399)) (node (node (lf 10330573028832560988180) (lf 6641539514444890226704) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 11275305000) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 1044949473497514064) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309875))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (node (lf 99740291179273090748661770) (lf 112163071557696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315742795)) (node (node (lf 42333143932933) (lf 10940039198) (lf 42333143932933) (lf 42333143932933)) (node (lf 15906218149) (lf 116559775957020) (lf 15906218149) (lf 15906218149)) (node (lf 114912858316945) (lf 87970326142988) (lf 114912858316945) (lf 114912858316945)) (lf 134706416615636)) (node (node (lf 12013723795) (lf 864793393975787578) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 7527082316872943042590) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368537) (lf 6567779561946705330196) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 98965710602256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1441187619047669808) (lf 918833291573428276) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 9002812838871671652388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 878285499884830736) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 7379562404179991855128) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871693) (lf 139651667968076) (lf 130305886871693) (lf 130305886871693)) (lf 7315693645)) (node (node (lf 1171471) (lf 1597612) (lf 1171471) (lf 1171471)) (node (lf 130853293572238) (lf 13825064988) (lf 130853293572238) (lf 130853293572238)) (node (lf 1728707) (lf 936836692550746120) (lf 1728707) (lf 1728707)) (lf 1693418338862825528)) (node (node (lf 83418980840614172431630340) (lf 1144026468625399884) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973658265) (lf 7379535385880762466334) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728667) (lf 828752502127525924) (lf 1728667) (lf 1728667)) (lf 3473689)) (node (node (lf 1279038238836817932) (lf 7527136352371890192400) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 1144016571477246010) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1098979471933243440) (lf 1876069) (lf 1876069)) (lf 3359055)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 123705863954577) (lf 86871619387416) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893181639) (lf 837768495059386420) (lf 13893181639) (lf 13893181639)) (lf 1892455)) (node (node (lf 92919001391241) (lf 864774695634100248) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 1143997876692549656) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717199) (lf 8265096210403906191418) (lf 131405532717199) (lf 131405532717199)) (lf 7449944145)) (node (node (lf 13892837519) (lf 1008905283517022260) (lf 13892837519) (lf 13892837519)) (node (lf 1089970077883973778) (lf 1144024264971190300) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974931) (lf 7674701293364533772296) (lf 974931) (lf 974931)) (lf 1711436586065690716)) (node (node (lf 10268893331) (lf 756683904920027152) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610987) (lf 7084360464600666636328) (lf 138001528610987) (lf 138001528610987)) (node (lf 794719) (lf 855785095008075832) (lf 794719) (lf 794719)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 1008900884732313624) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 8265096207105371308084) (lf 114912455598217) (lf 114912455598217)) (lf 860233)) (node (node (lf 11476770955) (lf 98959536447516) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 900812289282998300) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412305) (lf 927851482723237960) (lf 53331750412305) (lf 53331750412305)) (lf 16577880243)) (node (node (lf 88520417976457) (lf 13825761358) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416622771) (lf 756691607138664478) (lf 12416622771) (lf 12416622771)) (node (lf 6510288981) (lf 8707800028486463782924) (lf 6510288981) (lf 6510288981)) (lf 2080960)) (node (node (lf 84122774184073) (lf 774711504548462608) (lf 84122774184073) (lf 84122774184073)) (node (lf 1432179870104240158) (lf 7379562412976084877352) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15101272225) (lf 1071984265401319528) (lf 15101272225) (lf 15101272225)) (lf 3211577))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 116558433779736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893197963) (lf 12885917760) (lf 13893197963) (lf 13893197963)) (lf 8255266859)) (node (node (lf 9887797112474236461060) (lf 900809546275553310) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12819194023) (lf 837768490630152220) (lf 12819194023) (lf 12819194023)) (node (lf 123709085556937) (lf 116011228725310) (lf 123709085556937) (lf 123709085556937)) (lf 134705476960436)) (node (node (lf 15944596496403) (lf 900825489529700416) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 810734802667208734) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 1098959680723877908) (lf 761931) (lf 761931)) (lf 3293453)) (node (node (lf 7969822190145161576584) (lf 9371756716550672252944) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926222979120) (lf 12886310976) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876163) (lf 8707908128071660404772) (lf 1876163) (lf 1876163)) (lf 3342661))) (node (node (node (lf 13745036271623) (lf 9664225296) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786663433) (lf 8265006119719660945432) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 139651802185806) (lf 130305886822541) (lf 130305886822541)) (lf 130307833233612)) (node (node (lf 43432789794827) (lf 112163273670732) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288670225) (lf 17046683676) (lf 3288670225) (lf 3288670225)) (node (lf 64327135043605) (lf 6125057697579801018376) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 117110136283283) (lf 116561319788628) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716906541208) (lf 7379562407478526738462) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956932425629850) (lf 93469226172458) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440925)) (node (node (lf 10478164980977407000588) (lf 7822320286348798918672) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 113261241401422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 9002839868166017318962) (lf 7852630117) (lf 7852630117)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 123708011454617) (lf 711652312329994264) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 7822284277342989189172) (lf 1646665) (lf 1646665)) (lf 16040927463)) (node (node (lf 7379382255801213173892) (lf 900803493189935128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160329) (lf 10603446300) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125297806) (lf 7600959383852160712768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7315726385)) (node (node (lf 26939175854093) (lf 12482723875) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579237) (lf 954876376337989660) (lf 31339638579237) (lf 31339638579237)) (node (lf 974871) (lf 8781587002582412951560) (lf 974871) (lf 974871)) (lf 14093884496544902529118)) (node (node (lf 10671546503) (lf 837748699420655632) (lf 10671546503) (lf 10671546503)) (node (lf 12550840493) (lf 810740300225347624) (lf 12550840493) (lf 12550840493)) (node (lf 1843423) (lf 1098979474886524984) (lf 1843423) (lf 1843423)) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599102173218) (lf 7084360455804573614104) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 7969930299079227113608) (lf 109963645616186) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108474212521)) (node (node (lf 13624270987) (lf 1597468) (lf 13624270987) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 1008898681950502940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395921) (lf 8265069198701746569292) (lf 53331750395921) (lf 53331750395921)) (lf 8389566565)) (node (node (lf 936836693155233932) (lf 14227767363) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12148170917) (lf 900814494077878302) (lf 12148170917) (lf 12148170917)) (node (lf 6510288969) (lf 8560226076996030562318) (lf 6510288969) (lf 6510288969)) (lf 3187075)) (node (node (lf 88520954912905) (lf 11543904272) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114341567) (lf 7822320299542938452008) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 1099009161700474990) (lf 876645) (lf 876645)) (lf 3522875))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 1324080283297005574) (lf 7084387477402337886232) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 44535388872717) (lf 116561655005256) (lf 44535388872717) (lf 44535388872717)) (lf 16846282987)) (node (node (lf 95117487743109) (lf 954870333990141982) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583339) (lf 927840484519739420) (lf 16040583339) (lf 16040583339)) (node (lf 1008921229322191048) (lf 134154579509296) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 974951)) (node (node (lf 29139004497941) (lf 105564056027200) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 109961766567966) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 9002839851673342902292) (lf 1007699) (lf 1007699)) (lf 3457297)) (node (node (lf 3959660571) (lf 112159850332176) (lf 3959660571) (lf 3959660571)) (node (lf 1581241) (lf 14228488276) (lf 1581241) (lf 1581241)) (node (lf 1892547) (lf 8560118003799113007142) (lf 1892547) (lf 1892547)) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 900827137522073616) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 7822320290746845429784) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 15033401440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1067481769849749676)) (node (node (lf 87420906365063) (lf 13087637628) (lf 87420906365063) (lf 87420906365063)) (node (lf 32439150206995) (lf 927843783054671900) (lf 32439150206995) (lf 32439150206995)) (node (lf 121510330671253) (lf 747672308155727880) (lf 121510330671253) (lf 121510330671253)) (lf 8389615675)) (node (node (lf 117110136283269) (lf 139651063988348) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957909018) (lf 864777998195752990) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389402717) (lf 97867272699952) (lf 8389402717) (lf 8389402717)) (lf 3359007)) (node (node (lf 10551960982613777399830) (lf 756688302966538264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 102266661453876) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 8560226100085774745656) (lf 7852564517) (lf 7852564517)) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 1008911880453030032) (lf 7822176175558769311768) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99135164195684672269221896) (lf 900818889842688052) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040911047)) (node (node (lf 7379454317793767399556) (lf 918841536568459288) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044936279962452104) (lf 927828389891653660) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535523156041) (lf 918839885421969472) (lf 44535523156041) (lf 44535523156041)) (lf 1657385143260282928)) (node (node (lf 44533509398537) (lf 12886237248) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412517) (lf 1144030862041055260) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777815) (lf 828750301762093068) (lf 1777815) (lf 1777815)) (lf 17114816759)) (node (node (lf 31337759301641) (lf 927820693310242832) (lf 31337759301641) (lf 31337759301641)) (node (lf 12886425780) (lf 109962437656616) (lf 12886425780) (lf 12886425780)) (node (lf 1843297) (lf 936856485370658884) (lf 1843297) (lf 1843297)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 7822230218754297856024) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443753096) (lf 123157785346106) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108541313192)) (node (node (lf 15944059559947) (lf 116561319460892) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234445) (lf 1409052) (lf 11611234445) (lf 11611234445)) (node (lf 5436416017) (lf 9371954912317672259668) (lf 5436416017) (lf 5436416017)) (lf 7852433461)) (node (node (lf 3422724115) (lf 1015843) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 1144008873956327454) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973286937) (lf 1044923084413141012) (lf 5973286937) (lf 5973286937)) (lf 3252619)) (node (node (lf 119309428007061) (lf 927836090902626320) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200551866527) (lf 1008898683830009896) (lf 140200551866527) (lf 140200551866527)) (node (lf 942183) (lf 828752495148138532) (lf 942183) (lf 942183)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 15503532199) (lf 7822257240352062128152) (lf 15503532199) (lf 15503532199)) (node (lf 100344827939109294114947084) (lf 113263388508236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224444023324234301610)) (node (node (lf 918813498284261508) (lf 1008898686447255592) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040386703) (lf 12482723868) (lf 16040386703) (lf 16040386703)) (node (lf 696403) (lf 6789068426640514777096) (lf 696403) (lf 696403)) (lf 139654554599654)) (node (node (lf 29139004465157) (lf 1008916280780783688) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543129) (lf 123155906297886) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 8781587009179482718228) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3277077)) (node (node (lf 12550660251) (lf 9664692240) (lf 12550660251) (lf 12550660251)) (node (lf 614467) (lf 918836590108311610) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 936846584397054000) (lf 1925283) (lf 1925283)) (lf 3391821))) (node (node (node (lf 110510650499207) (lf 94568200822808) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833158153) (lf 7600977376260437671960) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 7527136375461634375738) (lf 1695823) (lf 1695823)) (lf 7449927759)) (node (node (lf 113810124972175) (lf 864790095440904244) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920812058490978322) (lf 900825483422728220) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002018649834406036) (lf 7674611221371986198536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816699)) (node (node (lf 954862087049461892) (lf 83572547584016) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325099) (lf 918821193724297246) (lf 12819325099) (lf 12819325099)) (node (lf 6241820701) (lf 129753110380592) (lf 6241820701) (lf 6241820701)) (lf 3490079)) (node (node (lf 8191210140627843104918) (lf 837753097467166744) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 113261777895476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 9003056044246666379320) (lf 15638241477) (lf 15638241477)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p28408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a41248e828017002c17c80cd1a3209261638248819b0c5400582290bd6094c0278ce10096336c01982f90d9a34441ee82ab0bea0ae41638cff1a2a0c0c0518459055239e406645eb8c0e39b2188ce651a250be600583150452093c30385ea80170aac0058373062a08a472f82f91a12399c68385e91a320c9c18845e9845239ba17cce5f0556002c1b9831504520be43058255003239d468385e919fe0dd4687882187a20e722f4c2290556002c1b983150c1609540258053002e0adc32a8e9c85f3346417c8e611a0d0be614a8d130bd20a3467d86131cbe098c155800b062a08a417c832119c2013c12a86070c1a345468883dd1c1e33fc32488209c1f0c54707804f0556002c1b98229056e209e05788269cc3397c155800b06e60c54730431199c2013c0a282550b9a0c42730c2291cc1397e6818e931cbe341c1558e8e9cbf0aac15c800b19fe0b1466d80a3058e34541ba8d0f1a063a641488e5e9d3333fc324826319f60aa43c9873b0f1a096412b861500b2345c746c2e119b939ae423878a8557089467f82b9044e341c1128e6b19fd002e18a800b04520aac30382c7049d0aae18a800b0d9a34441ee82291a2a092468c85ef060617ac15c8cff1cda094c019804b009e336c67080a308b2033473c82aa9cdb345468186011cbf1a5c68948ed858a336a366c22900a6183412945eb9a2a0c541148e73049a34440258e6d19b50c0e68a83151a0608a432286491a2e33fc15c8e73049a34440258cdb08ee0b6422c8e5e8493182c68a8d030d2e384c68986170c75002e18a800b1a0e0924684831b1d32399c68c8cff04860b1c1648d150f261e5439d873f0f1a1e941318d030d2e344c14886c919f61a94181800904ad092612482b91d1a092614a8d13051a33ec0058d0704c60c5447680330096014c124804f19c20c8468c85eb1d1633fa2f5c13f1a2217ac1ee86131d3a195433b845304b21e2c3c687370e761f2c3d183f1060613b435286cc9d3b344466d8d151cdb11dc22c8bd291db0a5468983151a0608a47364827845209543068d110c0e34546818cdb08ee116447647478b8e1d1c4134e9b80960952410c5c71cfe2082733c31504520c6418d8ce11cce346274cc31504520c6418d8ce11a320ae4733c04f0c16095230fc3e300ca124430f841490470e1467f400b9cce33841148315009e002c12a85cd1c19002e7338ce104c60c5411482b919fe3a3c684828d052a33ec68982c90c2638343c987950d4a1ab439d873f1a321e3441185e904b6002c2e38e978c920b1c68a4e9599ce06e41b64e8f9d1e399c67083151a0608a470686ad1a320df41ca8d0f078a1aec6274e8f9cce33840a2831504520c2a746ccff04c63a3a742c78b108e1e6a733ce6719fe0ae4735c315045239ac2e585cd070a0c4401382b69cd70c541148255002e00641c283110bb60ada733c3151d1a3a1468c83271a120a54689828d19f6098c6818e67062a3a1468c85e90c2608a412a80190066012c029830f19b634442ed83dd1cd6114c22c86771a293a366818e8d1d27342414a8d131d230b1c7324e8f851a0a5467d8d130c2609643c6873b0f260b2674382a719b619241648d149d1b090c18a83271a321ab43644e8b84c608a4146829519f6344c30982590f1a1cec3c98e8719b6012c12a86071a2a3a2632482a69d0f028c1524e8584521ab4305825500320c3a741c34b049d3a0609f82fa9cff1cec3c682588e9739e43a54e6384520cdc7314e7d87c2014c30684029cf7088c12c4e79908e1e4273bc78d10921e8a23ec00905fd11de23e856108ed1d3e407874e9ceb1ab41884e738452014c30682509ce317cc01d823c9cdf182c356831100320952476c8ed1cdb399c12a4e6b8146033439b878b04b103363a587cb019a058c1f84e698e7e208c2e34e678c0e399634b8d149cc70df4730c30b061a00642e682549cbf336c66e8135022e26f272ec5870a8616ca33cc2cb0ceb19d42e586789cb7089402c825a9cb3216c3bb49ed8bfe18e219ec6ad067a1b324f5c9ed097e12cc4f549ed9cb227ac25189ec9cb312e42588ca49caf0d741af8a189cab0d8452349f1896618bc70249eb93e212a44f54e53853a0a6430086389ca302dc2b74e4f879a20f441f87c0964f18bc3188b269c9b2104725c8330fad39262cb854909aa16ca320c62f142518fe32085c90c7d391e2cb84e50a8614aa722c27104ca33d2218c597098a112424a44278862109c29546999c8a1a6c34c8dfc9c8b378c34a8de48e031c0c38085e4887f07740184439887e146c21c465987c213e430484068caf196432b856e9c8715340e64e418a9a073a71fc8131c7b213c3fa4e3b83ba02ea71cc1e90fee20fc3b74e378af207a42d18e358eda38ce42788129c6319a463b4e2f88861172227c44f09351fbe2cd852b0e3e15ba3a4c7490fdd38b62cc840f0892130c24a4e2b855a0ba2714c5970992103c24c4e27881e165c26484949c4b33dc68082751a09388e2ca81d90df207e4710c71903a31dfc40d8862838f074428f81c69c3f06540ed82049c3b17f431c4e1b86aa0f22091c2f1097203140914e1983be07fa70bc1c90396023c1b54e158b1e14bc2b985a49c27345c68a868d1a0538462c784c10a7616a2058c0ad016215ba707c5df0b96013c12a4e0d828a0c3a705c04901bd) (q (ReplayFast.packedGroup 6 0x13dc0bf42a3801633cc11782211c1a0a8c6708d1700760b7c11c8cdd0f06029c4238791054906fe0058cf30baa188430e8d171a2617b4151413d86e6330c6628015004201a40338063037e337435786ad060e14ac09e8d1885770e1407442a3845e002c67982210c9a0a9c3ca88370f0e08dc11c83150076383467041bf845e00840a4c32f061d051e053829c827b002c67985f70442029c1528795106e1e1c11b832919c206fc0bc40e9845e04f40748021054504f611785d5065e0c32074cd03036208bc0058cf30442331413082931a2617b415d8cff065e0c3418586a50d5a04f40a48147028a3464670803b065208d43c18785108e212439a8791103e1e741238d1705ba0b7c687820519ba029c154829d0b8a004c1cd82f301d20f5c5a1439b87522d02123c64d0c22091a15dc2bb03610a8e197830a836308bc0058cf30442330c66282a3108e1e0c1978337047200cc01f803b006e34446708cdb07c205140bc817f037e06c427b833d0b9a1ac435780b10a5600c4208840308ca15bc1c3830a867b08bc7064337865e002c67985f71a321ab42f386c88663002c6798033007e00ec6888ce109f205140bf43118c06002c6798033007e00ec01b8d1119c2336c1f084f9080d0a8e19782a285f3345c30a864d06210af63c8878b054e0a942de800704b50a8e3c882a3057a0f5c1cf42bd86e6002c6798221054e208a151c00b19e61e2c67d82210b7a096214ec22105490a562a2852a852317ec31d428d80d20982066c0510cb102d616f8cdc8017033405a800b05220a7205ac2bd069602d468c42478552003c2e340b5819a002c1468d0905220be2025c1e303c200c2005c04b048e0cc40058295016a0f5c5e24295819a012c14a829d9a263a4468140b58096091c19880b5078633fc11280cd1d160dcc1cd424799f6033402582951a26184c05a8cff044a098c68382471cfe1e4a123ccfb019a012c14a8d130c2602d467f826300160a8c123837306ea343c1a08820848f089415382a50b86001c006825b1cee0c02025c0b519f633fc11280cd04c60a7430082470096341c12c878d0e761e4c3d182a3016a33fc112800b045211b4670813f05fe170c35382a91a32028c1a58e9b19b50a8e05a8cff08fa1e6a025c247016a33ec67f8225019a098c12c878d0e761e4c02582c5058e336c68a80a30c920aa2025c337019a098c67d82a3001602d467f8225048e09643c587370f1a1cec3c987cb053a180411488e104aa0b94019804b00a6013c30b8cdb1a22338472980a31d0e105c15483730b6e17a41f784ef1a310a8e1518e62862308943c5879104b60b2600382a885470a8c1638e12854702d467f82250b7e0b2418882a306790c4605a8cff044a0c442dfc0cd048e02d467d8cff04c61e4c39d878d1cb63a3219ec0b519fe089439f4247848e02d467f833d08fb028c476433d819a33ec30a8d170b7a02d467f822504c60aa43c9873b0f1a095c02c8cdd05c2343c0668247047e34240058d03078a339c1ec8bf8848f183c2e085bd0b6a033414e8601016a33fc11282470066012c029804f19b6344467080a308fa0aa468387910e6e1f2c729841707de13b4277833d1a31091e2df80cd053a180405a8cfb19fe0894131800b0452095419b846d1a0e338423e813f000e091a39fc2a9014e3a3223ec0b519f633fc11280cd04c6002c2de85bf05521e4c3ca873b0e7e1e343d2847d04ad1e6e05a8cff044a0c4674b82a8848f0bfc73b825684471cd400940b5819a098c0058d030446342415c8827048e02d41e28d0f08da0d2c19b8ce11a32341c09f86a7044e1e6c67d82ff0f461cec3c6831104b102d60668263016a1cdc3c5879b1cbe33ea3cdc0cd05220aee6898d03048b0b4c15d40b58f36091406682631a0602bc05a8cdb19ba045c179424597861e6c0668827048a0ae41318d0305e6384c08982d901ba337408b8cda97870334413824705721954338482785720af60058bc084470ae415e865b0682088c1b980cd052a344c11482b7002e209a15ec2bd0199088e0668223057b0a546898d0305771a4468b42238446341c198800b05b20aec1c28bc2857733740058d0305760ab466d8135022e2722111ce61019a0a54689828d19f6088c0058d0304520bf474086a719c23464027834f0c16095415e8e649cc30334131828d19f60a5468986130f461cec3c68e7a862318541884e5f8446096412b861500b2345c16c8cdc880f11bc20345f587ba17d427783f088db08a4027834904a9118e23684630add383e3ad85eb908e1e82188c2d71a2d0aae3d288370f2909461f08406849f01a429540cd819a3464114824f06823424155804b058a094430082f98dc6344a155ccdb055639cc68880cd1a3217d4127834919c200d41ee84ef00160cdc68383411a120c441f8813f1a060be439b875b0f36059c0b480c506c20d7c17942f9849e0d2467083371a0e04fc0668d190d4e089c00582f8862304fc3538303844e1f2c39b82f98f420bfa155c24f0692338419b8d07027e033468c86a7044e002c15c82c719fe345432480a305521e5439f87a505fd093e681824f0c02181c188424f819a34643668d110bea0f74114824f04a60ae416282c70066013c67f8cdb1a2a338411280a30c92116427782a907e21e4442387ca849321243ce40cd8c16) (ReplayFast.packedGroup 6 0x14019826301c908ce681800f1a0e002c679831704f20bcc1248032800b34642fb86a7047a0014180413d9a06002c6798237027a1e7c41b8787006609e4119413d846e01a4681800b19e60bcc131826504fa33ec689861d0c76179c2fd85ff1c263444169803f027a33fa11bc00f1a0e002c679831704670f5c68440e58bfa18ea034c0071a1e003c683837519fe01a41698d03001633cc072826304fa344c30e8e131a1e003c683837519fe08b41b9865505820adc00f826081cb340c0038d0f001e341c1ba8cff00d20b4466e80e519b6045c0058cf3006e04d41108233047200cc2f985ed062e34546898d0905820a4c4d742339a06001c687800f1a0e0dd467f806905a233740728cdb022e02840058cf3006e0b4c68b8787106e1d340648e130d22114c32a82c11a2617ec33940e5800e343c0078d0706ea33fc03482d3045a0dcc1984069800e343c0078d0706ea33fc11683731a06002c679822119f609941198cdd05b2345c30a82590f16211c3c180e519b60b0c68a85f300d103960058cf304ca003c6838221006e00cc11c8315063a0c7c2f385f919c2039468c42339a06002c6798cfb04ca003c68380071a1e0dd467f83730442039c02c82eb04ae196c3c5878d108e21243c1873900660bdc0df8cdb006e028411c85bb002506fe11680af057e0ada0d8c5b90b6a08843c787a504b208cc17e4007800e06c467f4007800e002c67982cf1a06099467d41b1800e002c6798221036220dc3ca8d0304ca33ec16e82db066506c60d88787000e098c0058cf30442340c13c8d09037e345411b8d1907aa0dac18a83471ce2338211bc00f1a0e002c6798221063e39c467083d506860daa0dfc00f1a0e002c6798221037e346418f823d007600dc6708cdb07a20d0c16583a4837f002c6798221062208f418a83d106d506c60038263001633cc2fb8d191a0609e468483d1068a0daa003c00f1a0e002c6798221000e33ec16782dd05b633fc68b8cdd060e1e5441b878700660c5418e831f19c2346403485e70bf2039668880a789f21b3a034c00f1a0e002c6798033063e346411082390622384a003c00b19e608840348cff014e34542f98649000220dc3ca82a90006001c11c81bf04ad000611087870f1e08e40008256814f03941c1838106e601a467f800f1a0e002c6798221014e0af418e831f108e338468c878304760c4411c40e5801e341c0058cf3014e0c5418b8d0907a20e7a053c06919fe002c679803304b61e0c66e884705c20be2034c2d71a2e185473d878b108e1e0c0078d07001633cc0198315062e34241bf83d11c260b041ce4033801633cc1108235046e00cc01f803b006e17cc2fb8d1119c2336c68a8d1908de1962007c00f19f606c419b80e50f06211c3c8878b00d234240058cf31a0609e41108e5f04b2095c67f85bd0591003e0078d0f03620cdc0728783108e1e440058cf304420b3c16e82db066633fa007c1b1066e03943c288490f3a1e0c423879100d234240058cf31a0609e411083c505e6003c66d811719ba0b7c1688d1719fe19341b7400f9a0606c40348d09078a0cdc0058cf304f203943c187850f12211c424880f0f221e743e682f306fa33fc0538cdd05be003a053c11303620cdc0728789101e1f343c188470f2208bc0058cf30442330c66280a70552192468a82cb01c2114c238846f1a220c2c06e802701621ac4189430b801633cc01f81b1045e0064024830b19c20cec2fa8d1886fb06c411782d30663384c161c655015e0b0c15b400f9a06002c67982211a2e384c32686910552344c001800f014618742fd8cdb0c7219e420b845308de34442fc83ec849309243c241b190460df46878d03001633cc0348d09078a0dcc13c8221198633141c48387066203943c18785108e21243c8879d1d0e3a241798cdb1a2a044c0d882cb01c10cc6681800b19e601a468482790442330c662831506460c946708d19066208ec11c8783108e1e447438e89054e336c68a864303620b2c30186768477002c6798cc3198a0e6a072c0691a12002c6798d0304f208ec1c240e181c2005c072439b8bf217cc6888d1500a2118c32c4385801633cc1108237046a17dc1988d1886df028c154423b801633cc110833b0672346467085f7007608ea19bc0691a12002c6798323064a338468c8309845e0c2219ac6090d910cce68b8cdd060f1934183425b80b20884199825b0b6a16f411b82a3060d0cce110878b0f1a211c42487830f2608dc2db83068613051419f8e74860f029c15442bb8b0e13fa151ce790f05091e40787cc837f39ac3c141b188ce11c42b741498472098c1b540e983720dc205ac411006101a6117800b19e608846618cc51a0602d4131826504fa33ec689861d04c20084033806906160c4c18a8333066a17343578ce11a3200ec2fb823d0f1218f44078417084e1f3468883dd09de0fba034cd03001633cc05a826519f6098c117827d1a261874130806700d200846618cc501d2052209ec221014e0a943ca88370f0e08f2074c5cd0d5e0c1c295836f0a9a18f205ac22f001633cc11081b101d20dcc15d8cff027a06fc1308293065e0cdc1c48d130546178435283090d5a34641c28783108e1e4440f829d048e029c05a8d16870b002c67982211986331411b8239065200cc01f803719c200c46888cdb0162))) (q (q (ReplayFast.packedGroup 6 0x389a3fdc81b0ff51d663e487588fcf216c3f341ab8eaa04920d1c1ab0a16068a231c5970416118a470c30b105521262ae855103d520c60d384710f81209e26f853302c61afc2bf84f487a313941e8400d89ca0032411c6350a7a01dc20584ab0845208617683ce903f20cc41848198f820f3a2f4c5350bd10a2e6e9828b1c491ffe40c881b0f8a0f3a3fbc15903d511b62ca846c89ff139427f47f5828e1fb637487878f0e21323e6c3a9030e0f240d882f28f8f043c3438e288f730bdc3df47b38b0a055c12d8381034d1ebe37c87a3875a1db62c9876c8f4315042c284df02b21ae427a879f8caa1ba239cc4df02b21ce23cec17702de00c23cdc6bb04ad1e4e31784228f23075c12d478f889215ba32cc57d0cb11e360d081248f17058c2bf86bf04b11e1e427883a8f0b1dcc40d88548cb31bc436a84df0a661ae432c47838dee1e0635d870c8eff16e4372476d9c4207da39fc54703951cee26f87398d7213d239bc5850a821ae41b1473583ee06c41e646b18c5e19a46d6414982920f2a357c14d03d51a0e2a38406873b039c1ce4677909e1db40f546738122390232cc4f50fea1fec427881b1076217442a86e50e2e1a2c38446559c7a20ea322c08500f600c2321c6f705ad0af636a82bc84af163c29c857704ad18f642787b28c4b20ec3744623861620e230ac85b0ffe1462309c6db0dba1792308c62f1b21180634886ea8bf31f243e345f790c217ce41987ec8bdb01d40d445eb85e20f3a2f4c159034d179e0628d228b8b0d940e345c38a7215e42d245c18b3a0efc70c44ff82ea13fa2dfc53d0c5e1baa2d0c53709761682274c4e90add16f603a80008b7702c401845b98a26108a12dc15703d502be0ea86f1075a07ac057825a8b6f16741d88e1885fb15e417e45b581fa087a1bec7bd0f8a216c40d877710320df40fb42bb89ca0aea27bc7c90f0113be2c484d30b6511f62bc853b05fa069c40a8471907e1d92237c84f109a1c3a236c23303ed05260a4885888cf16741dd8e1888cb1674231c3bb00d10cde19b8776884f166c37f83bf0e51101e272858b09fd0fbe27284fe87a30fcc27d43af889211d21cec0bd02650e6e27284fa8713206c40c438583ae07aa1c1c1eb070308e43b1409f830e0bca04ec3a70795005604e8015013d0dfe3bb885b0f7a0f2a1bec50b0b490dbe34186850bc90d8e0ac825989be09621a3c6f70e190cce2c98332866f216c408425b8b26096a199c5a51022216c12dc77710b2096a198c85510361dcc0f5431383ba03cc0fe42938a6a137c149431190220c2e42d8858819b03346d14307822a07a217ec53b0b490be6207843c85ef213c42642f38b2a0ea40ec81f685c3214416184f485bb204c70a42d78ff6206c42a870c85a703143348d22859f1fd4164c84f0fa50b0e41f87f6857b164c37881470e320a9e426884f10b90a4e27a81a7051b1fd4427876284b707dc28b871884b313d43fb883f0ede07aa12bc70d0b4a0926719884c848b1574386423d8d661c3211dc81b0efd08e6427876c846f206440d884284670f240d8c7770293216c3de41478de21c3209ec777015f216c3b5406983223862019c5971cb9003e0ee81fe801b162c1f984fc80170d7c2a081a880131894311852a800f08ac312828c800b0124071400180d2340c0078d07001633cc1108001022600140048cfb000e344c13e85ed00661e0c42387910f42207c09e83010022003409f829d19c233fc16982d11a2e337430881170b8e336c32280af0092345416080dc827b0014681800b19e6001c689827d00661e0c4238791001233ec03482210b860a9c1228cfe81d3210c01fc81b0ed1001e0028001022601a468180071a1e002c679803f1a1209e41e280330f061e1442388490f721ebc1d7836303e6066c67383d9043500fe0028069001e341c0058cf3044204f468c85f70d4e00fc1a18ce1007604fc074403f800a002467d8293007d04f6002800919f60a4c1a2803f87ae0daa002c00b19e6003c68383171a120c74670831507ae3a52000cd03000e343c00083c3078a3424673800519f600fc00440a7855a0e92004cd03001633cc132800f1a0e01a411080330f06211c3c587a104ae002417d403f801e341c005803f19e501662938436800b000409e80071a1e340c67383c51a120f0c034800f1a0e002c67980591a26029c41b8005007f0c5418e803f06d9029e0348d03001633cc3ca86911a2e0b4c16f8cff028e337202cc00f1a0e002c679822105260164053803319c21e0c09f88470f420dac18083450d4e346209ec0071a1e340c67383c51a120f0c034800f1a0e002c679822104c601640538ce1007604fc1b583451a3217dc35380e9847a0c04072c5eb0f05029e1a180e880b3003c683800b19e60c5418e8371007f06e4670400180d2340c0078d07001633cc110803f19ba000467d82df05a2345c67f864d054e1e4c424879d05e6098c13e80e480030994179879f106e06c4000403f9a06002c6798221007e33ec132805905e63a1412b403f827a08cc684800f1a0e002c6798221046e20dc3c38005062a0c7418f8ce11a32029c68885f9007e0522053c609014d08de0348d03001633cc3ca879f028e0bcc67f826304fa0b4c072cd131c261874148400580d2340c0078d07001633cc11087870f4a00cc13e8d130c3a) (ReplayFast.packedGroup 6 0x1bc476dc6d51db520a607688289dc7025c01081789dc31bc438b4edf86b2069c76ec5170dd13b6e340871688bb156c22e4ed9904e1afc3cf4ed78ab21c5a714c54106b238a276ac5f309113b4e3788ed18daa1c5a767ce3d09e13b3601381789d9717f470e85d50d8d3b2621282cf09e13b1e3bd87eb10513b1628a86e303513b0e37c8e138daa1c6232bc6b31c25123e32b848f08a13b0622684749d7f102c2434ebd8d721dfe317877e9d77144c37240e38156038a75cce7f03e93ade08084969c7316140ac8e390e713ad608081389d67061c0ea81f49d6315e42d281d510223abe72c81f4827b04f40fa431186221692756ce3d10261692755c3e909e6116c754c7e30ff13a462b986bf1d213a9e40985a289f715ec1f484fb09e520d6242869d0e931d2441a42c9883a0b2422d4e9b9d361ca23c9c40b0f253a960ca80309d471b5437887189d4315ac24d4e9f90921c3274ec6690d3d3a6e33d848a9d3321443864e978c12100a74ac65509e11b3e22484928d971b3c2e686ca8c4b14d435c857d09ea0a4c71e85170c493a4e3178df69d23168c71f84f49d1f06540a54e8d859e107a745c7430b8d3a262ff84029d0f1a2c2424d1188e2200c2a08d110bd13a162c28346851b0a340d24e819d021b9273fc0e719c139d64018e751cfe0f9c35985028eb7088c3ad465b8cb60ada741c0530c1a0952740c513083939fe31786ec9ceb3484401862f083a144c3754e718886121212dc23904b539b6313829e9c1715e47054e5587360fbc0bb84029c8b116c2ac870e9c6f0144201473d8e7a0322711c4490929216e3308478909f1a04242474d8bfe0ffa39ec73d0e99211e2078434907f0534203483d8086011c27e483780c214aa419c14d0a0120a62c88e74904b151c736475589561d52407c57f101d02be2c280ae88fb163c23e43638afe0d8a1bec58f06f9206e2c78e3684b7161412d480d875a388a2e1c58f0b85202e1ae8e54901309bc7224227844e3a02403c2251d0d1f261128e888443088473841f98b2a07e22d4c58f0b510bfe11382fe8603089c18042fb844e0bea154c22505510a9611282a487db0f741f643f187ba0fc2243c591090d13d626f84f489e3137c27845a78b1e169a38cc5930e3107ee2ca81fa83eb16540fa471b8b261c6a38bc5930e2d1c762c9871c8917164424544858b221212244c591091108d611082348f6f1f243db47ad8f921eb2402c81b10091dce40d87728fb3206c3ec473d906e1cf23aec8370eb91f8e41987e28eaf20cc3ab47db907e1f6a401c83f10791eae41f87aa9003213c40047df909e1f7a3e7c85b10051ec642d87b08f771eec3e7475f90521d7a111c8470445171e41285c68abf20342af48059016157a401c8070abd2006404855e8a33201428c47db900614623a2c8010a31111e3ed844680271d1400947418e82004a39ec73d002539ee36a87a38df207643d145a18b1e168273cc5fd0d9107de2ca81f69c1714ec2d1c58f0b450f462a2858b07a113be2cb84ee9a2b153468a400f8b3a003a2fac03d0be9113e2cc844e84ab08a412a42538452094a1ffc3e107fd10161f08404829713ac0a5424d84520932130c22b04c116ce2cb85b28a07139428144fd89ca13f2280c4e50a0111461f2845088030f8420040ad815a382a201c3e1080512562cc8494882b0f8c20a42b7845a0ada24bc599092d124e2cc84928933166424c449b8b32126a394c59b0e510c3e117830e861b08bc18642038b3a080a0fec59d03f907fe2ce81fe840316741004e658a92399270fc59d1c3d39de0c781c8840b16741024e7583ea156c2434e73889211e2737c6230dd1108631a84209cdb072c0e7816d0c890c4e2ce83129cd70f9c733c66108ed0b8636082e09ccb165c2c484cf0b65398e2c287689cc316141c24d038d8239823eacd030fa9396e42a87e590361f92170c4df0b0a0b823ebc7fb10a90b2616487de8ed307540f547678de2161438642e18e1a058c17044fb859e107217ec58f05f9108627280790a820d8472d85170a2606a43b387691066206c3eb884308421bb41f386b309f503de07980f700611ce62a085850e7139862c2880e9cbf06442e045a58b1e169272ec6f704ad396e272854106c218d472d86eb0a2a2104421883310361f5c3b4842103460f9c0a684fc9cb715041b080790c6a06a407486ea9c67082c0e540698b2e082c0344e298daa1bc42c286bb0dd220ec426c84f109a1c32712c83b0dc938862ca818703ed38662bf81590709129e2538d069c2705341f74e0d829a072a1e6c3a908da142c1e64d21907e1f5268bc81d070a1dd63e487749a2b064410380910391216637588390f4b216c2c988590e311db641b87a4866715e437c81d7075a0ccc28585090ed926be0628d208eab01dc3aa483181b200c2279c4df09e51dde41883ce8ecb06a44d787648e6b165439a43cd8b2a0f343de87c110b620fc3bb883d03ee344628b86ea904708e43df4755904604943ea883f0ea9343e2bf87f69a0f102c2114d03907e20ba67fc2151c9109662bf825899f7058c0f5480f82c609623a1c013101e1d0a679c187034d339e226856e99c302f409a4cdd936e03145e94cdb86d6071a662c54d012204ec09c80ab01c6013402484371987149c0e44bc59c961d9a5e1c83d135f20fc40c48ed8202)) (q (ReplayFast.packedGroup 6 0x192415440e581ca089a180c64f0ca23e5c3884011860200443a34ff98cd617927b2c1d50af207a2297c52f1ec93fde01b82348e63166c2cb87309deb06bc77a4fb7876a3eda7fac54b042a13ba7f9c54b042e072a7dbc20d1f6d329625a8ca4994f128c2548ca6994b12b425d8ca48ca7194c3374f7180ba06bc7b84f57894a3d5a059c143016600c26d9c5370b5136be53383d114d1360629e862f1e4d33de2a3808502e60722219c0470bfe10cc2014cf19bf2378434b8df699df36cc6c086971b5d2e4631788b88c471b543114aaf8c622aba194c62f17210a0e141827d04e20a24677428386520a0c1358cf686530ca46784f858c622e2a7b8c043013525a648c891d0c25257e01180250c25256e4af84bb096a256a4afc95f095225a266eccdd157d3a9e3188aa89bdf08240ff4dc78c622e3219bc33703e937160eb880e9adf08e47534d519f0a1baa6a3c08b010200c2194c2771b710c967b8879086470dd46b74027804e05fa0f8c1f10646371c1938d4686470c941918d5283e337bc6a883291b890126024817e83cf079c2a981f09fe31c547c14fef829a00327f6c5750b453fae1dc80f68157013405580de9fd31acc1e84fe7809e140a7f2c04f00a613f27f1c5d10036178c0bc86c907dd3e4e7c98812978b1504317807503522f142124fe1881603b476341a78a82069a7ebc5811fad3f7e2ac84849fbb39945fd4fdb840615ac293849a9fb3200c2df4fd78de219a42a18587006612742218ee510ba1f7c17b845b1dfe1c22431c4430d02117c4318716828b150c2c381450d5a0cf47e94fd58c061b227e8c39b1fa20fba7e9c6c90c1213f20a2c3ef073605147e8c05102f13f3e37886238dd2188c38b400d8a8a00327e6c049009a13f27e5c07d01f204ca07bc19501ee10fe0ca82030402065c21f4fc981ea03e40184fc7810e01f40184fb1841a3ec27e2c1df04013f0e28f852708753f0620980fb092906560ed819503fd3ab62b98eac9d1f076c7474fbf876208027dec6e90f0e1c4a009c0c300253eee40982fc9f73110c2444ed98a663b62755c5330f153a960cb8ea4909f12cc221840b109d3a1e25984431d0e3aaa7dbc0fd04013ed6299853d14ed3ece36a8aee9f630ed47d7c0fd04053eb63178b569f57152426a843c9f530ed41014fa78c5e30827d2c1d51c413e8e40186ea9f3f19a47cf4fa1818a160c0f64f9f8dee1c3a7cec10f04013e6e228856e9f331aec72e4f97900a2152544c40b15110b5e16b84f49f2b1bf43944ef58282066212ac04f0c16095230dc5390c352a2603a8ef48c3714cc2a08a888c33186c30c852a94f314e42a0853d14f13e4e3ef845e85bb0b742d14f918daa27827c7c5331f1b1afc2bd879e9f170fa42794f898fae051a737c6bb0de239bc38c4f878daa31d27c2c2370b453e0e36a8a549f03150440184710dd6145c0d34f7f8a661ae42be879e9efb1afc35d8a8a9ef71ae46024f7983ae16140f64f6d8982169a79dc5790a723cea3b4c5790ed138fe7b6843488fb055c23e42a78de20eb474282a70e311ebe36a818703aa1eba3d6c38303491e9639c86f10d720b5a16ec7a51021060671f882682fb08e416e4019830200640be432b89ea1ff43d6832a9eef043c7164f6f8d721ba2734c57f1ede38523ddc6b90e190c1e00b8096851b061c0ea853502b215fc14684f50fe61ff472c8775060e07d21f6c15706b211f2009c0c5017e0fb43dd8012888f39a4223406f8e8e01bc0094f758de20b827b9ce611ee338d417e4f6f902608e43b44f6d808e09427b5c3e50add3bf635d8efc9ed313c47b3c3e708e93d962b985a29ec714a41024f618daa1ba27afc25d05313d762e3824707d93d6e7ac8361108600fc0d44f5986c218c43764f0581da3c142444f5781da04827aac0ed03e93d4e3348ac2820b077408281fc9ea318bc29e86d50b26110c2058681090a1fac2f98f3310c2155c38b4f4f8a7a102c2c881d501da122c3f587f11e6613dc28881f49e9b07540fb4f4b882a14aa7a4c84b0e113d1e0768ebe9d5315ec7178ea909e1218e3f288629e8b1bdc3e74f33900634843ed86eb0846060c1a98f329e871dac72c87e71e173c2c0fa4431882604342184ecf83ea0f9c76787789e8317f470e8f3f8baa1b2279ec06d1d791ede1bb87b710ad3cee71a85a49e731aac3644f378156037279ac6ff0e513cce03681ce9e63103c2494f2f8102064c0e44f2d84720bdc74f4f2b8b16101c27e86b307ce3a02794c55908bd3c9e4018d211d013bc63348ef108b53c9642a83890b4d3c8e22187ce9e4314a40e54f1f881639c2756cead09e91016202860508f13c761028103820604240184f1b85be04e2323c6470f9d0cde19b85a29e33023c0e34f178cc211ea78ac08f039d3c4e24581190d413c4628d852703993af669088031d79183630682509e1f14a40e74f0d8322073a785c515090d3c262508e709e0f0f9c21d4f058ab607d2781c67b0e513c0602f829a9dff0f9c359839a9dfb0d64374480d81da20323cfc79f09e93bee3eb87089df312142fb87169def20f414f4ef5830e03b40d284711d8d3bce20580ed1de63b1a146c28d09e93bce69084229de315643844eef87ce053427e4ec58a7e1acc28183e7084a3b1420f4eed8a2a06a2775c0bd08f53ba622f87e30ee13b9e02d80969dcb) (ReplayFast.packedGroup 6 0x19a44e150dd8d96365a86dc543057543663f385131ce1435e2a4840f099210da05ac3e30169435617b870aa1631aec85850d386b22fe2868c14d1ebd433e33d8e709c7f132420785491c7e0be2866c8031a421bb477f841ca1971d5c0924499881e1262832d06520c5367e31790748e9b367c3a68da6a19314344004fc1899a3f02713c0e71c4d431e5e280e9218b0f9c861c6b3202103a62a080750c5e06a407486e6a183133401950bf8b023ef4385850f10a2200c37690bf08863d243178c7ca17f18bc64b42d782ba0b5a828c44320a141ae83583c8a17b16048364fa38d3a20d441785131f4542ee22187e70f9e143473850b98ba2178c3644f3f8b923cfa6b1c35f0f991ede3db83469ac3173c2f086c89a9f353c6b186971ac142de2eb85e10dbe415a77dc5e10bba0f9477d50b58ba2176431c50b38b9e175c31c46198c3218e2858c6b91861287e2e885d90c75262e2e885d9045608a431c829a8f3f14cc3cf460d875a296203bca1f00ee262a216c42f085a0a7c029860c90b31b5437c83ad10b142be0278252a15b132c75a50ab8c7e3642854ce7d2021429e35486c90b921b7a6fccdf91e824042852c54305763a5c7af4403885e20f420150a388220a52850cc3f075a31e284bc29f0532187470e502185de18c43514e898c622eda700d02110a50ca631883289bf310b474445fb8a661cea148c5fb212e0a426f2cd4b18e11a4e6f28e010d2637e284fc8030dd942763038252a13717f479f863aa13317ec31c90978ba619ba84ac5cb0bb61b22846d08d1fa9424e35587050b963ce2848c9e1075a2742751c6f11d45423e3178a58a10f364c842cd41034233aa510d08714820d5c5105013a11a42127a4c6f71e8a3d22751d0131d4542362e685db0cdd422e25c8da89e8b16547a2507d8d7641f207dc0fb0271422630582529cdf1b54737508786b20d845ca50858c061b1a3d1c6d50f453e361ac8f8ca1070ab41724499820e126408680309e033c0414f508184920d1a83fc6b90d763002780cf01012d3b0e1d68ec2a0fb14e42d28815100611c476f507b8c161b227cac6030ca7194c7ca866ea0f3189c21e5077907a072283ac6bb20c61e1e3c386e6a0e71ae482647a3830e1e8a838c62f1e6541be35f904ca0db0f2423687bf0aba0bdc3c0506b8f721c2a834c7b907950be62a484c905f10f360ec83cca0cf0bb45c550658f720f3a82fcd830b6237aa39ac1d907521cd22a8c5510e1d3ca682f8d928aa3154479450638d764186334870aa0bf16c46fc505d8a820d7c375505b8752409282ccb3f17e203b44e24ca38886102c81f4c1799461aec35c8c169947306435f8ca2a0af0f8c273852aa0ab034406b80309cef151c0b68e769d2b14cc74a414b860a063c0a54f218a3a3c82035c19300d5330e28d8cc2a00f024480c9006a0a715340e481cb012a0daa828c4df0af6200245ec8bd117e00c2827c8b7116a00c2557c62f155d199e0ba844e87d712cc33383eb08b51b9e37385090dd941362bd85330c5e0fa474ace950dd93d160ec8f449a9714cc6a5444f86ce3c62083c107089d412e46388c9006141262ca89d113b2277c7cf86f703b2110c7cb504787522742822c19301060722821c09506ce071a820c3bb1f8940fe36a86f90d023be281bc4a3088619a43179036a07b1b6c187503b8cd218bc2598443081620d281cc549099216ca7c6c54102ba3e3281bc53d0b021ae41f48f270fc2116a781c40b0886137c2bd83e9083a1f443f387cf090a1bbc78150358406080428f85650b6540ce2c086b907d20d1c3eb84f0a0631334816902f8a3616ca816c1010d0e1262815c3ef1ebe1acc1f38e4d8dda393420e5029899a16cc28d851f092a15ac0fe4f8b8af63e2a678c5d9045608b42ef868905c91a6634c8cf09f9f1b547e750278b023e7a7acc5411eb13a4629c8e90994f12b46534def832237ba77ac05d1de93ed62a08fb48cb3164c32c501f8322407a7afc5431ebd09561a78254a0071be41d58e129cd314cc80d47b582c639a211dc3770f6a18f411d885d200540961bf81f8a047168425d88172043207c351501f841216da14ac4e50529123e72c85950dee0bcc0ec85110f9d02de2b780b7091d1fd636a87f4a03b01842148414a037340c2ae82e0a02b081c0c881cf0626191247bd01511ed405e80b890d0d72244a80cc5d70b9e18ea80bc6bf0d7625ba16bc6c105ad405633488eea027217417b870890c7128c43150118a86161c1cd500f87ca0f8c2668101092940361f083e50b12134c2394df787c20f8c2eb85cf0a92135421a8437012618ea6eccdf71bd209b46ec500b87c217842e7854709fa0e6c0ba86c8a0131f5c3854efb8e0a15ba6a5c6b91df506be0d7852a862f07c46ab83171a9520260368132850718bc44e4269850609a44048dbd04f633f2803c3e107c6153421d50059f863902801c1d920030eb438c851703ed0e361c6856e9fff0f841f180910a9a10da134c2831a0a370c1348dd29ffb382c71a87909d0f08fc14f41a786be069a3eac4a91a0e1f5435144fb8816160c29f83e902b213cc27d87f30fce3a1a77dc57d1df613d274ec4b91d393d7e2c384fc86c714d41b1470b8e161544389407d80fa3d7a3aec75d0f2938860ec8e208e630f0c3984ffb8c420982388c1d70e6d194602f82608c9f)))) (q (q (q (ReplayFast.packedGroup 6 0x41b636585690ac63ce41fd860308e52a063778256930b15dc2d241b19aea06c4540854b130a39947fa85890b661274888906ca22f1f04889c8030dcd41b61aa8c5b0c5e41b43e0880318e61afc373511186aa316c82987c120db0d542f589de8e931a843a4848a950306c41aa83c3130a2a04365836d1b2e1afc6394a819cca0d54019849d09a6316c4ef8a53030e431a4c2c1b1015a319214ec35522020bb45e1429782ba18920d8c6bb015a06c414b86cb130a2a0414e89949dbb17e43fe4a819fea2b924c2c6bb052e1b2c1aa8d9707860db214bc1b1015a0a5c4c28033093a161c2a1835515c620a44ca49859cca2b9234bc70b079e1a5c37345538d760d541e487c110060dc4836855308d90dc62858edc852f00cc26981b1015a2b920d8c6bb06aa02b41e18e69221606c43658d97074a0a5c35d89db053b0bc46c1429787860a5c7fa8c60852f2a041b88e6509a6036c53b813b0c5e0a5c6d841b186aa07542c2911100660f0c4c291130362133c2648c5f01da0bc41e787bd0f7e396411c81f503d6060c14e41b183aa0d542c29111222600cc24e85870a8606c42628c531053414c40cc2f1103106c60ea83551052142c29e8c5505e203b41e781b103e920a635d835505e20f3c3de87c11cb21f9c40190530dd2315428b85131051444e019858506aa445488984cf13ad445626289d6a22700cc24e898993aa12344ec498586aa07548858585222200cc24e85870a8626145258e6505e229241e790530f812616019849d130e39942628985091a2622888c033093a161c2698e49099a43c6629848d18bd4366539848d14fd03060ea85810f7a1efc24782390182349a155c2ff05560aa283ac35f19e511562c087cf08aa1c3a722c3a918810cd627e833507dd02b60568d9e818311540f640ad818202b45664d278fbe0bdc72290c50e1503060568d27018235d40ea85810066150c24e90750d660aec808814d07ce07ac3b887750fc6215c3348e458b02391283ac03303aa160483a89c70cd2031438590bd8f0a07b283ac581099a13545ff8bfb1e0f19a429e862f21c21c2a246c40b0c5e1232056c0ad20dd123629e85870a86433486c40ad87861ccc6938355018200cc05690f120ea0bc4317899509aa2b8a056c0c1006612742a18d27217a0e9c0ea80ad09aa13242468f069e8703b42218f4303d93c1e1aa910b0b0219a483190f120ea0bc4176884b10aa189c4bf89d913621f9c3f28443012a39c422d84091e0d02b6056848d86aa43c43489074815b161c01986ff0b361aec1aa84e508a60f0c88884cd0d0e3cd46ca8db70db60e941b5908d0d9238ac1568609048612347af82cd015a15ba888c033093a1aec1aa91110b0220ec3f486e70cd218bc62a8e710a0e144c7de51118d76160422983c304720bdc0f681eb0e1602f40a686611ebe39f41d290ef855a0b3285ec6bb06aa42f487783c8a21707540c385410f6543be3e0850b21dd349e6938c0506aa030463b80330a86161c24e8aed03aa160c83989df09aa133462d8c6d0a7a18bc829840b21b340ac3b786aea0e7160c06282f103da208c1e7506f87861cba829c62f0a7a200c86685130b7d3ba60a681c8818303046cfc3c3073d030669380c09aeb0f0c3994d2787860ffe2cf873281830ffc60080c107fe349c1aa8d9f18ad349e63983ff8a66030469386b907fe406c5fd8d6d896643ca1ffc6cb1a4e1ae406084531ada2b4c1f48da507fe17fc3178db09adb0d548398ae29a4f0304693880f183e12cc7bd90f2901f14cc35f880e9a4f2c3456d835520dd171e0628ee91f410a8e1c181a68183030460082a301821b2c1aa86bb18e243c483a82f10d36276c26a8daa85470304639429d829a414a060d10b0d720dcc36583c30b8e2b341d286691b6a0b2c16082c71a4e35d46c18d6d01820bb47fb82a30539171e88586b90af614cc80d835515d619a483190f120ea171c3488fbd10961a6c86c8ae6a217442c602853315da203e0ea880ea21f0d54600510d86aa0d7c519510b8d7e3dea884c35f14a5441e1d483c89c370ea470d51059b022142881c53d0c5e18f2880c3571c7d43fe1d48bf6a1fb0b4416650fb8cd214f431790e11f3d3a263178e88a1f30d4c23650f78c6218bc5d750f587d24192879c57b07d218bc70950a38cf60ef439450658a6615ec2784e278326428a39ace270a161cd2713c3a91c4d3a0635683909c4f1cd428b8e269c9f0bb4318835d0799384e29e8e4e90b316041a3463d8daa07641d686f910b2384c42e885f0c7a200c372831b06ed1d362298a5914be18bc259874c9c9f13c43fc8e3d1c9620ec7404e3f8c621b9a713ce4f0dd119761d483470f720f22228c65d08a114160ec83a9068e212c72c8505091d171e33484c9081e1524229831506aa419483a86cb0c4e1a6c7048e3f0c0a10d2282c4411c4e07e201cc4a30cd2110c2c0859503b21bdc1a38f491096215442885050a1a143c27084e30fce42ec3f288030dca121c33f867d08b6117c31580ef01e2171c01c8742a1e30d5483250ef90063b7286ac6a321aa20b2876ca5f206e2972542c62f0cd216047cf903321c22a123a6c3e90e9943ae3178daca1d3102c16450e78cf63cd2872c51703e9438e41686a2a1c3102c22184b3109621543f387e50fb2121c22f8d071013039c05e8808a1bf) (ReplayFast.packedGroup 6 0x18bc25488979b563b2c6d343418b1240c20b4c1690682061c1af803309a612747328995218e2b8a1a0c16906be150401984c509a612742a18e650b0a27340a682bb0d6607540c3835f1312431c88d8c5482d327f401984c509a639940ea858502d225fc5268a45044f0bc4076905a82d31314269849d0dfe2234444897f14922934178853d0c5e03b42058749077a19ec79a86d102461acc8088fdd08c211a4888861282471b9441c883b0fce0bdc24385590e1901560f1804b0f3a0ff441e8054818341bc09180c115c9048e091835f0f9a030456f812306be1f34060866900220e5c33a8d93065e0c5433a8d8b1b260d141a083431ad635046da803b027e089c35c8e0f02d121667e680de8fe3116c86287088e9b0e5c55f437f87f220f47e680559fca0152091c9fd01830754060812306fe1cdc630437f8246292a110c37f03ed048e091835f03aa08844bf85518cd2161406284b903da0e763b887750fc6215c2a8422182460d7c060839d0442135472485610f7223b43a647b98b0a07543dc474d8cd2297c52e86b9094636a48098daa844316140ea8221099a1d343dcc3a91f3e212c42a8e590ee607e40f680e7017a04da110cfb504422a1444d889714ea29dc35c8038873b19a4091835f018216140ea8011149e1ae438588550ee61fec0f6906507d2115c52484d50e0d048e060812303aa1cdc1ce907313b50e760ea818708da0e9c39b87cd00220e743348c3d091b123426a8e490e0e1584251875391da31a2246c48d099a1c1c2598c568e0f333c6d4448d891a12cc2518caa891b315c634840b08861154243867b01ce38ac5eb4455893e3c7a1cec1870b0a1fa43f587f1047211c427b800b00da0e721e2c1671c1e0bfa091c1d510b203042c2866902460f1452f86b9209a14cc3858fbd14b2212c42a88510a2e39643b98803073a1bb4049863114350f1688387b91f3d08868768a58824719a4060858503aa293c29986b920d61c2c7de83a71096215436885130fce1dcc3fd8f350d0e07b4832867b149a115c73840c18182048c1af8a4a8247030409185870a8615044e6814d0066061c0ea82bb0b0a08841e290390d66275c88d8c5e878b161c2a184fd07ce136424e9115178a314a110c49d099a13548784123806612742c385430b0a0754091898705e20f3c3df87c10472414c7318a73029a40e415d8a7f0d66446a091c49d099a135486c40c18066161c110845506be030481c849d0cd2349c3a98a4d12fe03b409140c188aa0d7c1108033093a00441e2848d0e0e03041e582f112fd1c1e4c082f1176912361de83971acd0f161af83c5091a292222ac033093a150c2c2801108aa0e9c6668541139a053415d86b30d8a1c1c3298669068a3ca2666c22103aa2166839897e844300cc2c281d50022165426684d504420d7c6738859077a291452690fb149121661af8033093a161c2a18ccd1ace0e5c6b986f71b0e21646ce884b10a20d343e784fd08860f9c6c08a749b0f161c2a186b30dc6395480885ff1b3135ce52c86690c5e366c84c8d989acf19d43348d9a99cf08841af803309aa127400883a9078a2ed43348d7f199f0e5c33a4bb594b21236334862f1a4e438a110c03309aa12742a18585002211541d383a9091a15044e6814d05761acc11087078da219a47de42218b0e150c0a684fd1cfa0aec3628033093a0c5432987071ace3ca419d822101ca36124e6ccf30702398a383c543068a0aea22ac58503aa165423683c90a221ef43df87c104720bdc693880303da0dc43838454891b07542c28033093a133426a8a4d091a2922422c53913091f262be85fa873b07540f6839d03e900461e180110e5d0b3e35c857d081614f43e486e706a6072c0e7814d00da17ec16784228f9315f429e883b108238f472585fb1a0e053403681c88f331fec2208f6880ff0fcc2a280b500fe10da3cac3f308711db62be8346836318c43178bb4802306c40088c04815b036c09d401183620044056876d17ee1bdc601907f04ad1db687f8bf703b2358c5198c030a8e14e42bb898506fa204440991071cb208e41a9838b159902b600881b1015a43fc5fe876d0d9641fc6ce87270c1e2fdc0ec8d6317fe28cc7fa859b138d1db601984d3098a2fdc0ec89c70b362ffa33bc6f720d21c32307c589098a40bc367459b85e203b4812438b83aa07dc0f5838783063832112c04b19cd00466ba89cd108a19dc37f81b10b360ef483f8ccf0b12399435b86b50d660dcc01990111fba1184234856f1b360e2c1c38d731b0e08943e486490f2a1e643b680110c1e18a431c8d98a23f13142d94d7b89aa00ca422c67703620ef46ce86cb1e7e00cc4e68e6509a638746cc862f108927360d880ad17f921164e682f11af519de6ba86ff0362166c05688450d662ff483f8e650b12139401985432022101c5fd849d098a0f9c230814d0a7a18bc5ff856f0816074c20e8acd0fa6161433b511d88c2012c2b74fe3805a3f8a7eec3fb202121161d381b1015a3f7420b853d17fa1624317884506a60d7c1e28a330a963fd42d989c7093a13145ff840b01da1d2433d8f350a521b440e786e500da432c420484587861bb442285f9223a0db47fa85eb138d44766cb8f411b213f760d880ad1fba2ff288dc2f101da0f3c3de87c11cb2200c1b881f4a233112c888c2b50cbd)) (q (ReplayFast.packedGroup 6 0x42fa4a3c033099a135424e85870a86442c2c281d50a82061c63f8947129231f46048c810cd218bc21090530886102c7638fa3179e40ac5d5877b0fc2039c33d81f708be0e9c05e8fcb05d20abc3ce46ed8a861acc37182bb202205341f38e610dda1072539ce6114bf0e046794a5d8cc211ca50dc3ff00223132500c7850e1d27362638e2293130044523492f80222b82493ce851869248e40186e491373f24099489787fa11d23dcc6b91cb90b5e2be82d68eab13441f984748e4f021c099438990aa0e242d047158c5e3162383c5331edd197635c8d6c8c030d7455445fb8b023bc2282c62f14010f361e5882303d90bee0c38a528477045c0f641498292400a008c3c3002208ce38a872e829707840a5403981222c32008c03918f60bec6ba8039002208cc2a5823b079a0d9c1d481d907961ef43df8e5904720bcc0c181cb15da05340ba81eb0afe31ca1e6c039079a0d745d343cd84760bec01c83cd080b18c45d3423b846600e4008823b06a60d744a08943174e022c17889df17b6113c047823f02d601f4200c03120aa03d4099423b84660bec1d481d9002208ec1b38d8f0e4e36541e4846d0f82142c28b88030c0108ee01c82ed174d08ce17d83a900724424119823a8717101423a408b811605c40e343878d66189c37342fb85f600e40088341872e2f6a17dc03918810b3e269803284770ea47108a52844f076411d41658afa1ae41a341238b9e00c2060c0c113f900e601c8d7481830d7c3e68ade807705347c04039807200ec060854b02462b7c35c857d068e1974425885506a639643fd82f3070e17ea091c039007603042a58011024605942c485b3098a089c0ec83a915ce166c4ca41658072059400880c10072089c0ec83a915d2152c2c381751ebe0fbc30484030392071c0c190f8844f00ec01c8ade8247048c0b2c03315d1048e26a8ff502ca0bec2c08c60807300ec2c280c10a96004401c8e650b123fd42d9849d098a048c35c83410a661ae40ea8259029a274461b8c3b0c5e102c076911b059e0d4c0c181c71e7a3b1a091c54b0b1216cc2628ff503aa089c0ba84070d66048a113c9db187a089c63441238a9616242d984c5093a3fd4732858502460d061d483470cba212c42a83531cb21dcc1c5412393a230f461b8c3b1ebe14f4317840b01da0f9c0918d810a2e3b1a01cc58503aa0304008834109be14cc35c8259029a00e420087550aa241244e8850520662752200c44f080219a43dc870b173621441ae8631213d10062c284008073004406083410d72075426f8585093a00e43aa85510e0e132482447559872275c1d4834705e241a2383c6b90aa243cc4ea4039893a14cc35c81d504b205342c2844f09aa133401c840198722e841ae865c80731ae48798c371246249c01c8c5486830754060801106821064630855113b50d062c282fb006630f43dc8c6085f713542668165187a318462b90fb18d105962a5858702ea42941f7883d068101561d482f1079500ee06080550802152c1e1803b1cca16247fa85b30e5e127426286ff15ce2b8c4ca862f059e102c17880ed0a52428c3a4403b80aa1004060819b0d720dcc0088ccf062a2b943348db5069a0cec1a58d411b1635ac01d813f05f6383c0b2440180aa1ae429980c10022075412c814d0e0e1002398c22500611c1e2a585890b66131424e8ff51cca1ae41cb87070396071c0c1806d0a6626dc5e88bd51d7a3f82383c367068a419c82f44018022030402a81d5080112361f38e9488031ae42998259029a1c1c39884ed199e113c24681c701220214200839717a619a46c98da306ba0fa45cf448d889e1ae42be854b06a612340488cc3086e3eac3a9c3e70c4e3a52383c7070e630e5c4db855117a51c1e26a84cd072e2f445e9903717a9123631f83451b620e5c7c2405580aa2ba402a80c10a9600441e1848d1cca16247fa85b3093a131439786ff18ae276c63482f10a7a18bc20580ed0e921d541de867b17461ca41b385291e42073c0a6806d1cc6341c376ce4b0ee1015600880c10a961cc41e184e50066161c0ba86ed0e5e402c7af86ff07fa11842b7805503c2078c0ba83ef068a072c0c9904e80ab078c01981751ebe11ac2a5858707de133c26284d303e6161438383450396064c02a8111124a42d4497862f01da34ca383c1d3006605d47af846b099e1314269849d0b0e152c4c4886d06a601540c981ca891b1bb41e1872f03aa03042a5801118c219a42a889db091a16cc38385610966128c3a98c56891b03040088c6103aa15444ed86690b0a152c2ca849d09aa133462b8c690a7a18bc221840b21c220d4387867b077a155c79a86d120e21fac24646ed8182004420cc1750066161c2a58f5f07de18242018341868a071a0b4c1ed0e1602f473340c181820f0c39783411cca05a47da89fd08322ba435c8995030e0d7c0748ae28833061c73284d315d215f435c8ae306be18bc74a86ed108600fc0058419112d0d060b481d511360d041af87cd0e6e30f21a0c89b02d20d04527897f148a261e35c82f1075241a4742489b82d2004444d81d50e6e26061cb8bd6913705a473283411136293c4bf8a490d7212fc3178896913716147328fb5093a1314527897f1492293435c82f10c5e102c07681230e920ef436890e6868305a473284d30682293c5248a4d0d72) (ReplayFast.packedGroup 6 0x13544828b7d169a2e1c41a8b2c920b24142ba85790aee2c4a482cb5916c224142218b5a921f08e440985a687f3084c0488e770266243c1b2836907f23f2241ac6bb10690fe6048854d07f233dc0b9850121363f0a19bc1d50a7215e419b490f8122084c0998e77038e05cc7e4448d8a721232484c5391d61171610980910b8924163348f930b4d22c61078e48847b08f486d4491841206441dc81ff09221474458891312220f5c05948b18e56300c566849107ae14e42c282091e4205342d288699c6a398230fcd8f1ae20dd46c242378a7218bc2d082370dc91246602872b180612447338e5c892308240c883b903fe15b439485670aca003c0ca872b0b3a151c834852b0922187c05a85d10bc6243c458891112121b247d88539095a0f444348d6f1209094e39482df0d0a394a059c1cf0396016c02180b2824708a4091825289d713ac272817e9f5306441048fa8a0d3151c0b99076a0cf06447d850658bee122a82dc0d9027541360c8831303fa04e40ed86449adf16040628d6f1ef141261a790ae8a17142c28a8422a08b14fc28a819f833e108a27fc54709fd0dfe2a2837ea06f215c38650338b0a08e417b8e61128e0d1a818c76b10963f4e7308e85128f05344a344078a8e162c7e98406a05f38541248e849b7f02840644d499b7e372c1388dba864335241908dcca05700247a54d9b8322082472048478fce39646cd44c38986211a814c575096e169a811c5910aea3c8a76bc14302f1122624584890a263b5a7b4c0ff1ed2083c2b08565092a149c0fe50138322082c101500183b640523ffc2f10ffe3db21f6c18707d93f862bc85a49f9705347d5c1a11d893e8e77c8f9f8aaa3cca7c5c0e10bcd07e60ec83a903f1369e3f38e591b4d3dbe2bb85a69ed70f5c1b64f69841e40a27a8c5311f153d3e2a690449e7b12ac7a74f338a7a3cca795c53d1e553c4e2518f508c9312c478943018c920c0275ec5311d793b7e2a08ede9e4f14f47934ec98a623b2227dc4a309f53cc6225865e9e3f15dc84089849e1f07641858e590df240026d9c4bd1b652ede1de8f34909b21343df49b5936a01d45db4f0b87ca0f8423d4ecb8de21c3a159c6871d9502ee15980ba9e1301b409a4f07a1a6291a207c4cb081d38861b38e209e0b15dc3c14ef189ce3daa71fc35d1c7d3ba623d847708921372765c101098e125e22484969d2b061c0d34e7584921c3a2a9c3a90aa5399e83f8c730d7e3012731cd811889388e275803080d709740354e21812a390a3c7c06d039916662cc878e9c1f1f9c72c855d0ab23c2a2d4c3fd09f900ee29c862f0b5212ec40a803b1ce9369e0768da694bb0f9c52e4df98d6a1adc7454dab80ea1dfa6d3cf050a2a122a42dc0bd10b5368e35c86e48e031a1c22484c31e6113a62f2870109d136762218d9b81da3c2a32ac6bf104e1954373448d8af212342d14d998c5e408a045c3670115365635f8d6c8b7714840c985ba8303060470a41d183a207ea6c5c5a3046e4402375c51d1e1d0c9e37586e5064e07aa6c3c15909e935ce33d86130e5135ae05e89489acf006c01681789a6712cc42786810886102c3f58ef90aae1f6a673c3ef0a06151473e4cd58a8e3cbc27e83fd0061333e0368422999b41540994cc39f021f02655c35506be27ea2d4c4bb0b5132761af89fc981313f474b83ee978b102c6d988110fce3c225dac3a915bd052e0b5814a950b060c7744a7f855a0b8a53ac3551599286e2a6817306fd262635783ee929304cc09d80e7093a121a4a3c6b321b524be2c181ea881f103c81647cd95ba057458f40ad89a202b239bc35f0f9a30da0fbc011189e07dc39b8ff50e651cee1cb8bce891b204c11c876883ef004462387330e6e07dc35c848d1ada24ba246c6b90a96160426a80910cd21cec661907909191cee29986b90e75123666181c7086e0d4c246492f8022311239dc14d20121cea0fbc1f70022312a41ad10110761f8617b90628c0b102c24f841e8bf7392c68342bb8fae209a0fbc011188e00440fb8733106a00cc24e84d5099a18142fd8c450cd218bc15d81731bf224ba15dc54305763d0449745fb8066135424e81751ebe0f9c6228d810fc221442fd492f9b6242346d648358066127426a84cd0c0a16045338f0714d518162c085430d661aec15d901107ce20d40ba8c110c0a305241ac58114ce29ac302c6690a7a18bc22190e880c70ba403182608c071814301839a901305343b44737931207de0088c4f0022286c49781f703aa1cdc2778543189507de49781d50e6e00444048c4b002207dc376cbcf072e434a0fbca1b0066133426a849d125e15040c38011179e1bb40fb862f189219a4019849d0b0a110c20590e105920f9c80886b3124d07de3348033099a135424e858503aa165463e8c970dee110c8138d2710961de485d8f4503ea07dc33d8cd501ce0e9c16082e88ddb150464a8c7f193618bc20586ed1d0a21543b987d91cc206842114809925e286c0088809189624bc88581d51436061c00880330a86161c24e84d5099a2f3c1cb8c1318223054334862f20a6110c205877b106a3b1c0fb867b01ce0e9c71548098b0a07542a08187128e327464186690dee1c3c42588551cb21dcc01f81f51ef220240d449478a8200cc2a18587093a1354266894714e605341f786b31d0a21448298c950cd2))) (q (q (ReplayFast.packedGroup 6 0x3924562849d13223b94221868110c6213c43081171da9033655f8a231dc603343958b3e819b39940ea8ef31c6a1cac33a8beb0cd2271426a8d7b1b522fcc0ac8e390d72350422b80cd1b6938d67798e650e5619d471a8bea9de71cac5fa4ee39d822f6c4db8d7b17ae3b160ac86589d8339945ed8bd31d7719d471ac6691c6933ee2b28fb68c0b18140368cfa9d1b15fc29f8e8d09e53a760628d2a9d3312ac7794e718a7e396e03a8ef29c8318bc59b438182ae160c0f583811d29093e127902a9c6b044c7c54e3183aa0d8a717ce351f4116d62da82a881f71ab407d4df3870206926f2c0431dc517a670c83810bd137161098f1483330094017819920ad369e3348df284fb375c13e8dd09b3b151c2ce81911f5241a485b81029b3700ac01781e51de1340e0ea8d029b17160c3ce47b383aa061c3d94d878a8e0e6a6c2c9930d7626826b8c21503ed35ae3e08d2108e2142e28584ca90cb022c018477d82b2189227bc0bd1e11122681987be80e313dc432877d0be603b4340848880df01c403747f38fe63d426a8c0531fcd33ee20584431ad638ba635c08f02652e1e20584ab091513ce0ac84f296fb083432f47f38fe61f9c22a4b4d81fa03dc7e6883d02651c4e2e083bf0dfe14a43898200965f396c3874b298b0a055c83e4b1181ce08023e5c57f1b0d069e1af8371034d1d46161855d1d310b5606282d50ea23d5a1bfc17706fd088e05f82230f960fc24f7c14d03cd1e16762814d0346069437190448b4b1e143b345098ed608e418588130e3214242d246458ee607b219fc2170a960d940ba8261038d0c4e0c8820706260cfc322478f879e04941a9878e813b039c08b809d0409201637b84df0d72201442a876c936b1a1c24b479d83aa03142528f428eab1acc385465f81fa41020a1c6610cbd01fe235856b0aca1344006875504a2050c76b80d300fe1e72235c56b0aca13441fb80d908e902ae23580aa8c77064431d460b8c1641224a4c3c1021e1ca42b4856d0936149c1024911845e08b41c8445b88b61a2c20e490f8d1a1c2a243c7d10fa61f9c17b84870a9e1e0a482c011135120de0c988368b77063c2dd47d78d723a143eb87c891b315fc67d48cb8962369a0e2c2071cbd06d60e281b50a5523261088fbe8dc314f42558d2108e2341c37084ca918b1a048328ee4909f1a0425886f11d3a20ac40dc7e7061639c428987168fd3162488f424984923fb23dbc1571ee5125e26284968e2702dc394467386920b3231dc20b0a96404c05981fe8c6f1bdc3db43118a720c4480145ed8326020c72045d99ec61ca22dac7430f2d128641e8c0884c3161c41e90a480f312847f69023102101de0ff85b5040901ce1ee8f5c80cf019c4da807900e627ba033c07714ed001e003826100ce14aa2bac13f02cd15c635382fe899714fc2f6446f8a9a02d40188083086d10b61da8f9c87f306440e79015067f04b40ed81fc867b19a42c286f1109e11bc3f442d58fce39640ea8d9c852313347b44251812215342c583f3001a134450d843702da02d40698ec083d3071c201803281f70cfc19e40ad87ae0b440f480fb042602440568e41038e1bac0c78193029a09448039055026604ec26a8fc9009e01447e183f905aa0a4416643f985221cb416682d90e521bbc63b8c631c623792128c213012202b407d8e410326063c37582d103d20fe4099813b01ea13542168fc30c6e0944120893d00610fe610980911c82064c0c782d103d2415416dcdf712790b4607d821301220f5c72081c7031e0b4406b839902fd0b461fc8213012202b407d83d7038e39040c786eb0b3e04cc09d842d1f8618dc265825185320b6c16882510599132e11f824102fd0fe61098091015a03ec0f4900707f2064c0c790550aea04ec2658191030615c22bac5730aea15e458845718a7204ec24e85a30c762d8409d849d0a72168c40a880310221f9c2b8863116b62d742ec8b588ae314e42d1881305ee2cac2b886b90e2518ee29c813301ce242440a880315da20443f38aa915ce2b9457486310bb3110c35c8ebb129110ee00382610c3a10ea2b8cb2f0cd22ca21fcc21307ae19ca19bc6c11b890946329872c83d303ec1098091015a15342e885d9003600b41fc825103d20d9419b817f03910cde048863b1f8507a6048863b200903ee04880fb07f2084c6bd81e9066d0fe6114822b06d20a6219bc229045617642e888df0c7609a20f4d06701f608a411585d90ba2084c04881e906d218ec13488d883d308a411585d90ba2153472081c70532149c0a6863b087a09a424e88c5091a22b207dc2131af6024407d8fff200e0da47208d9b0306402c2b8893d042612740f480bd0266039c4648337116d07a61098395038e053424e88b7121e1da40f781d7119503ee04882131cee0fe482a81930ce60da47a78175029a02f46bd80ad120a244440d8aeb0426024405683f9017a39dc82a8f4f029a05d40c98673120a0da4488881b042635ec04880ad18c60754048821301f63d3c0a680bd1af6160c0f487710fc631ac2218e3108bd206e29c8b4d03aa206a5a6c53915ca15d45768aa9159a1aec6c54b2d8a723542488c091042639dc1fc80d7093a3f2409c49058122084c73b83f920aa3d3c0ba80d7032602f4056890481f7132c07d4905842619cc1b480911f6242b47e48139093a) (ReplayFast.packedGroup 6 0x13ec37b86b9033a21f4742884b06163b6c39588a8833b13b42f085cf09f61b1c35c86f70a66037c49885dd0bae1c445fa872b0d12230c3408623033a39ec6db821111552fd632c872b118513ee00e84ed005e2fbc0bd80df12622304452815917ea37dc85989610c5e12a427d8d5d09a625925fac93110f612c43958977926217742eb868912ee1a046a185b11abd2fbe5f7857f0afa23025f7c94309da17842e780df0d8e24c45f7872b0d72085c49885dd0bae1a2446186811b6d2fbe35c86f70bc2152c26f859706e617740eb8e85109e212c1858edb0e561c144b390b70b1206446cd490781b619c2232c58507c20f9411c82f703da119438748ef829a0564006896e88b315e440982390f22241c1cc88ee80f30bdc11c857903ae1bdc7bc80790e1e11641ec8cd0978b15e429c85a310260bdc11c83e107ca1bdc6b78f79113e1c3c05e858b1e2d24564a18bef0f7224e246bcbdb0f7223c2458c3b91bdd0b5645f89db12ba01d416a47df82b234f23c5c6b912c11db649885dd0bae36346a2872b0d1236dc1eb8d9706321a0448a46e187c214043598e5d12850b6e37b82838d720c8206fc28312420074017802b004a037c16d904f0a720074017802b004a075c2e185791022204c72c823903d60534370878b1c32223447d90071a2a3884825818305e51b862bc81d70b86204c11c81eb029a0bdc49c800d125a409c4a142db85060b6c06f445b840e064422d40df850624c43708871127a297c00e85dd0056173c06e892d01be250a06ec3e1003a0f940158589099e11d423982cb01b9037e2c281d708a60314334884f01be19bc66546e185061b8452f85790b86204c11c8385029a0bdc49c81d707c2151400685010d663a1443d8fa112c91b863dc89428ae71614730852f8eea215c1a3445b87823eba1f8c2071f5d0c0e256852f102a348440987df0ae614dc205844307d2116c5e242838e6642cc490893107c200740178bf505063d7c808834d02f10a0e859801d0bc200bc2e7817b0d8e1db4181889d0506228445284a90d723312181c3030c5e2584431895c86070d7c181896f1c3234443b743039ac60d7c2f085cf0d8e0f84431895d11ae12a466286b70d6a1aec80b8303041e276c45880750bd6145c37087c0860716140eb8d911a7e3684669832f02aa053c4278d8906060fc2662ce070b6236c23b6cb9110fa230445f835f0d721e1c3b64bf58bc2173c3a286c717e9213e37b85910886213a5fac929095214f431789431272152c2cb801d005e00ac01286f70d7215f470383210b621b4400890570322412a5f2c59717c92fbe2c5900a97cb064459ec54b216d2c4605e8f788ba7083c16742559ebe095480843218e1a0bdc712431f896214f4317840b0ba50c5e452807512c107c618b81f106360c7c1904ac9876a37ba327c6f70b0a3de4730870f006a028c064874b0c9d1c6600e802f0056009482546d98df21a0438d42ab90220c2c3d881d707560ddc1bc871b0e32028c32686d9055520861ad882094bf0074017802b004a413a4e1c6b3034d26f60ea838319e50b5e29a82d6843b087400847b38b3a077c77847458b0e402a18bc1f1062e0c6418e8dcc894f14dc25340d981b2022409d473f9f9a3cda32dc54106b21eca324ca5f03cd18860c38e708c2b0e5433a4447809e0d24126440d8816103422346058a6218bc6d145d38c92341a2bdc1750e7d14662c8849f0816137c2bd83e90e8a185428c87df0fa217cc302456782ae34ea15bc20d0b3a03f432f8fb71f62196c2b381dd0a3e14a400385d30c420adc174465b841a03f432f8fb705c60bac0ee865a935f08b411580fd076a0b8a476c20f0cbd22c61af85aa908716ac05b4841881612a43408fdf1da116ae03a862f097e16fc42088431c9600fc285426784ce378a113c6f9044d11963308eea88af38bc81440b7816e2f447328465100219d44588ac31592264433484b91b521cac2d58457159522c6732880101c219d476089bd21be337469142d5894a0b52232c23317a202dc4008bd1016e23b423289a5135e2712232ce6511da2f4c07088b1167e11941d048b19cca19d44e188b10741270e0628d230cd22cf44d7ce5f074123b60088bce9163119454945618de21b5425184431dca1a042b08ef883f703b41d681d900e2231428a81fa909f3e5c81348019cca135466245e7a07e1586864885c82930eac0a440b797a2288c73280b70ac239240708bd3157e26dc5e780c505e234722b0c0b717b620045e78e650cea161c2b080e117a619a42f3886313b515867328bd30b56399433a85610cd236a4251884e90c70d7c3be484f91da2f52400ce650cea15845648ac30cd216ac84589911b52128c4768ac4816f02dc5e840cd88861b5437885931da63be442e88610a1a200205bcabf019a213c43188b10e562fd42c18e650b2e03844e180c5097226bc6648cc7099216ac5f786811a4a0ed458886ef0df22f940ef80b711912c4634084430b263b4442e8861100320042f981d316223ee2431cabf109e160c7328675019a1cac3348cfb14621bc436a8d4101c225ec06284b910c634bc2648a2a9a8319a426a82911456128c6d44cfb9cca19d439588b10cd2399407085e7138a3b144ed85871fae40e44df48b199f622c2427ce6517a5115e36a86690de216042a490390b66)) (q (ReplayFast.packedGroup 6 0x17e440a8d210b3e11fc178878f0a5a153462b84dd0c5e36642058e6b083905ee34381910782043c4a482050a4a3a82098c6f90555033624e85790b4e204c11c8ffd03ae07b424e85a710260bdc0668c6101bb409c63940cd893a169c4088e59013e2d7407e8c01017a03340998207149e2ba41078c71093a382c40982390af20e140a78315102a348417b88110f6214ec63986f70e1e3a142f786f703ae12740898933126e409c3318c610c9e1344263837b18ae31a4353857108161e9c3d482470e8e17d4314841c819b2ba4098865f187a24d449c8313149e01b42638c6909a2315c20584d318e214dc24e8e0b102220541858d21084618cc5d1808701ee0e9c1e086d918e901e649a8939026e04d41068fc7189620845d14069841e134c81a402f814203c439e402b82fe00c40c98824803b00ac00e83fe8057250c00e892114be00bc01585f3111a1df449c402b8056297c2c2801d005e01a40ea83e11ebe40440a686b303d61dbc4018471034e2232034c1f3043a2552017c93d126200ac52f801d1ae221c44a185850f3a24b44a18d710bc2173c3a286c709620374859893912521ae416a401d88ca0e4c00e8a5f005e00ac4988d6107c223ec0c084ad127212342a38832805f01a449e401d80d2297c00e88810c36223449c887912790076232839308ca01e41d9806907c2007401785cf1ac205e428085030a3a15142c586532166135c4ad839511ee36a47048e0507b61b8c34c40798e5a01a623285e10b9e0b44034407181da231403885151ea901a64a1872b126200ac03480790d7207cc2a485970bba17842eb85cf0dbe1a240cc82171cca36dc0ce866f0cd236d203cc3e1202224e2034c3e1202224e44a1802b14be24c403483e12022085c00e85e1005e1ae403c817f061e1db203cc39308c901a61f09011003a00bc0bd8069113a1e2c4ae8159051a351410c887680d30f84808806900f23ed400e802f02f642cc31784a9019a258c4508187062e396c4ed43178bba173c22c40cd8d7222940ac80cd1a7e086443d42d58c5e331203cd0b30c5e01e2034c3e120223ed40348939093e00741f09011005e05ec1f48ea91b4a356c062821902b2219a034c453003a00bc0bd83e105aa1ae41f48069114a08643ef42d588a617742e7896f11420b5410c866f21661ac2168c3930d9106763408966819b12ac544407989523312015c079123a00ac0ce4069914a21ec460896f12ca258418b84a508160fa4746402b92621c6403484670b3a147c0ef858d05a21cac1d888c901ce2184066802b1cca227c43e88a90916227244fc8c31172122e340848a90fb2514340848b1d8a2572066c01d005e05ec49888a510f623044b784b102b225da015c02b1152219c43e889f0d0212c42c280cc80570074017802b004a25148278ec5127121861c9850085a30b44490458d8e3201a42ce865e85a30b44034858c85a30b4438c459d8b3a163437f88608b1b22344a1894506be15041f0801d005e00ac012904f10c61634861893888cf1c6423386ff0b8221862d687b28be70d7c446459d84222482233c7190b3a42dc2d784668917102c76988610be612a4245446788ce1c62034c7190b3a06440348b3d033b067449e40698e3222ec0ce83bf00d224f245dc719032206742ce80790bba173c4a5854b20ae25a45f248ab8fd6217c420419d833a1c6227ec3531c19067623281df0b3e0674473434f87360d3c27e419d833a1cb2440c9390d72250a280c3e1003a00bc0bc8d610a0121e60ac8eac87e306441f8478b8f162572168c2d111cd1fb635c870a8dc30da46e2458d8daa1fb43b34459a01a241c22c44e7872a2f6a253c6b3029a3a7a232c0791239067615683bd0dfe17840178397033911661f083e509a6162423a425b84b6204a18fc1df11910b4637f83bf03be17840178397055a0676187839080f301e452f40df8af21fda03cc079033a15e449880df0a7212b42d1881305ee08e4168831f1e0a3a1435c88f10732243218fc57903ae22943fb896e85a324c40ce80df00f215e429c84ad0b46204c17b82d1063e409c22c889e863f15e429c84ad0b46204c11c88a50f22244c181c39917b50b462bc8539095a168c409823903ae0b4445281eb0b1615e429c84ad0b46205469088ef12c218bc25381a100750b462c585790a72168c40982f703ae1bdc18f8bc50e1e2204433866101b63c2a03cc19d122a24c406f819d05a201e40ce8579126214e425685a310260bdc11c84e685a306742bc89310a7212b42d188130472119203cc5790a7212b42d1881307c20b4403c86e085a325944b7830312c20b4446b44e783ae139c805858d1f422594370c7b912c5163643d902710f1139e2cf858d08cb151c2bc81d703d6053437044358a9a0f841f18435086e025480c43318df23b6a18fc2fd08ca204a0cec93d01be0dcc498801d005e00ac012819d063e0cc42a088ab117a1cac46083e120221acc2c385430b2e139c017802b11863bec36a8ee503ca217c10888030b663f5c37288bb099e2e42455c943033a0f8449c8f5f2022188e0a686b30ae513ee3b98e60863f164410b8745117e25bc0eb85850e5625d43408ee50ac2217c43089631a4217cc40f8ff51cca276c18f895c86630f84450887d1ebe40440eb814d0d66229474285850661067606f893117de) (ReplayFast.packedGroup 6 0x75c2c2856d0ad21bbc2b185a10c5e12ec4088813102a08e417b8d21068e1c3c35b86b50cc2198c588847b07ce107428a850d08161f3c51e840d01d602a44848a0c86eb119c1f4803f0b0a0bf440982f703ae08e4730814d068e20542388d21096e15142b1853717f508be47c825711120fa401f831304ae359c23383b7045a174411786fb02ae1b2435d83748a9b29043888c2e8a6f12ec7d5803a8a5f12ec7e5803a8a3b0f646c7450f83ae161485e8e848a1318c422c45038a863f42279c22b045a0b92263c79b14a10dd66ac8d4d06ea354a22cc7871d09095e1f48467007e0c4c12b84590ac61cac37d84f3098e0e3a279cc7102c61f5a22cc3e908b2095a1bbc4c106ed095e1f48467007e13740eb85850df61bbc2b18257108a204c11c81eb029a0e3c7334249896a092481344dd89ba0c4a263c585029a131c73043778b0a169c1bb881289bb1cac60144b786ee3eea257c0171d9912b683d90a88627119c1f4803f062612b45fc85850df6158c3c18e6910aa1dcc730814d071e312a256c46707d200fc0eb858506261bbc25784b7095a07ac263c77510ae1e0a25bc4af08ce0fa401f83130df6158c2c287831cd221543b987911cc229b40a683aa895f0c4c5fc44ad82ae1e6c53744a58a5e07aa01fc313007e1bfc61a403f807e1bfc5fb403f87d2119c2c286fb0dfe15b4377856308b200fc458872b16da1aec0ea870d10aa1dcc3fd8827191e1abc1c7403f88b2161437f86ef0d761c3442a8851007e200c25281571dbd12963958a60893f39d42d1447f9f322baa233c46708fe2baa245c67b207511fe395831315c1119e56683e908b31aec54044518ada158c0ff81950a3e3f421fbc35902ba1afc6ab43e995da15b41fb845111620fa2228c45108b22d82232c5ff0bfa0e6a22cc3f7180a3cec37d856303aa1da446c814d071e31ca228c3e90e5631da1fbc313189e294c3958c0518ee1bfc2bc8fbb04721e4462043e98626313a192c57906490f7626089de87b71c0461543b38d722b621d8c6bb0f022154428803f10063b7a1d5c54306690e3e2a38334871b064410581fe86fb21342f543778b0a1bbc2b1823905ee07ac32b870c86b71efc1e543138dfe367a188c66916710c3e047829e85bb19a4700902685ab085478c42d197da1a045f942ab86be288a154c29b03322e2a146ce7d0c160e6a145c35d16450a261c7838c850f1ae487a4281841a3faa13ec4b71add036626880d884ef084c63542618a6a13ca094c54304c102ae09480aa84eb14d43e54273a01e007205cc0b908a109be29e90cc84db127c781426b8b163352133c53d1b5509962c98d3280270f74009424b8b2242ea123c4a3194508ee2a08efc843f1c5c2fb8b86843b160c10e855b0ab228047d0421d8b06031422f85c70fc61574429870e840f053411e4205832233dc07b41a78b1616a20cec19d034e0a2c143828519f9069e0ce8cf91ba20a246eb419d833a069c13782711a15069e0ce8d0104ee378a0cec26d04ea09cc6824199833a06646a4826d04ea370a0cec19d04fa09e41408dd2833b36ec6dc82871b790666132826b04cd059e67780a181421a343488dac814335fc3458d7c813f11e426e83f708f502762e08529084d01e62bc81d700f202844ed809d16ba0ea41be85c3079620444098e59047208ec0fc409d80f202844ed81d70af2027463a86f90756142404f8c69095e169c408881d0f620c2c2fc8379033a193438d409f8af2027463a86f90756142408783ab0df201e405089db03ae15e42c78fa118c238b462b8537097a36cc16e8811103a143c3d8830b0bf21f3c0ce864b0e35027603c80a113b6293c04e817b18d101e617e88111cb2027c5ae816700f231ca0b3c2fd103a17e41af85ea819b1a1c4a440a1949e075c2bc8933126e03345ae83a906fa0f242e188111026396411c82f303f20e140f6818b031a028401a87410ebe0d540b340cd819a116c63a40cd8af20c4203ccbd70aee276c07e8935127201e462583b5041a419c7d88ae91c3e293c0cb9055026e12747fe8399180101e64ed857700f20c4463a407997ae2ba41e083f1149e0bf440982f70332312c2bc823903ae07b405e881d0bf203f470f80fd204e03346308079089a0abc71d419995d20f0463981a713b60fc40cc41a795d231cc2608f6f10262f5c17b8e850732399a0ccca4f0f6e3004098c39917ad03ae1e08687021e252438f85d8813b12bc2cf8113078624d44998937127215e40eb85a717ae204c40e82390bf20e140f68035017e04c407380ed01d6045c5ae83cf07820274527821f1ffa053c1ad843f18021d0c12587891fee359204ec4af0af2169c40e85f903ae204c11c81ed0262045c1e7835301da2d741e080bd1f4231841c2814d102e207c5eb847f0b3e044c49a8939032202742b2856b0ada0664330866d0cd635cc34f419988f611e426e842f1c8504c62bc81d7095e169c409823903da02f47d08c61070a05344088e59022607e45ae8131149e06440cc419d83ae1be41d5838503da0ddc1bc83c9006a04fc05f831905521d740b3413185fa15e440982390f220e140a7813118ea20743ac80bd095a06743ff82f10f1906761e089db01fa387c63989db01fa033417e881d0bf2204c17b823906e60f0c81383a10c9e34d41578078833312bc2d3881d0eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x24068819f00661334395834d000f161c2c6863f0a8613942cb8f3f1ed6429c123800704d22e5c13d8b9280a3436c0d8816f0a8605e410c8033099a1cac2c3841f1af60b842e485cb0d1217442e6839b00a2002413984e50b2e1b7c0038fc905ce04cc17580b9051206fa13dcfd7174106c62a18587083e08646bd82e10b9a172c1cd90db00a203440cf8033099a127439584e50b2e12bc3828395036105e610c8033099a1cac2c3841f1af60b842e485430b9a0e6c86d80091ee2407436f8e468013161c10c872b04e600cc266841f0a8635ec272859707ae262c0bc820504f609fc86d82e102de173423285371f8e0a6c0048ef503ba3eda13fc2050d8a100c84b427b82f23d7c1a69010840b39f41a741b1978e2f2c5ed8571179105e610c8d7b083e150c2c383d70b3a169c85280d10e5600cc26684e50b2e06c414d8205001205040bc4009849e002436f42058a86161c2d390a509ca165c2e685db05c23ce425741b1843200cc6bd841f0a86161c1eb859d0b4e429406884cd09ca165c73e82050959034620f82191af60cfc06882190a8600cc2c3872b1af6107c19f859d0b1a067c266828d03620d4c0dd827b1866309c33485a884f716742c3858d180a150c2c3828d0066127413d8fd71dca306c829885e84f72e4c611866904f506c610c8d7b083e1cac2c38033099a067c19f858d0b3a150c14682470b26127413f8c250362306c61186d50de222ac340840b1f4515562aa8ef884ff08646bd841f0e56161c01984cd033e0cfc2c6859d0a860a341238bff0a863f5c7898c1e848f30b47d38c33184e30845cc86690a7a37f46e7827904fe1f52068c2191af6107c2c3859d07aa09cc2a186e106d2023c0c7830f0b4e226c1238e7d01a209522d3cfe51ded067e2e3819f0b4e1aec10c8033099a127420f8d7b0bae18bc62a8fd718a5175e36a86f108761a0462f85810e12214440186e50a7a31522e3c5a70daa067c35d82191af6107c01984cd0cd2314c62f853d0c5e248c45545a9975209ee3188ded1a3609ec6e745a7833e1cac20f85a70cd2319a2d3c2191af6107c2c383150b3a163439590eb18b916762c385431e82119417045718d021bc42c086690886206c3ee884b0fe10fe61d686d8840b40442ed86ab095d067e10c8d7b0a86161c20f872b00661274266820509ce067a146cfe5051a422467342478dc20da4275818f005705cc01542058b0e08643958033099a127420f85431af60dcc102859d0ae1081620f858704320dcc01984cd0e5635ec2b882191c92150c20f872b00661274266819f03ae169c10c8e490a8600cc3958273083e1274266819f062a0f5463d862f0a7a18f42d482051506091c54343d58ba242e41704205840a0f541fc45a996fe091c5c0459d83ae16742d3ccb5195232bc2d1c5930df2160c2d0c3310886179a2cec15706b2075c829876f0b3a24bc65c459d915631b20cfcc931912323464586d50a7a18bc4558f13081609946909053033e298a2c6c543211a180c170457196422c3457d8b13048e2c622b4d05310a2418a0e4c54b041606440e445638b1216622acc199033a011484e40418272010409b41bb8a8e06ec25045539ff60b8a275c21306d23c620dec59120a100b600d802d02fd06be0de84eb035d111e081843e856f0adc07e8726849b09342238084804f043c00e4017802e009a2a6c35902ae1504324454580ba391a29bc3d7053d145615782cc895f12bc76b8f9a89bb1a1436e8bb689b705d40e344c783ae18da042c213010a071a142c4c704fe0a146e144c79bc609ec6e544b58aee409c25a8f2489272aa45d28b9b0926211472e87b910262e8c11c8e61108a20542388d210d6614e41248ba107a2162c5cf84ff0a5e2862249c4c709262e92263cb8d174e2e6c5548b230b0a1e0c425830b1d862ea439585531739124e5c68ba70a721aec78f8b9a83a3124c24a867b01ce074438e44b7a04e414c42844a58cd21604751422f897219a4117446786d2351c0e3445d8dea191c3874451829a0b9221dcee111c21a7220fc219059d0a8e2c282a287d31bfc1c84377818a1dcc3f2845d1f410dd62c284b9018a19a41178fa0862715e468b8e14861b1b442898e9a85cb161479642e1a02238dc86d42c58a7e34842388eed083d095e0768b6e8483162c739422f8ab61574597845e83e3075c2a841978d8a0fba029c4cd1d6d00fe2b686ef07d2119c1ba8377007e03ac3cd809f0dde0fa412b837506ee131a01fc37706ea095c01f846707d21bbc02984c70f6e027e32d8b5e80cf18bc22c405380a61bec7ea837506260edc12b86fd0dfe0c3403383d908a1019e00c8f6b03e2181c163867080a71c842b683131f6e00741bb8375045e0edc12b803f08ce0fa437d86ff0ad21bbc2b184b703fe0654100851f032e040c26e83d7094a41ec15c82c500a609046a8804505ca027c21d84db13d629e400082e100cd129618684a500321b2c0f844a58ada07fc0ca85630949137637f83a2896f0f6418944a58a3e075c2c283351fa2053435984a486ef1cac189437584ae28cc1f48467007e0c4c12b837506ee0564600437786ee1cac7b9854c86ef1f5c51f437589ba095c23383e9007e075c1ba8539049228ec25b8a3907a21514836837709a225f225bc25707d200fc2338539049228ec44288830b1e) (q (ReplayFast.packedGroup 6 0x24d480a42a9878e1ef43e0830b1006400c2df8cb285373fd4630821505da2cac46e88db08b60a4407e904d177a2ee424e821e851b00141328b5d04f3023c10a854b032203f40e48f0d03fa04cc1b381db009109960ea8d7113b60bc461e83a90292166c81283cb18ea31a407387bf0d0e08e424b826484d307541d483cc84cb3e84630424d83ae41ca10fc6f90b26168209fc20f0b82147c27740098012293a093c5eb10460dd2004c00918e501be2a484cf024d0026098835f000a09fc09f89db01ba17ac3df823906ea002403785850e5e0efc37f835f0bd61f04238880303be1efc11c87bd0fce03ac63484b1043e1b4428b8513061a109c00581150cf607b42ad8484843f0d7c2a086e91302399a037c13f13b630f449b893300dd04fe09f872e83bb0ef42668687205a149479a413f827e23b45ae865b1302300209fcc3d1ac62d741078291078203f46348069040640d41008c610a5213542b687290916315a098c0051895049e21e84390a4a0fd41b78bb681e312fc4558d21002d002663089db000a086c46988d51cca2dec25f800881bb07cc10d8010818f11ac02540178a8201d43c9400595d204c41eb813f01ba03c40ee8c71000a087c639400598e6031c09383950cea049c6308669027e03bc7c380051d1218fc1268ded1bfa373c13c8ba2800b049c6308669027e03bc139854b011e0b54370898b002e00140c78193006209dc09d804f02021274187862717e60b4421d421f824e31844ed80c7072a3aea0eec393018d03c610b8c7081bb1cac638408582e20212063cc3d024e318406e89db027e031c078812718c204fc639829b021e3ea20cfc39d03dd03c625c80c503ae06442c180f10e563304334839d03de05341eb8ff281e3075c22b84b9018a075c1048583197e32f44b5896d116219a481381db03ba0e7442981ef103e05342339021177503760639067027d031e61e8b5d018e049c6308ec310ba0bdc06e40c798e6067c10f80c70e563242063c0c7024e31840f889da818f04fc10b812701de085c6308669018e13340808eb5026e023c395863f196619e44f840c7818e3182077c0ad1001031e81388550fca212c3f386690b061cac5c2897112e632ec6598443109e128c22a8ebf08be0fac27084e30cfa19fc07780f1018e3a2a0cfcc73024e318461e84b518e104fe574812704ca04fc134819f04220e544ed8c610cea03841698bda84cb09a45be813f949e31cc09f89db024e0874630413f833e09a409f8219072a02da09fc19f0e560864134812718c204fc1328c69099a31842598c730cd218546d4426584ca0cf45c142658a7e061c36a8264827f33045c28393027d09a60cf826918e6049c63082e7051a0a4461e812718c20a6e0eb85930b061584634426984d2293a146c9db03e230f2134c269051a30f2134c2e7033d087e0ea81d716d5067e0cf821e843b19a425c821c843f31cc61e8c71024e318430d824883a3076437c83ad03a1049e10f827f04d2399409385890e562d742db831f0a3e039c27785b313b613146398c751f0e1bc462b82c518d1087e13f82691cca1624395829b1fea152c4ed85b3098a0cc458e8b1f16162c5c15486f10daa03b410f433193b631d463981d500e231a214dc29b15d10aa633d86810c1e2c5a14dc12707260d3a13dc5850d760c82134cae904fe09a41088b5d042e0d3a134c393024d04fe1cd8a8c80e312c40384127987a0a6c13f8589024e3fd42a5821713b60f5c2d983d304d2399424e84c5027e0aa41cc821704f60f1463985850f06212c185833118d10f1636a801d0a9630744858c290c5e18ec3408f3d169509ee6598cc1186242c429e862f0b0a3a1442a88510ee61f64401827a824f2ba413f829b07b239940938a2d14ee0e647da862f078a28fa093c3d707b22f5c1cc8019024e30021e2ca8d0daa09a454585851efa0c821cdc65b18610d3e6398a4f0cb63002034c0fd00d10c9e1da9012827f152c05b8bf305a22fb431786d50b26102c09f42e78e5631d2162c681043d0aa658f8b0b162e164c36a862f1156102c7cf903e85371cac13fc27f18e10a363d18b5c851315dc37b849e84ff01e457440d38af23db203cc0d300f204c6069813104fd0a16330867284ff170c733881305ee3a14639427b83ae0e14193814d0a26333c0e342698df21bdc66042238eb615d203cc0791895034e1118c3c801f064400788648177034c22681e301ea02ea123c355079d088e0cf83fe840b126c00e41bf8b3e1cb20d8c0d31061067e1ca8bd682f308fc736412786b2159a037c35f0bd61f0423888030f7e0bdc11c85850dee0df435a83851ef21c3c0aa814f017e198c09386b720ba145c36b806f0015049e31586291d1601bc0c4800a801317ac3e187570f8211c417880750012132c0d18127058a18b40c2818902aa088a09fcfa3115503462ab855481373f644554051827e0f12004c0751ad60f3a003c2191af6150c2c3841f0012001c102828c800f08646bd85870012107c2a1809b107a3f3409980070b0e0f5c02883990b1a43f2028c63f17163e141428d051a1609e467a40078b0e150c04d883d043201446bd80090c7e03440cf8033099a107c1eb82a90e560e64003409b843235ec20f90a500a20024068872b02f23dc404d80611c8e0d348534179843235ec20f90a500a2) (ReplayFast.packedGroup 6 0x22e029835f0116049c12685eb0f82200c23884c70c5e319462d800d07a205344e14127811600dc620408b86be014c1788037024e0f3c3df903318720d7c02982f1079e1f04263862f0f7e40cc045803717ee032461b40538496014c107897e80a7092c52983c30436092c0a18585050a075c37b9031141e292c1c6848f00a62932142c0371489092e0a18285041e277c01b8143050a083c1af858513a2075c37b903120661efc1e789d7204e2144263862f0d361a444ea824b0f8e2762142c03705420f0c10d835f006e161414282a303ae1bdc6b1903120661efc1e78b59204e2144263862f0d361a445ab824b081e2d6a151c5850a820d7c2c3854316a607540c3846d0546246461c83a7029a19a486d81970d661b0c7de86d11f2a0a6c2d883450d250a1604582851ac62d02142c08b17ed050e142820f12fe0a1410789df006e0a141078143019227541af862f098e1dbc1558459128e3982155c20f13a10a161428a53006e0a866208d6316c10a161e1821b006e150c2c28d9f070229140eb86f7206240cc72c87b10f7e20ec3e9882d141e0acc1d4848f03f229341e483790902120c15582a101b60a141ce8a48850b18bc79582850d390e061e1821b01920e0439b8b5687030d7c2c284530c5e131c3bd876f07020acc5a981d51d6607ac0f6891b122e30ec0aa814f005d131e4018f81128e1b9a1c0c8510ede3f4a103c207070901fe0ea807e806f00dc83742b58b56316a01bc3c3006e044c15a4037878600dc39742559d06095201bc3c3006e0ad610d825d098d050e4bf89c70116277a01bc20f006e0e041a0849b077a1bfc0ee80b90ad6074c00e85850b0e150c1af85410996061c151814d21b6065c35986c3079a137437f836f0802179436882b502863ef2265c20f03c1129e2c385430952414a1c0c31703c20d041c0849b872e288a1c0c58503aa0c141af8541030e0a8c0a690db0d661b0c1e682c789ba1bfc1b784010bca1b4488c86611f7907861cb8b32806f129c0ea803703c231945298381180907861e1836d221a07540f08a33149601fc0a681dd21b6293484682c683c3075432d818717fa0a8c0a690db03ba42341638bfe8177012c053407f8d760d542c281eb05ca1dd43df883b10ae1a5a01bc4a70b0e150c7f18501078600dc5298c0502ae132c03f80bb09362e9c0f08fc680ff134c74a87610ec6396411c8eb301ce33840f340378a86161c7f185010dfe06c41e1910d06da05142708a4d093600dc03f84a9149113860ea85870786196c0c38bff05460534006803709522fea253c20f094e2d82265c35f0c62330c41044a7841e2d040458a0e872300341e8823905ee129a045c35f0d76022c0ab855d05ca0a8c41d83708173161c27285970ade02e41dd8390898f118c0ef858709ca165c37f80eb093615bc05c82d107770ce419d90da860b1b147ee425d8776077c2c386ff0f6624441dd846303be161c2a184e50b2e1bfc24d856f090a11347528f1d02de0c12127c3bd09ba13940b681b7035a394c12e824f207a0ac2256c45b0e5d127e0ef8712860b0c14747449b828a029a245c0fd07362d32163c66909463ca2064c00d069a0f42053c3bd014e0fa201bc3bd06e6134c22983a5055a036c1f48ddd1a5615ac40380a308f21e5c163874f1b9200dc064446588ca18e2242c177034d0c26356830906690dde06284b90b0617ac3df87c504720ddc77781e686b70ea4819835a8827158c209804a8363134c2c384e50892158c7e081e10362225c025446b8b0a08e417b89ef04790e3672c838d0a220bca233c3a90441117e07e83c1040215945a644558b0a131a218c4310096158a21dc2152181109e359883e85530aa40184063855a018a20fc173034d0ac6025803105620fa2200c29b176d0fd625f85bc848b08e417b82451f410fc62c283c718cd0fae2c283c7184d0f361cb88e4878f03141178550878b15940e989888763125400e439d801a188c1e8439b845608b4171437587ce0dd20fec191042a152c0fe802d1c2d09e600e8fc883fb152c0c8827901fa0dac80081fc871b16447914375888211ca1b1c19300f6073a1a7c4c50d9d09d62bf8274867b12fc2588a491eee293213ac3630ea209d2198c22b04520a6218fcf8909e901de0ef83bb00ed05c6105854b07820e342b285b3093a404c073817b003a0b9c31d817106a607241e7806d21961f0a187c66d1ff10bae1058e5e80c7018c84142e7878203340ca801d088d03361e080cd021e14a410142d587820baa168c3bf03be0e42154c021031e3d2a14dc687003a0dba146c9ad2036269a13fd047135109960178e0e82d7124c5df4149991a32243f98c8a821703fc4e6405388821a1c0294105820a042c018408b8b0a055c1d8407d847e0d9c10a82d5011e01f4045816b0801049631882dc8013002413f8125026205242318b5c829300146b889db02922604887414985e20f3c3df87c105ee200c4c082f118e61b2c733870b0dce1a5482f412584fe04c4004828d13b630f4178800504ca05245ae8c75078205ec00e8125079e0d4c49a863a824b082c2a5838d0aca16cc24e901301ce1efc3e182390eae049403681c9029a3984639428d800a09941468c3d1fea31842c182150a96075c14d8b5d0322116c07e83f104e63e1c0fe83a70aca076c67f82a906a6))) (q (q (ReplayFast.packedGroup 6 0xd546208c0503ae0bc402d857b16c2060c233407f806e0d541e1872f00a6005c0548c0480a7005c884803780a6006c7328017003600cc24e803718b501ae81c8c5a80a7005c2c3854306ee3192014c4ff068a15ea00bc113003600cc24e85870786004400b80290e8a1cbc02984ff02ea1acc7af83e700b601ac7329043051601fa035cb531d0a21446c08b5680b705d47af80330b0e150c2cb84e503220724834857b085e0d9c04c8023106e016c392843e8053005c00d8011005201ac123835f00ff16141e385eb09122da2035c01b002e00a40088033093a3994507835f016900a60298113003600cc2c3854307861cbc03580cd09b2105c1bf82e70ba200a4114822d0bbe19bc42c82cd016d01ae019849d0a86399424282e711120d7c01b892480a7367c00bc01b0022161401985870a860f0c00b846300a613fc0ba86c50d863d7c39783c700d6100c468807e80d7005c3a2805308c6006c00881750b0e13fc35986c50d860f0c39786ff1ebe052c019849d0a86165c2728e65083e11840b7856f103200dc0f18803119e09ac59386e680a7005c09383c300361cbc2318011022602e403580bb029a16141e385eb17fa014c3df406b8e5e118c3a280330b0e150c26c83d504461a1c5db85290a4a1b6c8348107066a05b40188081021a01aa093c01b1cca0f0c39786ff08c61d1400880b90446004405c8543083e3994019849d0b0e165c27282f1024e00dc0a688cf1ebe3cbc88e4017802e0f0c00d872f049600442c283c716b1005e1e1801b0e5e092c008824d0786006c39785430fd2399412580110066127411285eb0f8234845ab801716b5088e1b58222849b0d7c507424b8b0e165c272825d093d091e2c283c71429089601b8a1284472c9c85542218d5a0e3a058c0b110b107e60f1844d09d106ae228883a80370f0c00d872e828703b40d540b986aa2d0205ac5eb006e1efc8198b6680a71aec17240378b0e150c414401b806e082c10a87450b0e150c00d805309fe05d435986c50d86277c17880a916c207544a08e4518821cd472782210b3640941a98ba7030631b407381cd06de388424b8128815305d43a289410152250437f82f102ea3d7c1f3858709fe1b0c36286b30e8a150c62d862f097e3c9c41786a10d4619ec330840100fe184c88c81288153003405c4053842a161c2a189df05e202a40ea8c0506aa091c1bb87bd0f82319472c80b518da1c04343834f18b6102402940b59006129c7aa8c5b1fd20dc2054c20b16c1014e2c385430c5e12fc137401b806e082c10a819b0b0e150c27685850036014c818903310761f4c05a831509fe05d435980a905e20f1c1ad8b59073a2d5c31784bf1e5502a62b9850f006a39642c289a910d621bc13f82f3091e07e422a818b031a02a411140b5a0661efc05a82f106b6091c5a040b5938e386c4d4408b90ae409a029c01b0b0a00dc10a858700a613fc0ba8f5f07ce27441e3808b001a30e2045c2f10d66161461b862f097e3c9c3e0882f10a20f2c350870d074e19ec37787290b621b7470e8de880a7367c00dc585006e1d1402983c7011602d400d892b017102d60ba800d0a86107c2c384ff0d861b1435984e5016a0d4c1ae83cd09ba1bfc14d85e52232050c3358b8a82df0d4c4638143051502d617883cf0f82200c373862f072e2f42045c58500a60f1c17883c3006e022c5fe86bb048e1efc172814d1ebe02ec2c283c705e22ff41aa86bb048e1f0440186e70c5e1efc17b870b0cc208e41be855d03da02f45f48e7d21dd022e37f80370e8a161c2a1859709ca107c045800d07e60f44267816d036e10dc85c8411044a02d2045c543006e107c02982f10dfe082c3a2859709ca022c0a681b9024e0d541ae88f9171a10c41278bc0824f16141e787bf04720b940f586bb03aa2d02045c543083e16143a285870b2e13941e190db080e1acc85c86db0d5a029c2d881d30ad6012c0c98837039a0d4c1e787bf04720bdc0f6885b0e15014e01b82150e8a022c029801b10da02e61de8587143605d47af84ff0d861b140a586ff0a8601fc14d842f0106126402580b8803705d47af858709fe1b0c36285431d2e04a400d807f880214a41a281cc80a70f0c01b820b042a014c05d814d00fd02ee2c38a1b0e8a165c86d838f21721b6c3568e270175014e01b82150416161c03f814d1ebe436c1c783e70d661b6c10a8103176e1a1c4ea805308162762045c543006e107c10a87450b0e13942d8808b09fe05d418286b30d86049c1a9835d10da26c40a1c4dd080217942948525089607343f780810095049e006858510da275429e82c68117022c01b410386aa271a045c543083e082c10a87450786022c00683f307a206dc21b90b901f6104405d408b8a86107c37f87450b2e13941e1807f029a436c20390b90db61ab4053804b032620dc7238f1106a610c4045407f935201fc4e3408b9ebe436c20383e70d661b6c723840900a727544ec862f0a7a12a4726403787861cbc0458a53006e022c0298585078e049c52582f10786044c10d8543060a12145229033073a1efc41d87d3105a17ac1a9888d111229245118e57067a18bc11f86a11e563c0433d816f0c72040c12f82d4824f16141e382f10286049c52d4143a0661efc88685ea824f28d41aa86bb048e1efc3e082e510060534373800d211d) (ReplayFast.packedGroup 6 0x3f6a0c4c189072a118c0078b5483130e540c440b38a8e402c05941a38d7606120c4c00f148d06162c282bc82f7003c62841619f021dba0a9c6b30d7213fc004402b811e39dc0158f18829712fc82941498b0a1e0a084c4b91d39003e0078d7481cb30ec3f48c38814f18bc0a5409988161f6c4554027a026009c31d400f878608cc00740138a661ae418f400f878602640b08099001e0f0c00984ad16c1026600781e30afe02640ea81088133003c5b08013014e039400781e30522083c1e080fd00d20804101903503a615b40c1852909aa1ca433d809902b20d7c2f4814881332a1c53d8a830b2218bc04c40e58786054c07281619ae2004a0a9c0e503aa003c0f1857f0213294c0ac83830a66056483a40e5801e004c4768b608027003c00989de814f31ec007c01303c60f0c00780a7021235c429981d50d7209640a981610b2a15fc26f904713a221bc43586f701c90426053800f03c614cc0ea86b904b2054c0b0859510c615fc26f8a451116221c37b83a901c9029e0538013001e04241e18d71138e0e5c4db4109830a078a072c165100a143c42580a51cb21ec47a68379031a0c042da401785da07f2007c1e3002641bc07280a7001e3fd410a845b002d003e05389a90d720f04175820b02f6404c0ca801d021227440b28851100638fc43689c7001e26c2072d06f03c6218c009897f141e1ae41e0820f01fa01a481a84d5149235b452540178d722d645a0906110aa21443fd88030f9238fc0a6844f1645004e17880170026078c2bf818901ca07546208e4504d2409406280e701da31944da8c6c8313005c05383411809039663d80178026078c83782f1002e261c29981d50d7209640b080110b2a15fc053891717ee06245cd83c718722f3411f81a30b6203920d1c4b1097e30ec3808c3681cb37ac6e0833b046a03946ef41898d7215fc1ae8189079e09143df40178afe029c1e3801717a60e5c5fe40178d7214cc0ea8259029a0f0c08980dd002215fc0538017034607842c4854b0d7214cc2d8839704322f443808e21012a2f540c18527086e03b476742198c5e12fc111844108922f54076840b108e1d2441c867b0c0a1b445db41e18d96417c25884bf17fe1c045fd41a38d7207f40538b8d072e2e2a0c4c6b906ba062429986b904b205842bf84df079e05bc3de87bf0dae1b4c71e82f709e21fb422e85f100e506261ae863502e3445c1e741439d7a050a009c1e320de06245b082f1014e004c4a081711809004e529893f0025062683781e303c20bc40d182190d7215fc29980a7044a2d4c5a0858903ae05942878855017a2ccc3fd84f107ce06245ad84c5075d062635c853302ca21543fd84f107ce19dc2c884b1100a417c220833b031108965a98b59018a143a0f0c1e320de068c10c80a703c22d02111c6b90c5e12fc70983e708e6198486a421987860bac1cf82f104160644175854b043224640b842198d7215fc37b87d709fa0df20d1c863141e06140d141fd86ba2f0c71f41a390c615fc17883c7149615fc43186b90a66029c5198a45067a075c0b2850f0cee215405e8a230ff613c482f83e7067606242208449100a164452641898b1211d423d85b105820c8c6bb418590c6029c24d8a3282df2f0c374401386be05642bf85330eee0f3c28b818503121efc3e0879f047238f42388d110d7a079c07781a30836004a053c017014e203c00440a782de005c0048827058621441aa8ed90da214cc0b18219062a029c0fe828d1fea2d848318b5883fb152c18a85970786064482b81fd06aa0c541e1839f05d6088a053c315002e1b2c0048827058621441aa8ed90a2e195431386bf02c615fc00c80a71a9e19843858293142d029e1e18315002e002435f81630e5e0e7c1aa85330afe0cac17a81df014d05be1aa801702dd088e4f98f911efd08661aa8017001217ac76e882683c7005c004416f8daa3b64004414b8d021a8441587e706162102093cde50251040e08189d2821b1c0c88c41078dfe0b42042c365010903be2bf82608177001458140b98a8e107a05ac2091b3902a629e8784813314c4136407f87be103202dc4bf04cd014e29185ba806f12ac310401b843203ba00bc01b0786005c02981f700fe016c01b8b6080b702e4333828a806f005c01b83c30036014c0fb80331af60b3c24e805a80ff005c01b83c30036014c0fb80331af60b3c24e824d16c2016e2c3854316a62d5c25b8b5880a701fc00bc3c3002e12b40294017802e006c2a183c300b60d7c444888d12fe117c397405b803600cc2a183c300a61334397801d00b6250422f405b8786006c029872f006e00cc266801d0b0e150c04c90330f7e016a04cc01d1232117a02dc3c9074e122a029c053002e006c1e1872f0066161c2a1886d019a0b9c242837f09b1014e6cf8037802e006c1e1805306be00dc48281f701720a2c3338a0e80a7016c029801b078602640fb8b608133005c4ef405b802e006c019849d0b0e150c2c2801100a6016c04c80a91af610ec5ab8b5916b614f4829862f0cd2102c221885105923bfc83040a98036005c029890481333fd4482405b8036004402981e10036014c03f8d7b078600cc00b801100b60db42ce8fad1b2101fe00d80171209016e269890480a7006c01bc3c304961cba00bc07f00a61d141e1801b0e5e005c089803706a6)) (q (ReplayFast.packedGroup 6 0x3ac193c00f064e0ca60078a74860317ac18087be864f265400782f1079e1efc572830185ee003c25c906320c20c041d94315828a0ab408340eb856a0f0c397800f01d61d34157c00f063e2b7c02ac00f132a015454b40eb801e0724193839703be093c07582af062a0ca41af83ce8653003c3df82f70e161ae45728329133e276c25183008653003c25c8301158d0c9e00789fd06470c7c007835f0bd6265218fc00f15be1efc17b800f204e2b92155c3c30555049625c812486372a748138a98862b003c1788990860f003c17682f1131d0c063348d2685bb18bc25982dc85eb01d405b42f3889a044212fc66904bd0ba607e813285ab003c572409b95fa2bcc57b86d501350b466548c1f1f1e32c2166c35f0c5e01d425f850a8393082c0e442178ede1dd416182168593003c57442c7801e2a5a162c00f157d0b0637a8072857b003c4fe428796020a1c57f41c98a9607241a18f0c856b003c57642af88c627f2155c00f01ba27d2151c57d0f750a862a0835f030e1d9214dc6b904e90a4e2be828d8d7214cc3fa4283994a0a0a145c3e307ca0ec200fc01f060d08161f989ec838717841f2829b0409033e0e181b30a55032e2498ab88007032c00180ce840b0f8c10242858a621462141cca7195a12cc65b427f82ea04a2137c62f153509b65778e7b15bd09ae178899484d3076442742678d7202ea130c6b90f0d097e2c08eca84bb2dc43348b76849f3d4c5ed424d86960d2467340998b26285c53d8a871fe20bec04c424b8a96092c3f4801c848b0914808424b8a9618ec3f48cf0848f3d7c122c469006508d636a86f1050508ce0fb8b64845f003c2c18585193d08b60fb8b7683df15fc3e487fd05861dd442881ef0aba1eea113c7d717cd08960a68bdb0b0a004c11141bd8df206f442e83f8844705345188be702ea08863eb8008842f137c07783750abd06262c28669018a06220f4c6f10a621b54317828283472f9c8828e84821f152c087419f99061ae464241499ebe150c2c381e8821f064471940f1801e26ac0628b70815f12fc622406b83ae03c2013c02700d602bc5e0865b17b502be0cf802700d6043c0a48c03015e0e543d18c0e815f0e540d180af17ed068e0c381d5029a056400280070422436c4e486b30ece212c42a8e5906161dcc7598f551da63e840738c0d0cf6125c605419f804e01ac08781490cb60e543d18c408293301c013806b0cb631ea087c02700d6043c0078c4e821f003c32d8bf8816b0abc2a982e880d701ac5ec806b004e02d48508c791806068c63b40b5872a02d2072c54704420fba05ac06b033d02c627280b080d7009c3978223044a085c013806b000a02d45ed80b70a623dd45e040b5800a075405a8eab180902d60ea81491ef61b54153839517ed01ae01380e517b6001c4ef8587042e0e5460286d518820eb47878227101a20e463680b500d5039610b802701ca02dc3788bc10daa043a072c00701ca0e5484881a3138d039610b854b03aa08440388551072a0392112ca330e5e288c0ea8eab000a294c10883951489088e603872f14aa088c112800502c631ec4f08ff50f920b0c428906318cd089600389e08447009c0ea82231d560012111c02717ba088c1f88c7a8447085c732854b0fd20e5463d8c5d18de03b42c281d50d7614f43178c430dee40c41908e5921c9087e3178f2a84330f1c63f42119e1e40c20b3ca471ae2274a0a4c6c10b4a2362078c4a3043d009e013814901e2300c013814901e205ec63b40f182ce08445a78b510b0a089436a86f10b0a15042a18007134e03c41e38b4707a20fcc00686b3029a0b94190885d0c4e3b942618b4881e3001c4d385430b0a2d141e380f1168e2d241ec87e88423059c0bd8b6082cf086460282190446059c0028f7b04e9059e1088e650b0e40e4003822d033608bc1088166845f08442c38503076a06520b3c6d50a821bc42c286b31e7e425484683210d12189c0b3422d87d6273a111c219180e161411182258f4a0012111c19b0a820ed436a82110b0e150c7f185010de23dac2c281950a061acc7a083210652169c223421982f62f6c10c8c7b042239941118587006640e424e83951882075c63285a318d9086663d8223000e08644ef42238336001400c86cb1ed60fda10cc6d506b20ad2100c00f17f1078e476839e83c30f1c62341498292009a0bdc6bb02ae0b9441d87631dbd05260078bf9001e05ec7148c4e814f18bc29e84bf0daa0b14455840b014e348408c842281a31b543408149081603420a4c6d50b2618bc455840b1e6502d629e85bf0c5e0c6c3724027816a2f6405a8bdb001e2f3c5118217016e105c0138b31167e1b5429e86f11c8209ea013c00f179e118c01340b58292067c5af8a51159215940ed893b016a001463c8c77180616140b18012833f003c6264189897208bc0cf414983121cbc0f0802783c6009c5a0821716c22d4c37886d50292212c42a830b0ff6209c00285871dca2d6c81c8b57021f14f4317827a804f2b2419383b50aca076c0878cf1004e02d41a98369000a08046e38f7b180a11645fb4201800a15fc0b1801303fb101432a41e396c60c9c1da810f19e20f5c01341e1941e295452981e1000a14cc7ba8a3283c308441da81950b0e140c3598ff10de21d9c425830b0e2e19ec0e98ee51499074e1da842d021e) (ReplayFast.packedGroup 6 0x2ac0ae800302ee16c410a820f01160a3209fc0c90b0e150c1d08c7d08422eac11f9097053e0a64808861d0409022e0b0813f0a82022c0a690db0d66143c05e8246811729cc7308b710eea022a09fc13f14d21acc81390db10aa053427d41618192090415590db029a0d2473082a502c10aae359834b054a1162120c3730742036c06486f70b0e150c2c2813f14ce1acc86d814d1cc21dbc3ba905310ae12a43878a6b0cc20902123d0311cb22d5408980c702cd05de0bc800902ba000c123873b015600cc2c382cf049a12746bd815d03ee0eec2a1872f00062d9463e8c7f20a619a40bb88510ea9091e0558179001200cc2c382cf049a12746bd815d03ee0eec2a1872f0006091c15284590d6605da152c627053e43da0bbc3511caa05dc133c5d105cd091e5b784b716e1085e39d8a56827f0dcc22c82170741045e09f8b54817731fc32e8c7c8157057400180ab0b62045c1a2834321b60a5c05d82670afa091c1a3873b15e1091e2998246852f0d141a190db00120a6c122828d8e7630d2122ca4706ce091208bc15d0006045c570424790aa21443fd880309e21b9c1f386270c5e10e457f4117815616b42d785b102ba000c5e7839702f200244e98585078e045c14682470d660d2c22c86270c620a7c87b80c91761091e86d814d048d0a3652b8c7f013a032463e42478b0a0f1c37b8e610ede1dd442b870f0cc21a643138f81029636ba08bc585078e072427f81750d660d2c0e68f110306091c22c86e718fe2d9441c883b0192075472c823918fa07d40f684bf022e3782123c6270c6218bc14f843d175d05e6001815d179e0e5c61a86b908b205e412240ab82ba000c0558ae1068a0d0c86d800905360d141a190db00122f3c1cb8a4706ce091c12289e2848f1ae41a28367048a2eac1778d82848b1ae422c8631173902ae0ae800301562b82121cd7919ca187c08d82bf1a3d074e24282e68157000c0ae81d3179e0e5c055858513c633941e3807518fe399463e40ab800605740e9829b0012274c0198d7919ca046c08c850f1a3e34c435980ab2021074e0018bcf03a6002426d8a4683a70e5c35c81d314ae116410bc6270c623a1c50e41d38d72071c1a68d9682bb0e4c1cc83d907ae1cac0ae8bdb000e00141498aef000e001414981d303bb28c40ac822682bb1cac1eb83d907322f6c1cc839302ba0774108c399157d078e33a8247069a09120eec1e3053600142a1858703ba27120f1c6d50f4205bc00241dd9af2339408d81191a3e1cfc698416f8daa210c019849d0b0e150c05b89b920a61e8c42f88ab134a3b4c0b789be82bb0e640ae89f9038e3ecc0a681751efe00120aec3990726057451881d3838e05340ba80050fae310a0aec399072604340ae8a0b0b0a0a34002897b006612742c385430de202dc82980a710be28ac769816f8cf6074a0aec585051a001409ac211144904360e3814d02ea196400241078006313a07cc4d320b503ae8188e59018f3acc073813481830fd462240a380062b8204ec4bf00ea342203ec2170fed01ce0a6818880c716140f089d28007003c039809d00fa3fd40608cab00e601f47fa800f13fa01cc03e8ff5056a0f0c397809d01820db41d280db073e0dcc01f831709a6114c089800f077a1374156813501f2000c176806305be2b3445a8aa9052e394c57480c707a1018e26e83bd09e62edc03186db061e043407540039a52376c00180a30e960a92075c30f0bca090c87740c1858e0cf47fa800f018101f604e8073056a0f0c007807d01d60d541af8a951ae227ea075c3c3056a1cbc039809d00fa0e7c00782d5058e35c44fe86690b02003c2a08acd0d76418c0ee8fbd10962b9c36885130fce128c8678bb680fb0cf400783c3074203ac1af8601116e22d403e89fc81d7003c163831f176a0f22063c2c1018e3a0473c409d80e60f0c397820f01d60ad41e1872f00e6003c08381c9193a0272083c0730786078a04ec20f001e165c0e4815d072e0efc04e85c11f8a093c33a852105b2127c083858706720cec19790871c061ae4502415d8522007410783c30742035e1e080fd05d20e6c06b843e81d704fc1d080db05d101ce15a80eb05560574007899508a6003c1788329079e1ef43df87c105ee200c01e80730d761c2c37386270c5e1a2c19a82f9058205ba19ac00f15c501ce0078acc807b0f3c3e088030f7e0bdc71e800f0afa14cc35c87c905461c1c278870b0dce1bd437986d7007a17c4459862f00e50b06267879482df2a844658b1682bb0ad41e1872f05560e7c1d282eb001e05744c9897906aa0a5c18a89da82bb0ad41e1872f01d60aac1cf83a505d6114c00782f106520db41e787c1100603a40ad89fb140a1aec14e81450dce27dc083862705720a7a0adc4711a42200c00782cd15d22b3457186bb1fde3b7a074c00f13fa1ae4299857d05e2003c1af85eb0c4a05bc3df815d02b6145c36b86d31c7a0bdc45780e909e20a8c38585f105810aae19e833501d60ad402ac00f132a003c1a082ab0a962b7c00780550f7e1f0417b88031a4205941958ae9097e18bc0ba8f2a86830bc400783c303360d7c10d80dd079e39943e08a9b1a4211c41664335866a0cf61cb82c4866b0ad407581c9001e0af44ca800f06be17ac3df87c105ee348423882cd15be003c0b2832b95c6032457440eb856a)))) (q (q (q (ReplayFast.packedGroup 6 0x8b2037cc1900de29c2017c0030116006c2cf802700a6015c1cf83a5007e01942a185871fc6031c2d8820f005e2844088c17b168500be2c281d5005e044435d817b14d2418c425885510a239643b9880303da0dc475c411183aa161451b8c130a8219a44de814d21b61acc385884b10aa39643b98eb31cfe07b2017c5430a02161c2c2811308a606c406d802f0d7605ec447889314d60424533824103560032084c6bb03aa161431784a90dce414c41c883b0ede214417281ed0e1a057c0a88264805f114c47e8901146e30542a08187137a05340a7815521b63d7c00686b31e7e0f9c1028c110c5e12a42058f271a5a00bc76340c78b0e150c272859703ee0b3c6bd8033093e2dbc24e8b430ad22dc2037c15706da042202bc39f0b3e009c7fa82eb042a08b46b88b4316e21aec831885510a21fec40188270dce00243178d7b16dd014e045801b00a6015c1b64065982e002413a8e69146d015e00d8003189e006c00189d30116006c2cf8027073e014c01f80030b2e031c2d885ad037201bc734800909ca0eac36d81b51cd200241d586a521b63cfc85c87450b0a0bac1e38c471cd200247af84e50d76161405c800d040a104c20a811d00ae019411c82f705ca1c2c386815f02a21994331855d03da02fc0888951129a325c74584b10c52095c69b4111897e18bc68981151a6d01be0dc85850b2e0f1c609806f09ca436c7af83ab001a1acc1f386db182206d425f862f0a7a1024726406f85d62d0c0ea8585182e1b2c004811900de0be43a990d680df1b2c60b8585078e304c1758b43120623fc2a58597182a12c4076809d1a72189c037843d09ba17342ed841103f2044208ccc11097e18bc68c86e7107608e46f5811b03d9031e045859f004e000c00d839f05d6046473480091cee1d142c386bb0b0a152c1d283c7018e254c5b8811f029a336c0728f2f027a286c1de82b0827b05347af859d192a39f43178d69063a362208fc1d50b0a0f1c2c382e503d61de441d876f0dce0dc40a586271eaa325417c8c9a818f39dc3a285870a96165c73287e9023a0b940a68cdb21b63d7c79790b9212a3cfc1fd80c6823b1de441d86e706e218bc5b78c9703aa3d5208cc5850a962d0c1e381d51826162473287e90b66304460a849d0c5e03b4205809d02961dbc7638a8503d5027660b80090dce20e441d8e0f05ee0a8a029c08b0036167c013839f0006014c04e8c4e8213305c36580191aad027604e89cb02f6260a04ec03f021216c410d81df0b0a0f1c04e817b0d7639a4534800909ca158c53584b11bf63cfc08c814d1ebe00341028e9314cd04666fd8d091aaa0b9427c883b1bea0904373841b14cd02762c283c7182628dc14d809d0012063c6088391107504262c283c719ca04240bd86bb14d2365c7328a671e821842084cc13146e399403a8c1080a7022c00d859f004e0e7c01f80030b2e152c1758119183225644ab89e916ee075475580090b0e014c2d88109017204f408e90951e7e05347af81cd07f608fa084c9e90162042464f411d8b0e07542a5811f0ede1fac0f581e70a9e02f409e81ad19be04746aa41ad8172255c4ac816d09f211d4226844908de328464c84b11e8d04f6272854b0b2e436c1e88fdd035a326430c84bf1d25047e2c388030296090464c405389ca071c0e78e77029a05cc0c1819300a6012c018813d0ade113411741198006022c00d859f004e0e7c1d2803f023216c42d6811e831f304c1208c10823f0bac2a58597023e272c43a887313561aec73481d5001208c40a690db1ebe073484a8f3f0c12064c0c780c713ce4234831869910a2189c88942318d76161417281eb10761dbc37391010f56189c4d9832d04620a7a08fc11f0e8a1614175854b0b2e0f1c121814d21b63d7c07281cd0d6642e484a8f3f0c12060c0c9818f018e423434c86271e821b9c50d8839056239641d38f4d16e1031e1fe80c6848716141e382430ede21440f5884903aa1c3435d8b4284871eac401814b048a090460986bb22020cb437382431761091660886bb22020cb43738baf048708c4736424187a20e1c160411f982e1b2c6f38d0d023e37ea08cc59f004e0bac08c413d83aa33940f58d1f022a04f208cc9d3038e152c0e78141032614840c1814d0b0a165c0c482410012161c3a28173023223343988b708233075467281eb1af21dac08c8eae848313b435c90dc847f064c0c780c783f200c200dc08b0b3e0f641eb872b004e031c00380050d96006c11dc01902f3057414990b114121f346ab415d95b60fdc503401b800e00147fa801b038e05347d98f7f15b62c4c6ca82d0818f022c39583d707b20f4c2cf8027018e05744d18179072a2b2a0bcc59f004e28245908add0d760e8c57e86f705ae00142a1858704860c246cb415d8b3e009c063817904762bb40ca859f004e0a4c00285430b0e3f4435989fd0a8205747b0423b8daa2a8c54a89f515260a4c35d823b0a820e540028fcf1076150c34082f7153e1fa418d417982f20e544fc899105ea33920bcc6d50a3a0eb457d8acf13fe1aec11d854102bb20ec7e78d7905ee243a063c59f004e152c78680c7072a2afa063caef15be2a5c1d6851c8117022c0ae810681170574001808b052e031a0bbd0090e71058638882448117022c063c00302ba2b82055ce59017a031a045c1790012) (ReplayFast.packedGroup 6 0x152c1ec85890b6612743f4872b07260e6400d800509fe05d43598f5f07ce2f6c05b802b03462b2a015c54b016e03443178ac508b22f8200dc39907260f643958bdb0b1202dc1498acb17ce054c033401396de19745ba40038dee137c2be86b905463d243cc88548003000c000801315c10006009800100360f643958007000a0134015805307260e64027824f0cea42140a6803717b5013e0158e65009d014e1a986cb0229013e29a8aed15de2b8c2be8052809b001c06340378cb2352c37b8afc8057282450386f10155004e01580130036000c37680368093002460b8e30806f004c0018c4f0006006c0008013005601242d885ad006e083c14d800916aa07541178c47186a409c1238855017a191201bc20f189e2d541d080db073e0d4c01b80eb027d00de0ea8595001238c401b86f7033d0126015819b0026006c00180490e763c1a024c00100261cbc1d080490522007406b40498026000400181f716a900ae0018013003600040158353041e0464523402b8026000400d800300b200ac10a8a4680570d4c116804d1fea01ac39d83a51242026437f81c70a96073c0a081930a42165c02483310b0e05cc0158ccd00963942024c1c70a96073c0a086eb02fe01240278073176d02660fb8085988e2d0c41a8b2480e704cc09d82df09aa0a64877863f0ab207dc592406b838e0534116839f0466136c110405980261cba026c1f71421004e000859f0e56001c013800507260e642bf804d02b22f6c0098226809b000439583d907a6006c1a9808502320a4400380050afe167c0138399072601cc03580990a921354724813b0272159407181ff009a0162035ca8314c62a3c0358a86813315fc5188533046a18bc5244073823209cc27780f91cca03dc45388a300e62262042c00107b2167c395802707260e6404c8007000a028c09d813901c60214060c417016d02162cf8027010a0e6475a80c08147006c1a984cd09aa028c060c0c1142e2a0c53d8a8705f63e0c14240c1946215fc0f480b68147071c2cf8225004d026600380050e56134c2778ff51cca14b42bf8099151e299453e8f830c5e0b6a04cc52d0a3615fc26f8ff100fa01cc35c8a13054e296203ecff1142e298c04c82fb08920742039c52d00a718bc11a40018002000c0298ae0806f137c2bf815900fa07ac165876b0ede1f3c16184411ece03ba000c00100a6006c001859f006e009c1cf82eb1e0d00de0398053000600dc4e940718e22002201bc00300a6000439780710b6207242c283c7006e291c62380c9018100de01b800880e316140e483c7006e00242a18c47123e074a01bc29b148d0006029800315c2014c0018c4f00e2014c00d80030002066c10d80a3006e0d644e540a386b22d0a01bc19b043a0d640328c130a8639943f48c11182a18bc01b400180a6000c051800116a9028e00189d2800301c4029859f004e0e7c01f801b0006028c2d885ad043607542a88107188e139449081d50b0a02e45fc891f0d7610c462484b101da000409a81ed03d6046c0a6831901ca377a09ac76b0eea383c81b4107801239a45fc40a38b0a291c0ea83530a96071c37581cf029a060c0f5876b1cb23d347aa83a71e6a1a1c624407180a6028c029810700a601c400189d30336086c14d80090e762d5410e8c35030e07542a190311cb23d5462387e9189101c6038807380a6041a038c05300e216b42d785b10036000c4e9821b0e762d542c283c706a6311c61a86f700e6002427f8175019208f43598f5f188a21441f384bf1b0101ce37b81d50b0a137c3eb87bb029a212c0e68f111cb23d140c181f51eaa11040738495189101c6029801b0006313c1a98a4709b6071c004814d0f921ff4161877510a22124151405380360f64395805300e6167c013807106a604642cf802713f904662a58f0c80e701cc10840ab8afa1eec29982351096189c282830b05f23b945014073860601cc1cc872b07b2046414d800503c602ac4f0411980e60e641ec8ec5000a078c4db80ab8b0e150c05b84170c5e01d46718ceb19d21a34232861719d901ce1cc805303921cac518839917b60e6402981c90e560f64055897b0a861bc42c286d5016e18bc29e80a7064228ac35987e921b601cc51440ab873202ac00240538e56006c08c80530b3e009c4fe807186b22b32029c39917b6014c1ec839907260464395807113f22a4c56587a3158101c608e8071023f2cfc4f0821d17ce150c8188e5917d63acc3f4905880e3150c59987a313a2075410e807117be1fa45f0411d946204d4505411980a6150c00d835307b2073c0c1872b0b3e136c0138119072a006c39583d906a6136c2cf8027157d04661368a9680a7001439583d900360d4c2cf80530d96009c0638115803205742cf80270afa14cc35c8115046a051c313810d10960be41858ee514060d6456b411595ba0d64504410d8a0a18bc1ac8ad2818f00141a981c7029a2bbc32c8aec80a7001439583d900360e640298bdb015714cc02b405387320e4c5ed8353038e0534029408b97b601be7da80578afa02dc317823514620a6c56540538afa1ae408687c9058621441a38be6805f0984151401b805e000c00d8ae0805f006c04580030b3e009c1cf805300ae00bc60c8a710a82055c03780c70b62083c5bb8cf30a9a02ac3b040c78b0e13942cb82cf093e)) (q (ReplayFast.packedGroup 6 0x2bc61a8e851cc62142029c5850c5e3af4764876f10a20f9c0b440038a66137c01585b10b12054c2c28007186a3a14287884b10aa02f43fd8b551e8a000c278844114b900ae2c481530a96001c000806d0fd239942d9849d00a6002427f8175068a3d7c0e583e70306311429e862f1b022144742802b16ca3a6464040538a9616242d9849d1cca054c003800100da014c75e8c4480a72144493404f842a3fd404885870376019a018c39b016a00c2026c00f0b0a0862021c473059611d201cc189188d00de0078ade805b2dd40078aa08057278c0078996803726ac007898c80332dbc0078a9a802b2794007899a800f1cac1eb83d90002167c00a8007000a006c01386cb00562b745908019011e3fd455d88351629006656e8a0900320fda015c6cb0daa00ac0168adb16263e346ca8039140d00b629986f10afa1ae411a82a30c5e212c1858ed31db61a443478deb099a1354584402b8a661b2c7fa8e65003205742be8293021a08d200dc72b0732006c565801b07320e4c00a8007000a1cac1ec83d3000200ac299806d1fea01a40168c93151e2e240eb8159030e37cc687402d9fea077200dc01b15da00540038005073214cc1ec857d046a18bc05b401b87322f6c1cc83d307b200541c9801b0cea001c002857f0de214cc11a82a30c4e212c18580a11da5006e003800509be134c7fa84ef1cca01a400d802d16c21ebc620402d8a5a146c03e401b8a5a15fc76286b9046a0614317860d0c810056395801b0b3e00540138aee80371cac2cf8015004e2bb4395859f002a009c00d83d707b20f4c00086f1005a00dc1ca804300e60014365857d0a661ae4151823510960c2c769868f0d22417a021c043009a265c4c68d85133a0eb425240438a9637bc0878191202606542b2804302fe16cc03580b309920f52026c06d009a0254027825f10960c2c0298ec3152a0d5c5484053959e0d5c555404f95aa0d5c558404d8daa1bc402684b904be212c42a830b0fb2013c5798ec31535013e2c0853d0c5e19741908425218a0012026cad515ea2a748818b06806f00b4378872b0b3e005401383d90daa2af405b8ac30d7614f43178581064100b6378872b0b3e0054013801b07ae0f641e980011cca00b41ca804d1bca016401b404d9cca16242a5824b0fd216cc24e804d132e013c4cd404d8de201345798a9b03f62c22026c04f014e2bda01bc0050afa14cc35c86d5021a0c82016cabd005a0d644fc40158e560e6400a8acb07322f6c00a839907261cac01b8be7138a07c45f54037802a0e641c9872b07ae0f641e9800100da3994029804d000a02dc01b8a3080a7152c12587e9033602dc4e28223167e2fc429e862f1fe6060c74c4015802a084201bc53f00ad00b62a585890b6612743f48036802b0e645ed85850de2014c01683990e560f5c1ec8001016e105c00a86d50a7a18bc02b8321000a1acc2a18587049a20f480884331e01014e1cc802d07b22f6c2c28053016d019e2a5858702ea065c0a44053882e14f4317833f046a0012016c39907ae0f640008e65005a01345ed80051cca1cac037402d87322f6c2c483d90a9616cc24e87e907ae1cac1e9824b1cca0e641c9858502a600b43b3800510a205d47af83e71b0202da016c6f10a660a8c11a884b0c5e0c2c76d8b791d86321a00dc72b07ae0f64000859f003600b40138053072a019c03980050d9608ea039c59709ca049c2a18587006620f481c842f20223d7c84a9093095d019e7328de500b20014365817880b339942c48543034e436c7af83ab0fd2025c79f901d0d521512029c72b0b3e00b4013801b07ae0f64000805913f2399400a8de500a60014365815d07ee0a4c56e40538a86069c12a90db1e823c02016c72b07b20e64033867501c200b45ed8acb17d60b4c4e2402d87322f6c016839900ce006c1eb83d907a6000414980050a86161c126883d016e105c00a8f011dce262c859843e805b0e64033839300361cac1ec802d00562f6c0028a31023e2b2a016c39900ce19d41eb83d9005a014a033c39900361cac1eb83d900023994026808b0009013600a859709ca150c1828485012e017430c8f0106960d2486d402d87322f6c1cc839300361cac1ec8293000a05bc08e401b8e560f5c1ec83d30002167c00d804d004e01641ca802d00ce37bc0878191202606542b2804302fe40e41ea80b280cf152c577806715462c4c4d08afb1d8612e436a83ad10be37c440184c90b7e2c32033c0670b0e00cc81c849d0b3a16340398af315362c1c1d68da680e7414c317885f1bfa378c3468ed2805b00740358073021e00b431d4073800a137c0398b1b162a2c845528afd0b0209a2035c01d0a96161c019883d09b210bc04a85ed00d501ce002806716322a8c5898afb03b206f2035c54b0b2e40447af90b921264234844816d006202c428a40678526001202cc67500a7093c6c9404d80361cac1ec839901820cfc002802b067e00141498bda80572f6c05b865d17d5006e2a5872b07ae0f641e9800100da167c2c48e650fd2092c2d9849d0036009c015804d072a014c56e89a3154a2bf45878b1b01da14f4317840b090e341a029c09b009e2b4c54d899b16120eb40768e6f0a0e2312027c53d01a218bc56b863d153d01362a585b3093a2b2c01bc54b016e0344562402b96422c340688b188037) (ReplayFast.packedGroup 6 0x2400fc7111869006e003800b16a90056003873b0029005e35c8176802b005400389d30b0a001c0f04015800e0e84397800b000600042c48017002a0a6c0048543107a03241828ee7012e008c012805d00c2391c392871f0e461b7436d895f087e0c3c2258f310b620afc23c40158e5e2d9410d801b00e100460018016801700540078aed002a007c1af8187000201b400584710f820f241d3876305ee0a84176800f0006001c00880dd025e04ac01083a5073e2b3455486bb14fe0a3c385866121dd008600a800f0e9a005400f8d63006d007e00182bd002b01340008007000607cc0ea8013002a0e7c1d280210a8201240c3801f03ee04ac2c385431fc6140441e806d21a606a43b08e591f4a0e9c1568a7f00be012c0a283e8803f01b410d8033003e08bc09387ad085e4342010c1d514e228dc2c280650a86161c41e8021005229a441a9063143a215404987730d5e3022014ca7100ca008408985870a8628dc35d8891111e224c44a803f08a606c45358f070212299c049800d143a053488082e51075008653881f30436260c10e8a69003f39946f28058802b001c39d801303aa001c001800100da007c0108541030e00540048029045e1eb40a6812921b6024c359802b1eb62eca015cb9d186a202c2844029800e0004036802103aa061c00a80090192313c03681d5030e00540048c350b0a150437b8c450c5e0acc624840b0952108c3e9823905ee081a010c0070226059a00fc01303aa001c0f98003000201b410d8a47030e0054004801b00c6313a00dc5870a8620f42728e65060a007c04b802100ba01840f287ef1c8e112c4af4017800e291a00ac5351a1e05646f94003802a003c57680170006001c1cf872f05d60054007800100362a5454e83550d76418c41a88511522200c04a826f0dcd006e0038d71064d005e00a800f15da3fd40018007073e1cbc1758015001e000400b801b152a0bc41aa86bb005209bc0b84029801e025414e8a90802f3fd42c48003000e1cbc01f839f074a00542a580010b2e00442d881c1036e00a4015844900860f84023804f0d9600b400b83550d76379a016c0950102262c1c5804b01aa388c2b7402b9fea00a400881c1001e00ac365802d132636141aa8de6805b00440e0800f00da00b404a801706aa1aec14e8dfb09622aca00bc00f154e2b6435c8016805b003c01683550d7637ec25f84b1161100b65698ad715b212fc0a14029801e09aa00ac0150002000c003839f15c208547fa808f0b3e009c175822d1ae2021200ac003000e000403683a5073e1cbc1758029002a2c144f48b77193e07546c580c509723e8465087710eae048407383bd0d0e38aa00ac06d002a2b444cc8b010d76418c41a84b910aa214455687d91006025457f853d0efd005639782eb005a00242c38015036606dc1d586db00ad005639782eb005a00242c3854b107a014c81c8c090b1a16740dd814d0072279c00a81030cd218bc6fe402d805a279c4e582bb20c5014e00e854b0b2e161c41e803309b210ac041842f20223d7c85c816d01f606bc39282b0805b14cc0168b4301e2058c0f7402d843a340c6094029800e313c0038ae10b12000c003872f007e0e7c1d2854b0002165c01481b7005a21d44e58e6913b620f4027802a805b00040db85b10b12001c39782eb0b2e00b404a808d010610d40068c170d96002473488ff171e012c177805319ae158a029cb43182a12c40768cd91a720bcc2b7402d800206dc2d885850b12001c39782eb0a96165c016844900860f841f38047009e305c0048e69182218bc25f8e12809f139420385990bc61b6c41b804a805b01b40158c17001239a460a8b43182212c40ea8052805706dc2cb84e5080e3d7c2ea86db203a033a014c9d305d62d542c4854b00da0bac3f48e650b661274014883d09ca00742c2859703aa00ac608894f192e1aec076813503d6053420385cd0baa176c36d81f9106e0aa2015c5890a9601b417587e91cca16cc24e8029189218bc29e81d50b2a16140768d071d321f443e985110a2e062c0c68e0f0f9e232c235827b06420f7c05284450cfe030c47e8df880530024299802916862dcc5b788270c5e17ec3fc4029801214cc60b81d51a06096460a8c11029a03b4317809d1d320d4c0c181ca800700a400182b48053000c00cc007189d004e003872e8007001c000872f000602447fa804f1ae2004c007845b003200b432e8a9c802735c40278ff50122004c0e281310afa1ae401580bb0c860a1a009c01316e1000e0018397058a001c39d80038002000c007805500ce00a40348af515f219a432e86b90e162bcc4288095100638fc555406980d201ac04a806e805306441058587005101be183800f18c2276c0928ab480d709fc0078c6113b62c2c17882dc80d3003c35c816510aa21443fd88030f9238fc0a6810f06ce2aa2033c1910416003c2a5800100da162473285b3093a00a41648adf001e05944288ebd15c501560018055055d015e2cb8f5f025210a414a405580aa000e003800315c101360038ae08007001c001820b009a00ac20c8008809b064410580070b1200ac0148008805730d43eb814d021e0d4c0b04003800e000c02680090b0e054c015404d8d7200ae4e9804d0a1e274c0628c468007001c000858902a600ac0db8003001203247af83e713a6))) (q (q (ReplayFast.packedGroup 6 0xf625d821e8077008401bc0250022151c29c803713be14e47f088151a42200c4098239004a151c01b85790006005462d862f09760e1401cc14d1e5500d62a38539006d00561e890b904a1004601c8035002a27442e1881508e234844098239004a162c2bc803b002230da01dc5c31022396475980e7030e20542388813047214e4012800d09a205347b284f7034900e600a8a44806b001c5a980158a72009401c8fe11026205411c8d2108e2005401a803b18b62024006403b8b1615e4008c0110ed100d65298015807214e47f088111cb2204c17b82390f62075c229802509da1bdc7bc8f991cba005401a86b500763acc0a7864f06f60bfc3d3874f1b7d00ee01a86f710260bdc11c88110f62075c327805106f500e6003803916c1004625d862f007614e400840398a7200942c580070006170c7cc839d1cba005440a8a0d168a3484238852e806f3c7c21380148067096c17e4025800a00943da8032804b00e4001802517ed00ce00280030302001c5a0402f8b9e070a014ca530f223012012c005000600cc7bd902f180900865a9800787fe00940df8007203e0084014802f000a246410481911162159483482e6805f058c74884c113a100a60128007203e000c5fb40258042001c1048191037e0ee4101802506ca12441b4835301ce22c40ed856d0aca15e429c8029000a402c834802f01a613047cc8811128210143f38105165a0c34636402f9362277c31886bb08b100a619b81fc804b001c1048191037e0ee410188b10aca15e40018491006600142a380b321723cec1e24023980e3e6463d4021a0ce001e01180250006001c010859f001e00ba012c00f000e291a011c025000f001c2738023165200a2011c003006e001e01480230052000c00382fd10260bdc5fb8c05204e2ff2016c2fd17ee00b46024039800600de1ca8bc0805b0e74016402980520e545114029948a00a47cc8a528067058c189402f864a11f40c180771869001e60282fd102608e40178bf7073a001a017c2fd005b20542388d21102608e45fb8bfb000e3974730858b0a5d00ae1c487828053000c519402580060802011c32516523102010d10d1e0d006e00180268033098c2ac40178516010407b40138456004a00ac8691309000e00180010e59001e03c81d701bd000e00180010e65000e1cc800317b60844003839900022f641cc8393179a1bdc2c28e5d0f72006c0a980050aca162c4588310800f07542ca858507320d941c980170426001c29c80150b86171422781c71022204c40a863f1f0a01b411c82f71a42334c0f6845d179a238c5e882491cba3d1425d84230d6a1adc052807e802f07542c283990726001c00a85c3102608e40f68bcd0f72397400286b30d06337200ac14d02ea1da40be80048007084400183991445000e001839917b600841cc8393000200541cc83930536001400c88eb11d22cd4106801680330e6414d800505fa20542388d21102608e42c286f71cba39847bc801b017a0f6400c8669167203242c5852f166d00564798be311ea2cec388820d1f62005400240218006061c0ea839917b616141c980070a760bf4758881301ce08e40f680bd07b204dc0998bcd05fa205423881870a7601b40d4849d03aa204c11c80df000a1da469082f71d0a0a241cc83611716024c5e886690a5e162c5e9401f81fe042c2938202803739d44224019876e26bc15b82e6802f3ec400ac51f08bd004e0cc88de80070e641c9800100062f6c0098a2f144a25ec29c827c8027000400982fd10260bdc10e90271371004e4e081f117c5000e1cc800317b616141cc83930002004c5178a2512f621fc2c784c10b8614e40eb86f70f72397414488111026205400286b70d6a198433182391a4203242c58f79144e02f405f862f1dd20f9c20e850d00fe1f3a009c3990726000400989c11372170c72e87b91026205400282391a4211c4064858b1cc214bc4dd40138732001c708881505360014064858b17a2002625f8075100634842388008802314bc0d085b9046d002e4228e5d097a01d440a8d2108e202a2004c0a900b5001e1cc800117b1000e1cc8bd2800300240078aed001200441af80170026003c0058003000e000400a839f007e0b1c1078291077e077c7e2801d06da065448880f3025a03dc7e38033011218fc55786cb05921ae46ff4015802e0064476801480330044004835f002e004c0078001002a006c00f8adf00320b2200fc20f0042000200cc6f7001e006401780931d4d006e107835f001e174c73282c915be006600786f7005e18bc57140178012003c4ca80170012004415a835f000617ac19383010f8203a40ad401780120ad419e8009001e2654004801106be003c17885eb06461f042298d2108e200f4166832a802b0024007800b152d004600182bd001300640038ae1000e002c0018009074a0e7c397801100ca0c5408840118e5e284418a80648013001c39d801b00220054003872f0016000400b820f003e0024010c5430b0e20f46bd84a1069a099c170401f800e007c00d401784ba2d945b88017204e002442a88510ee6200c730814d0252436c04986b31eb22c9200dc011002a001c397800b000600045088a69041e0a445358217112216140eb884f09be00242a18587107a0b9a008c015000e1cbc005811700220054003801b0ba6) (ReplayFast.packedGroup 5 0xb9c00880170e52035c3428089010e194400984d68033000c000800900862baa004c395000200240108395000600ba009c3b9002a08340028395000600041eb801f003a004c011828101b218fc00c8b95175a2adc5108028804708a401a401387720054106801f003a0e541eb800900260a0406c863f0072006601d819c802708a450f81991159001600a80ad0426000c01f800107ae00641db8005011e1bac39486870d0a135c78d8e52800b005400c906700020e5400180ad005624f41db8213007e0f5c31f8033005a008c0a68045000a151c0b6817306c600c407a80410246004a011c1c71e4201ec39486871ff60a0c26b8dd91baa09c46f04019802a02b41098003007e0f5c06d83b70032023c13b86eb04a5006600a82b3003a0edc83380ad0426000c01f839500020f5c31f80330032053402280050a8e162c05c816d00460d8c018819904563f22022c395000200ac57587d7187d00ae1ca8003001200ac017401981b6000c0e38f2100f61ca47fd819900320ae436682e3025a11da020c10104f100be0048acc80572bb456f8ae30aee00aa011c5470d9a3f948448d86802b000c0178015004500be0178aec804700bc0118aec806f0024576402f8002000c01780370082300c0bd8a508087300c04f8a50808300bc01b839513ba010460185470b0a1aec0218c59187e087425f87830ae6318c42a8851029a1f64401821e808730fc10e839d18c501060028e69180500ee0228198807300245544037872a002201aca1f002500ce0b58009019500be1ca8aeb15be2bb47cc8399159900b61ab8c0280531aec38a845880470e540048c76802b1cac00a402195be11fc57640158b3e009a008c01d020200ba004c01503ae0044004802118ca115c4ef4021802200540018021042615e42e18813047230141c28bdb029a02b42758405174e18fc1ab83d71b2100862bc85c3102608e4014401598820046008800300123e6425a8bfc8023000c0048c3917ee002e42287e1102500260048c410012002c0ea8003002200945fb8033148a151c2e186bb1026205417288031a420534260800d043e30da004c0250012151c00a800b002215e4010800d029a0e1411c881301a5008608985c3102a316c1ee88031a4218bc01c848c8013000c0108015001600440128009064a294a004c58b1486061c0048909183e03b41ed40218016000c1998022802b009401a8f99000600940168a32801700840038b61001600d4012400b80060044012858b000e0e747cc8b4500162832004c0d300122052008c03b006e00444e885391fc220546908803102608e40128547000600543b48c37029a)) (q (ReplayFast.packedGroup 2 0x2c007800880172f64003cabf000e2ccc29c8abf001e2f3c01280031fc2204c40a8239100634845e083ed1446151c5ed879b109205340058bd3001a00f45e840098e562f3a002c009000a000400d8aea800b00140008c77000a0e5401b4005800a000c01f8001002a0edc00c820d1f6226bc06680fd0a52) (ReplayFast.packedGroup 0 0x43998005157e000c0038027157e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28408 : (runProg 6 (evenMask 217) (s28408,get4 s28408 0) p28408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h78 h87 h88 h91 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,(R Z4912 u78 78),Z774,Z774⟩,⟨Z1779,(R (R Z5592 u27 27) u91 91),Z1779,Z1779⟩,⟨(R u113 Z2552 113),Z7763,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z175,(R Z4064 u22 22),Z175,Z175⟩,⟨Z1004,Z5030,Z1004,Z1004⟩,⟨Z2000,Z5710,Z2000,Z2000⟩,(R u56 Z2795 56)⟩,⟨⟨(R u87 Z336 87),Z4431,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1279,(R Z5149 u78 78),Z1279,Z1279⟩,⟨Z2205,(R Z6819 u88 88),Z2205,Z2205⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z511 u78 78),Z4740,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 Z1495 94),(R Z5296 u126 126),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u45 Z2337 45),(R (R Z7340 u16 16) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4947,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1861,Z5624,Z1861,Z1861⟩,(R u113 Z2614 113)⟩,⟨⟨(R u1 Z195 1),Z4100,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,(R Z5067 u78 78),Z1042,Z1042⟩,⟨Z2051,(R Z5772 u126 126),Z2051,Z2051⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z375 u16 16),(R (R Z4476 u27 27) u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1317,(R (R Z5192 u78 78) u126 126),Z1317,Z1317⟩,⟨(R u107 Z2234 107),(R Z6926 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3239 128)⟩,⟨⟨Z579,(R (R Z4766 u78 78) u126 126),Z579,Z579⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u126 126),(R (R Z5355 u27 27) u91 91),(R (R u94 (R Z1569 u78 78) 94) u126 126),(R (R u94 (R Z1569 u78 78) 94) u126 126)⟩,⟨(R Z2456 u64 64),(R Z7378 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,Z4986,Z921,Z921⟩,⟨Z1890,(R (R (R Z5661 u27 27) u91 91) u126 126),Z1890,Z1890⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z256,(R (R Z4184 u78 78) u126 126),Z256,Z256⟩,⟨(R u94 Z1130 94),(R (R Z5091 u22 22) u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u56 Z2069 56),(R Z5862 u126 126),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z2965⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4506 u27 27) u91 91) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1344 94),(R (R Z5235 u27 27) u91 91),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7184 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3323⟩,⟨⟨Z608,(R Z4808 u22 22),Z608,Z608⟩,⟨(R u87 Z1618 87),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2497 49),(R Z7428 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z986 u91 91),Z5007,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1970,(R (R Z5681 u27 27) u91 91),Z1970,Z1970⟩,Z2734⟩,⟨⟨(R Z297 u78 78),(R Z4319 u22 22),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1194 87),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6758,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u60 Z3061 60)⟩,⟨⟨Z477,(R Z4616 u126 126),Z477,Z477⟩,⟨(R u60 Z1433 60),(R (R (R Z5256 u27 27) u91 91) u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2315 109),Z7285,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3432⟩,⟨⟨(R u109 Z663 109),(R (R Z4848 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5457 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7646 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z809,(R Z4920 u78 78),Z809,Z809⟩,⟨Z1784,Z5598,Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z7838,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z180,(R (R Z4074 u27 27) u91 91),Z180,Z180⟩,⟨Z1008,Z5042,Z1008,Z1008⟩,⟨Z2020,(R Z5723 u126 126),Z2020,Z2020⟩,(R Z2834 u120 120)⟩,⟨⟨(R u87 Z343 87),Z4442,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1299,(R Z5158 u78 78),Z1299,Z1299⟩,⟨(R u43 Z2213 43),Z6842,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u43 Z521 43),Z4744,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u94 Z1499 94),(R Z5312 u126 126),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u109 Z2357 109),(R Z7348 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4958 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,Z5632,Z1867,Z1867⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u1 Z207 1),Z4120,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5076 u27 27) u78 78) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u56 Z2055 56),(R Z5794 u126 126),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u113 Z2921 113)⟩,⟨⟨Z383,(R (R Z4480 u27 27) u91 91),Z383,Z383⟩,⟨Z1327,Z5200,Z1327,Z1327⟩,⟨(R u107 Z2240 107),(R Z6972 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3263⟩,⟨⟨(R Z590 u16 16),(R (R Z4772 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1575,(R (R Z5362 u27 27) u91 91),Z1575,Z1575⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7384 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z925,(R (R Z4993 u27 27) u91 91),Z925,Z925⟩,⟨(R u109 Z1918 109),(R (R Z5665 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z270 u22 22),(R (R Z4208 u27 27) u91 91),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1140,(R (R (R Z5100 u22 22) u78 78) u126 126),Z1140,Z1140⟩,⟨Z2080,(R Z6038 u16 16),Z2080,Z2080⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z449 65),Z4516,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1350 94),Z5240,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u107 Z2273 107),Z7192,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3337⟩,⟨⟨Z613,Z4827,Z613,Z613⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5436 u22 22),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),Z7447,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,Z5013,Z992,Z992⟩,⟨Z1981,(R (R Z5687 u27 27) u91 91),Z1981,Z1981⟩,(R u56 Z2748 56)⟩,⟨⟨Z305,(R Z4326 u22 22),Z305,Z305⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5132 u27 27) u78 78) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6774 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z484,Z4656,Z484,Z484⟩,⟨Z1456,Z5260,Z1456,Z1456⟩,⟨(R u109 Z2325 109),(R Z7302 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3437⟩,⟨⟨(R Z693 u16 16),(R Z4866 u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1742,(R Z5473 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R Z7673 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z813,Z4927,Z813,Z813⟩,⟨(R u107 Z1819 107),Z5608,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2576 49)⟩,⟨⟨Z185,Z4082,Z185,Z185⟩,⟨Z1019,(R Z5057 u78 78),Z1019,Z1019⟩,⟨Z2041,Z5742,Z2041,Z2041⟩,(R u56 Z2847 56)⟩,⟨⟨Z348,(R Z4462 u126 126),Z348,Z348⟩,⟨Z1305,(R Z5166 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2218 43),Z6863,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u107 Z545 107),(R (R Z4753 u22 22) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1518,Z5343,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7357 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,(R Z4965 u22 22),Z883,Z883⟩,⟨Z1877,Z5642,Z1877,Z1877⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u65 Z227 65),(R Z4138 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,(R Z5080 u78 78),Z1076,Z1076⟩,⟨(R u56 Z2059 56),(R Z5805 u126 126),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u113 Z2937 113)⟩,⟨⟨Z397,(R (R Z4488 u27 27) u91 91),Z397,Z397⟩,⟨Z1335,(R Z5209 u22 22),Z1335,Z1335⟩,⟨(R u43 Z2244 43),(R Z7058 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z594,(R (R Z4787 u27 27) u91 91),Z594,Z594⟩,⟨Z1601,Z5374,Z1601,Z1601⟩,⟨(R u128 Z2481 128),(R Z7390 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,(R (R Z4997 u27 27) u91 91),Z932,Z932⟩,⟨Z1939,(R (R Z5671 u27 27) u91 91),Z1939,Z1939⟩,(R u49 Z2700 49)⟩,⟨⟨Z276,Z4222,Z276,Z276⟩,⟨(R u87 Z1186 87),(R Z5117 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2088,(R Z6265 u16 16),Z2088,Z2088⟩,Z2999⟩,⟨⟨Z465,Z4555,Z465,Z465⟩,⟨Z1357,Z5246,Z1357,Z1357⟩,⟨(R u45 Z2300 45),Z7238,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3392⟩,⟨⟨Z617,(R (R Z4838 u27 27) u91 91),Z617,Z617⟩,⟨(R u94 Z1652 94),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2510 113),(R Z7502 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3652⟩⟩,⟨⟨⟨Z152,(R (R Z4004 u27 27) u91 91),Z152,Z152⟩,⟨Z996,(R Z5019 u126 126),Z996,Z996⟩,⟨Z1989,(R (R Z5693 u27 27) u91 91),Z1989,Z1989⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z318,(R Z4348 u22 22),Z318,Z318⟩,⟨(R u56 Z1221 56),(R Z5138 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2176,(R Z6781 u88 88),Z2176,Z2176⟩,(R u45 Z3108 45)⟩,⟨⟨Z499,Z4689,Z499,Z499⟩,⟨(R Z1465 u124 124),Z5269,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2329,(R Z7322 u16 16),Z2329,Z2329⟩,Z3455⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4876,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1756,(R Z5493 u22 22),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z7742,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z823,(R (R Z4940 u27 27) u91 91),Z823,Z823⟩,⟨Z1850,(R Z5615 u126 126),Z1850,Z1850⟩,(R u113 Z2603 113)⟩,⟨⟨Z190,Z4086,Z190,Z190⟩,⟨(R Z1036 u88 88),(R Z5062 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2047,(R Z5759 u126 126),Z2047,Z2047⟩,(R u56 Z2856 56)⟩,⟨⟨Z359,(R (R Z4470 u27 27) u91 91),Z359,Z359⟩,⟨Z1310,(R (R Z5176 u78 78) u126 126),Z1310,Z1310⟩,⟨(R u43 Z2225 43),Z6872,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z559 u91 91),(R Z4758 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u94 Z1556 94),Z5351,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7372 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z906 u22 22),Z4982,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1886,(R (R Z5655 u27 27) u91 91),Z1886,Z1886⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u65 Z239 65),(R Z4156 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1126 94),(R (R Z5086 u78 78) u126 126),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u56 Z2065 56),(R Z5837 u126 126),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z404 u88 88),(R (R Z4492 u27 27) u91 91),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u94 Z1339 94),(R Z5214 u22 22),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7161,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3319⟩,⟨⟨Z603,(R Z4802 u22 22),Z603,Z603⟩,⟨Z1608,Z5397,Z1608,Z1608⟩,⟨(R u49 Z2492 49),(R Z7399 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z5003,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1962,(R (R Z5675 u27 27) u91 91),Z1962,Z1962⟩,(R u113 Z2719 113)⟩,⟨⟨Z286,(R (R Z4266 u27 27) u91 91),Z286,Z286⟩,⟨(R u87 Z1190 87),(R Z5121 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2098 u120 120),Z6666,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u43 Z3011 43)⟩,⟨⟨Z472,(R Z4584 u126 126),Z472,Z472⟩,⟨(R u60 Z1429 60),(R (R Z5250 u27 27) u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2309 45),Z7270,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3399⟩,⟨⟨(R u45 Z634 45),(R (R Z4842 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u113 Z2514 113),Z7552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3658⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,⟨Z1000,Z5024,Z1000,Z1000⟩,⟨Z1993,(R (R Z5701 u27 27) u91 91),Z1993,Z1993⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u87 Z332 87),(R (R Z4422 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1261,(R Z5142 u78 78),Z1261,Z1261⟩,⟨Z2201,Z6796,Z2201,Z2201⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z506 u78 78),(R Z4733 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1490 u30 30),Z5278,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2333 45),(R (R Z7333 u16 16) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3462⟩,⟨⟨(R Z748 u16 16),(R (R Z4906 u22 22) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,(R (R Z5588 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z7755,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z775,(R Z4914 u78 78),Z775,Z775⟩,⟨Z1780,(R (R Z5593 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u113 Z2553 113),Z7764,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z176,Z4069,Z176,Z176⟩,⟨Z1005,(R Z5034 u126 126),Z1005,Z1005⟩,⟨Z2012,Z5711,Z2012,Z2012⟩,(R u87 Z2828 87)⟩,⟨⟨(R u87 Z340 87),Z4432,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1280 u27 27),(R Z5151 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2206,(R Z6823 u88 88),Z2206,Z2206⟩,(R u109 Z3151 109)⟩,⟨⟨Z512,Z4741,Z512,Z512⟩,⟨(R u94 Z1496 94),(R Z5301 u126 126),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2338 45),(R (R Z7341 u16 16) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3769,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4954 u22 22) u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,Z5625,Z1862,Z1862⟩,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z200 1),(R Z4114 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1062,(R (R Z5071 u78 78) u126 126),Z1062,Z1062⟩,⟨(R u56 Z2052 56),(R Z5777 u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R Z377 u16 16),(R (R Z4477 u27 27) u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1321,(R (R Z5196 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u107 Z2237 107),(R Z6928 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z586 u16 16),(R Z4767 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R Z5357 u27 27) u91 91),(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨(R Z2457 u16 16),(R Z7379 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,(R Z4989 u126 126),Z922,Z922⟩,⟨(R u45 Z1892 45),(R (R Z5662 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2681⟩,⟨⟨Z258,(R Z4188 u78 78),Z258,Z258⟩,⟨Z1131,(R (R Z5094 u22 22) u78 78),Z1131,Z1131⟩,⟨Z2076,Z6006,Z2076,Z2076⟩,Z2982⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4508 u27 27) u91 91) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1345 94),Z5237,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u107 Z2269 107),(R Z7185 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3325⟩,⟨⟨Z609,(R (R Z4811 u22 22) u126 126),Z609,Z609⟩,⟨Z1625,(R Z5432 u22 22),Z1625,Z1625⟩,⟨(R u49 Z2499 49),(R Z7429 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R Z5010 u126 126),Z989,Z989⟩,⟨Z1975,(R (R Z5682 u27 27) u91 91),Z1975,Z1975⟩,(R u56 Z2736 56)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4321 u22 22) u27 27) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6767 u16 16) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u60 Z3067 60)⟩,⟨⟨Z478,Z4628,Z478,Z478⟩,⟨(R Z1434 u27 27),(R (R Z5257 u27 27) u91 91),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u109 Z2316 109),Z7288,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3433⟩,⟨⟨(R u109 Z664 109),Z4849,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5459 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7647 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z810,(R Z4922 u22 22),Z810,Z810⟩,⟨(R u43 Z1789 43),Z5600,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2557 113)⟩,⟨⟨Z181,(R (R Z4075 u27 27) u91 91),Z181,Z181⟩,⟨Z1009,(R Z5045 u126 126),Z1009,Z1009⟩,⟨Z2021,(R Z5730 u126 126),Z2021,Z2021⟩,(R u56 Z2841 56)⟩,⟨⟨Z344,Z4446,Z344,Z344⟩,⟨(R Z1301 u91 91),(R Z5159 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2214 43),Z6843,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u43 Z525 43),Z4745,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u94 Z1500 94),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u109 Z2360 109),(R Z7349 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4959 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,(R Z5636 u126 126),Z1870,Z1870⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨(R u65 Z221 65),(R Z4124 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1067 u22 22),(R Z5077 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2056,Z5796,Z2056,Z2056⟩,(R u113 Z2924 113)⟩,⟨⟨Z384,(R (R Z4482 u27 27) u91 91),Z384,Z384⟩,⟨(R Z1330 u30 30),Z5202,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2241 107),Z6995,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z591 u16 16),Z4774,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1576,Z5363,Z1576,Z1576⟩,⟨(R u128 Z2475 128),(R Z7386 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R (R Z4994 u27 27) u91 91),Z926,Z926⟩,⟨(R u109 Z1924 109),(R (R Z5666 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2693 49)⟩,⟨⟨(R Z271 u22 22),Z4212,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u94 Z1141 94),(R (R Z5101 u22 22) u78 78),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2082,Z6085,Z2082,Z2082⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z455,Z4536,Z455,Z455⟩,⟨(R u94 Z1351 94),Z5241,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u107 Z2275 107),Z7200,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3372⟩,⟨⟨Z614,Z4828,Z614,Z614⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5442 u22 22),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),Z7448,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨Z139,(R (R Z4001 u27 27) u91 91),Z139,Z139⟩,⟨Z993,Z5014,Z993,Z993⟩,⟨Z1982,(R (R Z5688 u27 27) u91 91),Z1982,Z1982⟩,Z2770⟩,⟨⟨Z307,(R Z4328 u22 22),Z307,Z307⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5133 u27 27) u78 78) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z488,Z4674,Z488,Z488⟩,⟨(R (R Z1461 u91 91) u124 124),Z5262,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2326 109),(R Z7303 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3451⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4868,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1743,(R Z5487 u22 22),Z1743,Z1743⟩,⟨(R u49 Z2525 49),(R Z7676 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z820,Z4928,Z820,Z820⟩,⟨(R u107 Z1828 107),Z5609,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2579 49)⟩,⟨⟨Z186,Z4083,Z186,Z186⟩,⟨Z1024,(R (R Z5058 u22 22) u78 78),Z1024,Z1024⟩,⟨Z2043,(R Z5752 u126 126),Z2043,Z2043⟩,(R u56 Z2850 56)⟩,⟨⟨Z353,(R Z4464 u126 126),Z353,Z353⟩,⟨(R Z1306 u91 91),(R (R Z5170 u78 78) u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2222 43),Z6869,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u107 Z547 107),(R Z4755 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u94 Z1546 94),Z5345,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7358 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z898,(R (R Z4979 u27 27) u91 91),Z898,Z898⟩,⟨Z1879,(R Z5652 u126 126),Z1879,Z1879⟩,(R u56 Z2647 56)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1082 87),(R Z5081 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u56 Z2061 56),Z5806,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2946⟩,⟨⟨(R Z400 u88 88),(R (R Z4489 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1336,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1336,Z1336⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7063 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z596,Z4789,Z596,Z596⟩,⟨Z1602,(R Z5380 u126 126),Z1602,Z1602⟩,⟨Z2483,(R Z7392 u16 16),Z2483,Z2483⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z933,(R (R (R Z5000 u27 27) u91 91) u126 126),Z933,Z933⟩,⟨Z1943,(R (R Z5672 u27 27) u91 91),Z1943,Z1943⟩,(R u113 Z2708 113)⟩,⟨⟨Z277,Z4229,Z277,Z277⟩,⟨(R u87 Z1187 87),(R Z5118 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2090,(R Z6273 u16 16),Z2090,Z2090⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z466,Z4558,Z466,Z466⟩,⟨Z1413,(R (R Z5247 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z7246,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3393⟩,⟨⟨Z618,(R (R Z4839 u27 27) u91 91),Z618,Z618⟩,⟨(R u128 (R u94 Z1655 94) 128),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u113 Z2511 113),(R Z7507 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3653⟩⟩,⟨⟨⟨Z158,Z4010,Z158,Z158⟩,⟨Z997,Z5021,Z997,Z997⟩,⟨Z1990,(R (R (R Z5696 u27 27) u91 91) u126 126),Z1990,Z1990⟩,(R Z2783 u120 120)⟩,⟨⟨Z328,(R Z4350 u22 22),Z328,Z328⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5139 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2177,Z6787,Z2177,Z2177⟩,(R u45 Z3111 45)⟩,⟨⟨Z500,Z4691,Z500,Z500⟩,⟨Z1466,Z5270,Z1466,Z1466⟩,⟨(R u45 Z2330 45),(R Z7324 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3456⟩,⟨⟨Z724,(R Z4903 u126 126),Z724,Z724⟩,⟨Z1768,(R Z5498 u22 22),Z1768,Z1768⟩,⟨(R u49 Z2529 49),Z7744,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z824 u78 78),Z4941,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1853,Z5617,Z1853,Z1853⟩,(R u113 Z2604 113)⟩,⟨⟨Z191,Z4087,Z191,Z191⟩,⟨(R Z1037 u88 88),(R Z5064 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2048,Z5761,Z2048,Z2048⟩,(R u56 Z2859 56)⟩,⟨⟨Z365,(R (R Z4471 u27 27) u91 91),Z365,Z365⟩,⟨Z1311,(R Z5177 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2228 107),Z6874,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z565,(R Z4759 u78 78),Z565,Z565⟩,⟨(R u94 (R Z1566 u78 78) 94),(R (R Z5352 u27 27) u91 91),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7373 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,Z4983,Z907,Z907⟩,⟨Z1887,(R (R Z5656 u27 27) u91 91),Z1887,Z1887⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z244,(R Z4160 u78 78),Z244,Z244⟩,⟨Z1127,(R Z5087 u78 78),Z1127,Z1127⟩,⟨(R u56 Z2066 56),Z5842,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z405 u88 88),(R (R Z4494 u27 27) u91 91),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u94 Z1340 94),(R Z5217 u22 22),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u43 Z2249 43),(R Z7178 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3320⟩,⟨⟨Z605,(R Z4804 u22 22),Z605,Z605⟩,⟨(R u87 Z1612 87),Z5403,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2493 49),Z7401,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z959 u23 23),Z5004,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1964,(R (R (R Z5678 u27 27) u91 91) u126 126),Z1964,Z1964⟩,(R u113 Z2720 113)⟩,⟨⟨Z289,Z4290,Z289,Z289⟩,⟨(R u87 Z1191 87),(R (R Z5125 u78 78) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2099 u120 120),Z6725,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 Z3037 107)⟩,⟨⟨Z474,Z4592,Z474,Z474⟩,⟨Z1430,(R (R Z5251 u27 27) u91 91),Z1430,Z1430⟩,⟨(R u45 Z2310 45),Z7276,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3412⟩,⟨⟨(R u109 Z657 109),(R (R Z4843 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 Z1670 128),(R (R (R (R Z5452 u22 22) u27 27) u91 91) u126 126),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2515 113),(R Z7568 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3665⟩⟩,⟨⟨⟨Z172,(R Z4044 u126 126),Z172,Z172⟩,⟨Z1001,(R Z5027 u126 126),Z1001,Z1001⟩,⟨Z1994,(R (R (R Z5707 u27 27) u91 91) u126 126),Z1994,Z1994⟩,Z2787⟩,⟨⟨Z333,(R (R Z4424 u27 27) u91 91),Z333,Z333⟩,⟨(R Z1275 u27 27),(R (R Z5146 u78 78) u126 126),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2202,Z6800,Z2202,Z2202⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z507 u78 78),(R Z4736 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1491 u30 30),Z5279,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2334 45),(R (R Z7335 u16 16) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3463⟩,⟨⟨Z750,(R Z4908 u78 78),Z750,Z750⟩,⟨Z1774,(R (R Z5589 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z7757,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,(R Z4915 u78 78),Z776,Z776⟩,⟨Z1781,(R (R (R Z5596 u27 27) u91 91) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z7833,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,Z4071,Z178,Z178⟩,⟨Z1006,Z5036,Z1006,Z1006⟩,⟨Z2017,(R Z5715 u126 126),Z2017,Z2017⟩,(R u87 Z2831 87)⟩,⟨⟨Z341,Z4438,Z341,Z341⟩,⟨Z1286,(R (R Z5155 u78 78) u126 126),Z1286,Z1286⟩,⟨(R u43 Z2210 43),(R Z6824 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u43 Z516 43),Z4742,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 Z1497 94),Z5302,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2339 45),(R Z7343 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4955 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R Z5630 u126 126),Z1863,Z1863⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z201 1),(R Z4116 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5072 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2053,Z5789,Z2053,Z2053⟩,Z2893⟩,⟨⟨(R Z378 u16 16),(R (R Z4478 u27 27) u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1322,Z5198,Z1322,Z1322⟩,⟨(R u107 Z2238 107),(R Z6929 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z587 u16 16),(R Z4769 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (R Z5358 u27 27) u91 91),(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (R u94 (R Z1571 u78 78) 94) u126 126)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7381 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,(R (R Z4991 u27 27) u91 91),Z923,Z923⟩,⟨(R u45 Z1904 45),(R (R Z5663 u27 27) u91 91),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u49 Z2682 49)⟩,⟨⟨Z262,Z4190,Z262,Z262⟩,⟨(R u94 Z1138 94),(R (R Z5095 u22 22) u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2077,Z6008,Z2077,Z2077⟩,Z2992⟩,⟨⟨(R u65 Z440 65),(R (R Z4512 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1346 94),Z5238,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u107 Z2270 107),(R Z7186 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3327⟩,⟨⟨Z610,(R Z4812 u22 22),Z610,Z610⟩,⟨Z1630,(R Z5433 u22 22),Z1630,Z1630⟩,⟨(R u49 Z2500 49),Z7434,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,Z5011,Z990,Z990⟩,⟨Z1976,(R (R (R Z5685 u27 27) u91 91) u126 126),Z1976,Z1976⟩,(R u56 Z2745 56)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4322 u22 22) u27 27) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5130 u27 27) u78 78) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z480,(R Z4644 u126 126),Z480,Z480⟩,⟨Z1451,Z5258,Z1451,Z1451⟩,⟨(R u109 Z2317 109),(R (R Z7295 u16 16) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3434⟩,⟨⟨(R Z665 u78 78),Z4859,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5462 u22 22) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7648 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,Z4924,Z811,Z811⟩,⟨(R u43 Z1792 43),Z5601,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2558 113)⟩,⟨⟨Z182,(R (R Z4076 u27 27) u91 91),Z182,Z182⟩,⟨Z1017,Z5046,Z1017,Z1017⟩,⟨Z2026,(R Z5736 u126 126),Z2026,Z2026⟩,(R u56 Z2844 56)⟩,⟨⟨(R u87 Z345 87),Z4448,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1302 u91 91),(R (R Z5163 u78 78) u126 126),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2216 43),Z6846,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u43 Z530 43),(R Z4751 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1506,(R (R Z5340 u27 27) u91 91),Z1506,Z1506⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7351 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4960 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,Z5637,Z1875,Z1875⟩,(R u56 Z2640 56)⟩,⟨⟨(R u65 Z225 65),(R Z4126 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1070 87),(R Z5078 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u56 Z2057 56),Z5797,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u113 Z2928 113)⟩,⟨⟨Z386,(R (R Z4484 u27 27) u91 91),Z386,Z386⟩,⟨(R Z1333 u30 30),Z5203,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2242,Z7022,Z2242,Z2242⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z592,(R Z4782 u126 126),Z592,Z592⟩,⟨Z1588,Z5368,Z1588,Z1588⟩,⟨(R u128 Z2477 128),(R Z7388 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z930,(R (R Z4995 u27 27) u91 91),Z930,Z930⟩,⟨(R u109 Z1925 109),(R (R Z5667 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z272 u22 22),Z4214,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1144 u88 88),(R (R (R Z5115 u27 27) u78 78) u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2084,(R Z6261 u16 16),Z2084,Z2084⟩,(R Z2996 u124 124)⟩,⟨⟨Z459,Z4553,Z459,Z459⟩,⟨(R u94 Z1352 94),Z5242,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u107 Z2277 107),Z7225,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3375⟩,⟨⟨Z615,Z4829,Z615,Z615⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5443 u22 22) u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z7451,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R (R Z4002 u27 27) u91 91),Z141,Z141⟩,⟨Z994,Z5015,Z994,Z994⟩,⟨Z1986,(R (R (R Z5691 u27 27) u91 91) u126 126),Z1986,Z1986⟩,Z2779⟩,⟨⟨Z309,(R Z4338 u22 22),Z309,Z309⟩,⟨(R u56 Z1219 56),(R (R (R (R Z5136 u27 27) u78 78) u91 91) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2155,(R Z6776 u16 16),Z2155,Z2155⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z489,Z4676,Z489,Z489⟩,⟨(R (R Z1462 u91 91) u124 124),Z5263,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2327 109),(R Z7305 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3452⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4869,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1754,(R Z5488 u22 22),Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R Z7678 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z821,Z4929,Z821,Z821⟩,⟨Z1833,Z5610,Z1833,Z1833⟩,(R u49 Z2588 49)⟩,⟨⟨Z187,Z4084,Z187,Z187⟩,⟨Z1030,(R Z5060 u78 78),Z1030,Z1030⟩,⟨Z2044,Z5753,Z2044,Z2044⟩,(R u56 Z2852 56)⟩,⟨⟨Z354,Z4468,Z354,Z354⟩,⟨Z1307,(R Z5171 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2223 43),Z6870,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3211⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 Z1547 94),Z5347,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7359 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z904 u22 22),Z4980,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1884,(R (R Z5653 u27 27) u91 91),Z1884,Z1884⟩,(R u60 Z2648 60)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1083 87),(R Z5082 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u56 Z2063 56),(R Z5816 u126 126),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z402 u88 88),(R (R Z4490 u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1337,(R Z5211 u22 22),Z1337,Z1337⟩,⟨(R u43 Z2246 43),Z7101,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3317⟩,⟨⟨Z597,Z4793,Z597,Z597⟩,⟨(R u87 Z1606 87),Z5382,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2490 49),(R Z7393 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3595⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨Z934,(R (R Z5001 u27 27) u91 91),Z934,Z934⟩,⟨Z1953,(R (R Z5673 u27 27) u91 91),Z1953,Z1953⟩,(R u113 Z2714 113)⟩,⟨⟨Z283,Z4231,Z283,Z283⟩,⟨(R u87 Z1188 87),(R Z5119 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2093,(R Z6277 u16 16),Z2093,Z2093⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z470,Z4572,Z470,Z470⟩,⟨(R u60 Z1426 60),(R (R Z5248 u27 27) u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z7251,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3394⟩,⟨⟨(R u45 Z622 45),(R (R Z4840 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u128 Z1658 128),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2512 113),Z7525,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3654⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,⟨Z998,Z5022,Z998,Z998⟩,⟨Z1991,(R (R Z5697 u27 27) u91 91),Z1991,Z1991⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u87 Z329 87),(R Z4352 u22 22),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1254,(R Z5140 u78 78),Z1254,Z1254⟩,⟨Z2178,Z6788,Z2178,Z2178⟩,(R u45 Z3113 45)⟩,⟨⟨Z501,Z4692,Z501,Z501⟩,⟨Z1477,Z5271,Z1477,Z1477⟩,⟨(R u45 Z2331 45),(R Z7330 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3458⟩,⟨⟨(R Z746 u16 16),(R Z4904 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1769,(R (R Z5508 u22 22) u126 126),Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z7748,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z826 u78 78),Z4942,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1858,Z5619,Z1858,Z1858⟩,(R u113 Z2605 113)⟩,⟨⟨Z192,Z4088,Z192,Z192⟩,⟨(R Z1040 u88 88),(R Z5065 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2049,Z5762,Z2049,Z2049⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z366,(R (R Z4472 u27 27) u91 91),Z366,Z366⟩,⟨Z1315,(R (R Z5181 u78 78) u126 126),Z1315,Z1315⟩,⟨(R u107 Z2229 107),(R (R Z6920 u16 16) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3237⟩,⟨⟨Z568,(R Z4760 u78 78),Z568,Z568⟩,⟨(R (R u94 Z1567 94) u126 126),(R (R Z5353 u27 27) u91 91),(R (R u94 Z1567 94) u126 126),(R (R u94 Z1567 94) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7375 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z908 u22 22),Z4984,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1888,(R (R Z5657 u27 27) u91 91),Z1888,Z1888⟩,(R Z2678 u124 124)⟩,⟨⟨Z247,(R Z4166 u78 78),Z247,Z247⟩,⟨Z1128,(R (R Z5089 u22 22) u78 78),Z1128,Z1128⟩,⟨Z2067,(R Z5855 u126 126),Z2067,Z2067⟩,(R u60 Z2960 60)⟩,⟨⟨Z406,(R (R Z4496 u27 27) u91 91),Z406,Z406⟩,⟨Z1342,(R (R Z5220 u22 22) u126 126),Z1342,Z1342⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7181 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3321⟩,⟨⟨Z606,(R Z4805 u22 22),Z606,Z606⟩,⟨(R u87 Z1613 87),Z5407,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2495 49),Z7406,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z968 87),Z5005,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1965,(R (R Z5679 u27 27) u91 91),Z1965,Z1965⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z294 u78 78),Z4292,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1192 87),(R Z5126 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2100 u120 120),Z6742,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3042 107)⟩,⟨⟨Z475,Z4600,Z475,Z475⟩,⟨(R u60 Z1431 60),(R (R Z5252 u27 27) u91 91),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2311 45),Z7278,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3415⟩,⟨⟨(R u109 Z659 109),(R (R Z4844 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z7591,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3671⟩⟩,⟨⟨⟨Z173,(R Z4052 u78 78),Z173,Z173⟩,⟨Z1002,Z5028,Z1002,Z1002⟩,⟨Z1995,Z5708,Z1995,Z1995⟩,(R u56 Z2790 56)⟩,⟨⟨(R u87 Z334 87),Z4429,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1276 u27 27),(R Z5147 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2203,Z6801,Z2203,Z2203⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z508 u78 78),Z4738,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u94 Z1493 94),Z5287,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2335 45),(R (R Z7338 u16 16) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3464⟩,⟨⟨Z772,(R (R (R Z4909 u27 27) u78 78) u91 91),Z772,Z772⟩,⟨Z1775,(R (R Z5590 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u113 Z2550 113),Z7759,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z808,(R (R Z4919 u78 78) u126 126),Z808,Z808⟩,⟨Z1782,(R (R Z5597 u27 27) u91 91),Z1782,Z1782⟩,⟨(R u113 Z2555 113),Z7835,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z179,(R (R Z4073 u27 27) u91 91),Z179,Z179⟩,⟨Z1007,(R Z5040 u126 126),Z1007,Z1007⟩,⟨Z2018,Z5718,Z2018,Z2018⟩,(R u87 Z2833 87)⟩,⟨⟨(R u87 Z342 87),Z4440,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1287,(R Z5157 u78 78),Z1287,Z1287⟩,⟨(R u43 Z2212 43),Z6833,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3163⟩,⟨⟨(R u43 Z519 43),Z4743,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1498 94),(R Z5305 u126 126),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u109 Z2356 109),(R Z7345 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4957 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,Z5631,Z1866,Z1866⟩,Z2628⟩,⟨⟨(R u1 Z206 1),Z4118,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5075 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2054,Z5791,Z2054,Z2054⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z379 u16 16),(R (R Z4479 u27 27) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1323,Z5199,Z1323,Z1323⟩,⟨(R u107 Z2239 107),(R Z6930 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z588 u16 16),Z4771,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,(R (R (R Z5361 u27 27) u91 91) u126 126),Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7383 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,(R (R Z4992 u27 27) u91 91),Z924,Z924⟩,⟨Z1913,(R (R Z5664 u27 27) u91 91),Z1913,Z1913⟩,(R u49 Z2687 49)⟩,⟨⟨Z265,(R (R Z4206 u27 27) u91 91),Z265,Z265⟩,⟨(R u94 Z1139 94),(R (R Z5096 u22 22) u78 78),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2079,(R Z6037 u16 16),Z2079,Z2079⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z446 65),Z4514,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,Z5239,Z1349,Z1349⟩,⟨(R u107 Z2272 107),Z7191,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3328⟩,⟨⟨Z612,(R (R Z4826 u27 27) u91 91),Z612,Z612⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5435 u22 22),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2505 49),Z7442,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3976,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,Z5012,Z991,Z991⟩,⟨Z1979,(R (R Z5686 u27 27) u91 91),Z1979,Z1979⟩,(R u56 Z2746 56)⟩,⟨⟨Z300,(R (R (R Z4324 u22 22) u27 27) u91 91),Z300,Z300⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5131 u27 27) u78 78) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z483,Z4648,Z483,Z483⟩,⟨Z1453,Z5259,Z1453,Z1453⟩,⟨(R u109 Z2324 109),(R Z7297 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3436⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4860,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1731,(R Z5463 u22 22),Z1731,Z1731⟩,⟨Z2522,(R Z7650 u88 88),Z2522,Z2522⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z812,(R (R Z4925 u27 27) u91 91),Z812,Z812⟩,⟨(R u107 Z1815 107),(R Z5606 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2575⟩,⟨⟨Z184,Z4081,Z184,Z184⟩,⟨Z1018,(R Z5056 u126 126),Z1018,Z1018⟩,⟨Z2038,Z5738,Z2038,Z2038⟩,(R u56 Z2846 56)⟩,⟨⟨(R u87 Z346 87),Z4450,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1304 u91 91),(R Z5164 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2217 43),Z6857,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u107 Z542 107),(R Z4752 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1507,Z5342,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7354 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4961 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,Z5638,Z1876,Z1876⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R u65 Z226 65),(R Z4137 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1071 87),(R Z5079 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2058,(R Z5800 u126 126),Z2058,Z2058⟩,(R u113 Z2934 113)⟩,⟨⟨Z390,(R (R Z4486 u27 27) u91 91),Z390,Z390⟩,⟨(R u94 Z1334 94),(R Z5206 u126 126),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u43 Z2243 43),Z7023,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z593,(R Z4784 u22 22),Z593,Z593⟩,⟨(R (R Z1593 u23 23) u27 27),Z5373,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u128 Z2480 128),(R Z7389 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z931,(R (R Z4996 u27 27) u91 91),Z931,Z931⟩,⟨(R u109 Z1931 109),(R (R (R Z5670 u27 27) u91 91) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2699 49)⟩,⟨⟨(R Z273 u22 22),Z4218,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1185 87),(R Z5116 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2086,(R Z6262 u16 16),Z2086,Z2086⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z460,Z4554,Z460,Z460⟩,⟨Z1353,(R Z5245 u126 126),Z1353,Z1353⟩,⟨(R u45 Z2299 45),(R Z7236 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3378⟩,⟨⟨Z616,Z4837,Z616,Z616⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z5444 u22 22) u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z7479,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3641⟩⟩,⟨⟨⟨Z146,(R (R Z4003 u27 27) u91 91),Z146,Z146⟩,⟨Z995,Z5016,Z995,Z995⟩,⟨Z1988,(R (R Z5692 u27 27) u91 91),Z1988,Z1988⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z315,(R Z4340 u22 22),Z315,Z315⟩,⟨(R u56 Z1220 56),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2175,Z6779,Z2175,Z2175⟩,Z3105⟩,⟨⟨Z495,(R Z4688 u126 126),Z495,Z495⟩,⟨(R (R Z1463 u91 91) u124 124),Z5268,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2328 109),(R (R Z7320 u16 16) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3454⟩,⟨⟨(R Z696 u30 30),Z4870,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1755,(R (R Z5492 u22 22) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z7695,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z822,(R Z4935 u126 126),Z822,Z822⟩,⟨Z1837,Z5611,Z1837,Z1837⟩,(R u113 Z2602 113)⟩,⟨⟨Z189,Z4085,Z189,Z189⟩,⟨Z1035,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1035,Z1035⟩,⟨Z2046,Z5754,Z2046,Z2046⟩,(R u56 Z2853 56)⟩,⟨⟨Z356,(R (R Z4469 u27 27) u91 91),Z356,Z356⟩,⟨Z1309,(R Z5172 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2224 43),Z6871,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u107 Z556 107),(R Z4757 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 Z1550 94),(R Z5350 u126 126),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7360 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z905 u22 22),Z4981,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1885,(R (R Z5654 u27 27) u91 91),Z1885,Z1885⟩,Z2670⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1093,(R Z5083 u78 78),Z1093,Z1093⟩,⟨Z2064,Z5818,Z2064,Z2064⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z403 u88 88),(R (R Z4491 u27 27) u91 91),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u94 Z1338 94),(R Z5213 u22 22),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u43 Z2247 43),Z7158,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3318⟩,⟨⟨Z602,(R (R (R Z4801 u22 22) u27 27) u91 91),Z602,Z602⟩,⟨(R u87 Z1607 87),Z5384,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2491 49),(R Z7395 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3596⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R (R Z957 u23 23) u27 27),Z5002,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1956,(R (R Z5674 u27 27) u91 91),Z1956,Z1956⟩,(R u113 Z2718 113)⟩,⟨⟨Z285,Z4232,Z285,Z285⟩,⟨(R u87 Z1189 87),(R Z5120 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2096 u120 120),(R Z6486 u88 88),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z471,(R Z4582 u126 126),Z471,Z471⟩,⟨(R u60 Z1428 60),(R (R Z5249 u27 27) u91 91),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2307 45),Z7255,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3395⟩,⟨⟨(R u45 Z628 45),(R (R Z4841 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u128 (R u94 Z1664 94) 128),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u113 Z2513 113),Z7526,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩⟩,⟨⟨⟨Z160,Z4016,Z160,Z160⟩,⟨Z999,Z5023,Z999,Z999⟩,⟨Z1992,(R (R (R Z5700 u27 27) u91 91) u126 126),Z1992,Z1992⟩,(R Z2785 u126 126)⟩,⟨⟨Z331,(R (R Z4364 u22 22) u126 126),Z331,Z331⟩,⟨Z1260,(R Z5141 u78 78),Z1260,Z1260⟩,⟨Z2199,(R Z6794 u88 88),Z2199,Z2199⟩,(R u45 Z3115 45)⟩,⟨⟨Z505,(R Z4732 u126 126),Z505,Z505⟩,⟨(R Z1489 u30 30),(R Z5275 u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2332 45),(R (R Z7332 u16 16) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3460⟩,⟨⟨(R Z747 u16 16),(R Z4905 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1770,(R (R Z5587 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u49 Z2531 49),Z7754,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z829 u78 78),Z4946,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1859,(R Z5623 u126 126),Z1859,Z1859⟩,(R u113 Z2613 113)⟩,⟨⟨Z193,Z4092,Z193,Z193⟩,⟨(R Z1041 u88 88),(R Z5066 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2050,(R Z5766 u126 126),Z2050,Z2050⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z372,(R (R Z4474 u27 27) u91 91),Z372,Z372⟩,⟨Z1316,(R Z5182 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2230 107),(R Z6922 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3238 128)⟩,⟨⟨Z573,(R Z4761 u78 78),Z573,Z573⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R Z5354 u27 27) u91 91),(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,⟨Z2435,(R Z7377 u16 16),Z2435,Z2435⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z4985,Z920,Z920⟩,⟨Z1889,(R (R Z5658 u27 27) u91 91),Z1889,Z1889⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z249,(R Z4168 u78 78),Z249,Z249⟩,⟨(R u94 Z1129 94),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u56 Z2068 56),Z5856,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4505 u27 27) u91 91) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R Z5221 u22 22),Z1343,Z1343⟩,⟨(R u43 Z2251 43),(R Z7183 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3322⟩,⟨⟨Z607,(R Z4806 u22 22),Z607,Z607⟩,⟨Z1614,(R Z5410 u126 126),Z1614,Z1614⟩,⟨(R u49 Z2496 49),(R Z7424 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z969 87),Z5006,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1967,(R (R Z5680 u27 27) u91 91),Z1967,Z1967⟩,Z2731⟩,⟨⟨(R Z295 u78 78),Z4294,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1193 87),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6754,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z476,Z4604,Z476,Z476⟩,⟨(R u60 Z1432 60),(R (R Z5253 u27 27) u91 91),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2312 45),Z7280,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3417⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4847 u27 27) u91 91) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5456 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7637 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩⟩,⟨⟨⟨Z174,(R Z4061 u22 22),Z174,Z174⟩,⟨Z1003,Z5029,Z1003,Z1003⟩,⟨Z1996,Z5709,Z1996,Z1996⟩,(R u56 Z2793 56)⟩,⟨⟨Z335,Z4430,Z335,Z335⟩,⟨(R Z1278 u27 27),(R Z5148 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2204,Z6812,Z2204,Z2204⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z510 u78 78),(R (R Z4739 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u94 Z1494 94),(R Z5290 u126 126),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2336 45),(R (R Z7339 u16 16) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3465⟩,⟨⟨Z773,(R Z4910 u78 78),Z773,Z773⟩,⟨Z1778,(R (R Z5591 u27 27) u91 91),Z1778,Z1778⟩,⟨(R u113 Z2551 113),Z7761,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28408 ok28408)
