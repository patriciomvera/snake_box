import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s41578 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144046262788341966) (lf 8707655926492527198244) (lf 90117)) (node (lf 417827) (lf 3440993) (lf 417827) (lf 417827)) (node (lf 31339772813353) (lf 6863008537417445982238) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 950360687451242532) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 2751668233) (lf 9298262528114529304756) (lf 8781505956480817807402) (lf 2751668233)) (node (lf 101716705222823) (lf 131952334995484) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551866527) (lf 139649252048936) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956932425629850) (lf 1099008065611399276) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 3288457229) (lf 139654890127584) (lf 130857453863016) (lf 3288457229)) (node (lf 3288686607) (lf 17047249022) (lf 3288686607) (lf 3288686607)) (node (lf 114912455598217) (lf 918836583665762362) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 8560145008904202862600) (lf 7047258149) (lf 7047258149))) (node (node (lf 12282224791) (lf 3162419) (lf 12282224791) (lf 12282224791)) (node (lf 6863008549520194945170) (lf 1080958476085461020) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405666967751) (lf 131955086458956) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282987) (lf 8781388847497343172622) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 1597579) (lf 13577312604388730732592) (lf 7674728330355460833316) (lf 1597579)) (node (lf 125906229469349) (lf 3195245) (lf 125906229469349) (lf 125906229469349)) (node (lf 833265998702641304) (lf 109961766567966) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103367511432038938879508502) (lf 1044957720237375526) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 900812294652502148) (lf 8389615675) (lf 114361021104176) (lf 900812294652502148)) (node (lf 6789194545579406164104) (lf 11543085091) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 116559775957036) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 6125057697579801018376) (lf 16980353237) (lf 16980353237))) (node (node (lf 3422773267) (lf 3244301) (lf 9003056057440805912656) (lf 3422773267)) (node (lf 11142112670088564097038) (lf 810731500105793560) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 15772262603) (lf 927851479636181056) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845))) (node (node (lf 14563877013) (lf 3326265) (lf 14563877013) (lf 14563877013)) (node (lf 11363716797751741530148) (lf 102258876825628) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53331750412361) (lf 139654083887216) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630434348) (lf 101164599672846) (lf 110016824881924623630434348) (lf 110016824881924623630434348)))) (node (node (node (lf 10000343173) (lf 132506789224625) (lf 101166210285606) (lf 10000343173)) (node (lf 127005875298439) (lf 3449251) (lf 127005875298439) (lf 127005875298439)) (node (lf 138001528610987) (lf 139648580960286) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 1098994319367241776) (lf 6510288981) (lf 6510288981))) (node (node (lf 7453250302387237781643) (lf 14020088513050675347548) (lf 104465550524466) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 13087752250) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172896167502018) (lf 1008905279020466228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305041) (lf 8560036922513145774088) (lf 15101305041) (lf 15101305041))) (node (node (lf 46732801187861) (lf 3375389) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477613) (lf 113259898847256) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939107644646129676) (lf 1135020364117164096) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 8781442889593360089100) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3959676955) (lf 3293509) (lf 3959676955) (lf 3959676955)) (node (lf 1098977826827436180) (lf 1008916274136809500) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912858317001) (lf 950350790235832332) (lf 114912858317001) (lf 114912858317001)) (node (lf 130307497500845) (lf 96766955749396) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 10134560903) (lf 68727329169461) (lf 8781695105466144456742) (lf 10134560903)) (node (lf 57727112241161) (lf 3539327) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823350956087) (lf 1080956277062369320) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 15973638254) (lf 1007691) (lf 1007691))) (node (node (lf 112161729912964) (lf 115457101795695841518534718) (lf 8707908139066776682552) (lf 112161729912964)) (node (lf 97318390292621) (lf 14227767331) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503777927) (lf 918834384642506806) (lf 15503777927) (lf 15503777927)) (node (lf 1876163) (lf 8707664918298619166728) (lf 1876163) (lf 1876163))) (node (node (lf 954862087250813060) (lf 3309861) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 63225878454323) (lf 10603446300) (lf 63225878454323) (lf 63225878454323)) (node (lf 8707854109071898132676) (lf 8855355999663247949896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110461640) (lf 8560145011103226118156) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10551960982613777367054) (lf 3293521) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 101717107859607) (lf 14227767324) (lf 101717107859607) (lf 101717107859607)) (node (lf 680003) (lf 950360685974847502) (lf 680003) (lf 680003)) (node (lf 69826438291535) (lf 6567788577942053109796) (lf 69826438291535) (lf 69826438291535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 62129856946257) (lf 101166076067876) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 3539297) (lf 1466531) (lf 1466531)) (node (lf 31339772715033) (lf 837756396404949022) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002017000365523092) (lf 950363985986175012) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760605869319544422404) (lf 8523800679) (lf 8781587021274110623786) (lf 79791760605869319544422404)) (node (lf 128105521160359) (lf 1597468) (lf 128105521160359) (lf 128105521160359)) (node (lf 139650796044446) (lf 8855274919476792344620) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389402717) (lf 76974940848136) (lf 8389402717) (lf 8389402717))) (node (node (lf 5436219407) (lf 3227907) (lf 8560172060188781084734) (lf 5436219407)) (node (lf 7449485351) (lf 83567178907672) (lf 7449485351) (lf 7449485351)) (node (lf 119311039013001) (lf 1144016568389730362) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 8781695088973470040072) (lf 7852564549) (lf 7852564549))) (node (node (lf 10330428896601853558792) (lf 3309875) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8929061901273685835922) (lf 98960341893148) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 116562057658446) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 8560036925811680657422) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1089541) (lf 16175194345) (lf 9002947946860493013028) (lf 1089541)) (node (lf 8412526040113757855906) (lf 3162479) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 101716906541208) (lf 112160789856286) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777815) (lf 950357389721616432) (lf 1777815) (lf 1777815))) (node (node (lf 5033271307) (lf 8255266875) (lf 134152230699056) (lf 5033271307)) (node (lf 8560118009301034123400) (lf 12080021539) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681079912863791333380) (lf 138550008840236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778319) (lf 90169080578056) (lf 778319) (lf 778319))) (node (node (lf 12013723795) (lf 3440913) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 837753097870065688) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 13422362688) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274535) (lf 6789149493632830849036) (lf 7047274535) (lf 7047274535))) (node (node (lf 12416393353) (lf 3350935) (lf 12416393353) (lf 12416393353)) (node (lf 134702591025331) (lf 12482723868) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223439) (lf 950340894362599432) (lf 6510223439) (lf 6510223439)) (node (lf 132507057873069) (lf 114358739402766) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 11074117765) (lf 16577896691) (lf 104464745218086) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 3391869) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1126004372998078634) (lf 6863008542915004121128) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288921) (lf 950363987328352312) (lf 6510288921) (lf 6510288921))) (node (node (lf 3020136461) (lf 1711436585663037532) (lf 130853829984306) (lf 3020136461)) (node (lf 26941055131661) (lf 131954482479168) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670172895966150788) (lf 109963242962996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 6789167505832317108232) (lf 843877) (lf 843877))) (node (node (lf 99516071190675) (lf 3490077) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703081) (lf 9298167903037351002136) (lf 7583703081) (lf 7583703081)) (node (lf 130305886871749) (lf 14227767360) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040680) (lf 8560117989505461846028) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12550627475) (lf 3244363) (lf 12550627475) (lf 12550627475)) (node (lf 34638441930791) (lf 1144024264971190300) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178595529) (lf 14161117196) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855504637150434525356) (lf 101165002326036) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 11208351879) (lf 112434676543674628493180980) (lf 8707655929791062081578) (lf 11208351879)) (node (lf 31338833158153) (lf 10201096216) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228341815) (lf 7527172394363048755240) (lf 4228341815) (lf 4228341815)) (node (lf 1810643) (lf 1071972722542493758) (lf 1810643) (lf 1810643))) (node (node (lf 253967) (lf 17114783983) (lf 127556100358206) (lf 253967)) (node (lf 130303739125901) (lf 15033172003) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 1135007169977516086) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 8560117987306438590472) (lf 1892547) (lf 1892547))) (node (node (lf 1677910023) (lf 3227943) (lf 1677910023) (lf 1677910023)) (node (lf 92487031319406406334308386) (lf 92363272028188) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8707854107422429315212) (lf 116561655005256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110232232) (lf 8781587004781436207116) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12819095695) (lf 3473749) (lf 12819095695) (lf 12819095695)) (node (lf 100617327796375) (lf 16107044892) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728707) (lf 950350790772703252) (lf 1728707) (lf 1728707)) (node (lf 110621361578709332567834702) (lf 7674593222366639472676) (lf 110621361578709332567834702) (lf 110621361578709332567834702))))) (node (node (node (node (lf 1335429) (lf 62129856716849) (lf 104464611000356) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 3309923) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35737953443865) (lf 900806791725056030) (lf 35737953443865) (lf 35737953443865)) (node (lf 729111) (lf 1071972720797663268) (lf 729111) (lf 729111))) (node (node (lf 92919001325701) (lf 16577880247) (lf 6789203556619568693296) (lf 92919001325701)) (node (lf 128104984289445) (lf 10603749406) (lf 128104984289445) (lf 128104984289445)) (node (lf 175926223028280) (lf 8265042159511796252716) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820701) (lf 6124958618387998687240) (lf 6241820701) (lf 6241820701))) (node (node (lf 5436219401) (lf 3318163) (lf 8781695118660283990078) (lf 5436219401)) (node (lf 4228210727) (lf 954846689523630104) (lf 4228210727) (lf 4228210727)) (node (lf 8560226109437932765320) (lf 116560715481146) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 78074720927756) (lf 16443580645) (lf 16443580645))) (node (node (lf 10330573028832560971784) (lf 3359031) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 64325255864371) (lf 837769590141796380) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297806) (lf 123159530176596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930661) (lf 8560054940210190172174) (lf 68727060930661) (lf 68727060930661)))) (node (node (node (lf 4630585349) (lf 16175194289) (lf 93469628776486) (lf 4630585349)) (node (lf 1368103) (lf 3408241) (lf 1368103) (lf 1368103)) (node (lf 11585104751532957909034) (lf 8855392005370522796062) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827015) (lf 14966718512) (lf 1827015) (lf 1827015))) (node (node (lf 10403029131) (lf 16980598971) (lf 8781505959779352690736) (lf 10403029131)) (node (lf 3959775243) (lf 12214255651) (lf 3959775243) (lf 3959775243)) (node (lf 125907840344261) (lf 7527091336166825705524) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827023) (lf 8781388844198808289288) (lf 1827023) (lf 1827023))) (node (node (lf 29139004465171) (lf 3178773) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362477609) (lf 918817891968090136) (lf 4362477609) (lf 4362477609)) (node (lf 59928820162629) (lf 1008918473160097856) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 93467883945996) (lf 16577798375) (lf 16577798375))) (node (node (lf 7969822186296669536392) (lf 3473729) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 113254932676636) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 1004399483054063624) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 134149948997646) (lf 139104396091621) (lf 139104396091621)))) (node (node (node (lf 13221798021) (lf 16577880243) (lf 130853024677926) (lf 13221798021)) (node (lf 31338833174565) (lf 3506557) (lf 31338833174565) (lf 31338833174565)) (node (lf 9224227823600260169882) (lf 102265856147496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 1071972722139840568) (lf 14564368537) (lf 14564368537))) (node (node (lf 81000834017453136196747268) (lf 16980549869) (lf 114361557975096) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 1597504) (lf 59926403964941) (lf 59926403964941)) (node (lf 6912860231) (lf 123157382692916) (lf 6912860231) (lf 6912860231)) (node (lf 942183) (lf 9002776794681489833992) (lf 942183) (lf 942183))) (node (node (lf 117108257235077) (lf 3440927) (lf 117108257235077) (lf 117108257235077)) (node (lf 131953275011240) (lf 756691601501437980) (lf 131953275011240) (lf 131953275011240)) (node (lf 130306155323589) (lf 1144037459110920256) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960214593576) (lf 104463000387596) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10478164980977407000588) (lf 3457357) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 93696104703966975552176150) (lf 1135019264605519900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353741) (lf 936825693877698572) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 104463537258516) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7305658333200028598407) (lf 139104664461525) (lf 8707691958588081111082) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 98959536447516) (lf 57728186064937) (lf 57728186064937)) (node (lf 8523341883) (lf 8855355982071061905448) (lf 8523341883) (lf 8523341883)) (node (lf 2056415) (lf 1062965524495695952) (lf 2056415) (lf 2056415))) (node (node (lf 113810124955787) (lf 140204310388927) (lf 114362363281476) (lf 113810124955787)) (node (lf 792728653582860428) (lf 16107462768) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99135164195684672269221896) (lf 112162400469046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 107761266884616) (lf 1925283) (lf 1925283))) (node (node (lf 3691175943) (lf 3260715) (lf 3691175943) (lf 3691175943)) (node (lf 100617462112403) (lf 1008898681950502940) (lf 100617462112403) (lf 100617462112403)) (node (lf 61028331806735) (lf 9298239987019668127816) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742795) (lf 6493920524759159963662) (lf 7315742795) (lf 7315742795))) (node (node (lf 15100797081) (lf 3424599) (lf 15100797081) (lf 15100797081)) (node (lf 7010591510958326464662) (lf 17046683676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 950363984912433172) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058063) (lf 93469494558756) (lf 132507192058063) (lf 132507192058063))))) (node (node (node (node (lf 1335431) (lf 62129454063665) (lf 130852890460196) (lf 1335431)) (node (lf 99517413531813) (lf 3228009) (lf 99517413531813) (lf 99517413531813)) (node (lf 101717107974313) (lf 1080950779504230430) (lf 101717107974313) (lf 101717107974313)) (node (lf 778263) (lf 14161330214) (lf 778263) (lf 778263))) (node (node (lf 756688309476966532) (lf 1144050111280365750) (lf 7674674293757002055728) (lf 756688309476966532)) (node (lf 101716705222793) (lf 1080971124227833896) (lf 101716705222793) (lf 101716705222793)) (node (lf 1597507) (lf 8265069181109560524844) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 8559928836122088685576) (lf 15101305045) (lf 15101305045))) (node (node (lf 1225023082331226120) (lf 3178761) (lf 8781587035567761784900) (lf 1225023082331226120)) (node (lf 7449600043) (lf 756688304577249304) (lf 7449600043) (lf 7449600043)) (node (lf 1663051) (lf 131953878499386) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 9002677717688710758412) (lf 15906676933) (lf 15906676933))) (node (node (lf 12416393367) (lf 3522871) (lf 12416393367) (lf 12416393367)) (node (lf 31339638464533) (lf 1008906378532012060) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 131956428636256) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792233005) (lf 7674638246268285353998) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 2483200005) (lf 16175177937) (lf 7674638259462424887334) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 3539313) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911276715) (lf 123155906297886) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 1044951123838697520) (lf 1630359) (lf 1630359))) (node (node (lf 11476787339) (lf 16846315707) (lf 8781587024572645507120) (lf 11476787339)) (node (lf 129205167038635) (lf 102265520652346) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377247941) (lf 102266661453876) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 6789149491433807593480) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46731190542357) (lf 3375385) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583834161) (lf 1134990677303099416) (lf 7583834161) (lf 7583834161)) (node (lf 100344827939109294114947140) (lf 1144026463994478656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 96766418878476) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946378251) (lf 3178821) (lf 1946378251) (lf 1946378251)) (node (lf 828761849185206420) (lf 138546787123228) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510223433) (lf 1044957718224109576) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091565) (lf 8781587005880947834894) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 2617319431) (lf 68727329415253) (lf 7674728331454972461094) (lf 2617319431)) (node (lf 26940786663433) (lf 3408255) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356244511) (lf 918826688061112360) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 14161674320) (lf 761931) (lf 761931))) (node (node (lf 112159649513604) (lf 14093884496544902529118) (lf 134152767569976) (lf 112159649513604)) (node (lf 59926403915789) (lf 13691543628) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503794375) (lf 837769590544482358) (lf 15503794375) (lf 15503794375)) (node (lf 106994141370981130044981282) (lf 7674638242969750470664) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 954846693886673028) (lf 3178789) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 131953275011240) (lf 918821190502694940) (lf 131953275011240) (lf 131953275011240)) (node (lf 130306960629957) (lf 16912449600) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388489) (lf 129751768203276) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1302559) (lf 3408207) (lf 1302559) (lf 1302559)) (node (lf 101717107957911) (lf 13825064988) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898670284) (lf 1062965519932293132) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7584211023) (lf 9002866873271107174420) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 4899020807) (lf 1135041812513980628) (lf 127554758180906) (lf 4899020807)) (node (lf 97318121824421) (lf 113260637044764) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216672799) (lf 8855446054063609479208) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 1062977069569114216) (lf 1728667) (lf 1728667))) (node (node (lf 113259295359110) (lf 17114734817) (lf 129756331606096) (lf 113259295359110)) (node (lf 1062944631225090188) (lf 16912449603) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 131953610063926) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 130851011411976) (lf 1876069) (lf 1876069))) (node (node (lf 12282175639) (lf 3359023) (lf 12282175639) (lf 12282175639)) (node (lf 133602810945683) (lf 918828887084204060) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644900102929465358) (lf 113263388508236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 6125057700878335901710) (lf 16040960235) (lf 16040960235))) (node (node (lf 1835160) (lf 3440987) (lf 1835160) (lf 1835160)) (node (lf 9076653869361651826838) (lf 94568603549726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726246480931749908) (lf 1071972719723921428) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372026984762366017742) (lf 96768029491236) (lf 9372026984762366017742) (lf 9372026984762366017742)))))) (node (node (node (node (node (lf 155653) (lf 1144045712696983758) (lf 97867541135396) (lf 155653)) (node (lf 1351843) (lf 3473761) (lf 1351843) (lf 1351843)) (node (lf 31339772813337) (lf 819741997895434270) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 1004403882979688484) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 4899151881) (lf 1135041811574325428) (lf 9002866885365735079978) (lf 4899151881)) (node (lf 97318121824393) (lf 286748) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551833759) (lf 98967589650476) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810525) (lf 5239505895649074839560) (lf 1810525) (lf 1810525))) (node (node (lf 5435940877) (lf 17047617760) (lf 130857722298476) (lf 5435940877)) (node (lf 7449485355) (lf 1144052856904466556) (lf 7449485355) (lf 7449485355)) (node (lf 128107668906181) (lf 954865381221597242) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852630117) (lf 8781505937789120135176) (lf 7852630117) (lf 7852630117))) (node (node (lf 12282159239) (lf 3195187) (lf 12282159239) (lf 12282159239)) (node (lf 8929061901273753084066) (lf 11543085084) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405666967695) (lf 9298239989218691383372) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943819) (lf 6789149494732342476814) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1335443) (lf 132507192107241) (lf 8560226089090658467876) (lf 1335443)) (node (lf 99517413499013) (lf 3244397) (lf 99517413499013) (lf 99517413499013)) (node (lf 101717040857256) (lf 9298059819944828796958) (lf 101717040857256) (lf 101717040857256)) (node (lf 1777875) (lf 1062965521677123622) (lf 1777875) (lf 1777875))) (node (node (lf 1138699) (lf 8523833451) (lf 127555160834096) (lf 1138699)) (node (lf 8560118009301034123428) (lf 11544059948) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 123156845821996) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 6493992579054663139336) (lf 16980353229) (lf 16980353229))) (node (node (lf 10134659219) (lf 3293453) (lf 8781713142954398154832) (lf 10134659219)) (node (lf 11142328842870677880846) (lf 98966247473176) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 13758980235) (lf 954873077803057216) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 7674584201973245181964) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 101715094446217) (lf 3359035) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363716797751741530132) (lf 918836583665713180) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 62127843434569) (lf 139654889193596) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824868412175078228012) (lf 7674674275065304383502) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 11074084997) (lf 16174948529) (lf 7674674288259443916838) (lf 11074084997)) (node (lf 819747502366670982) (lf 3187075) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 102816351084699) (lf 9372080983420424912926) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 14161428530) (lf 5973385289) (lf 5973385289))) (node (node (lf 1155085) (lf 1711436586065756268) (lf 114361155321906) (lf 1155085)) (node (lf 1053944578863022218) (lf 113260637044800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7822338331541218279556) (lf 12080119860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843421) (lf 8707610875103090622472) (lf 1843421) (lf 1843421))) (node (node (lf 46732801122309) (lf 3391773) (lf 46732801122309) (lf 46732801122309)) (node (lf 7583703085) (lf 116558433779736) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114897932) (lf 1144027563506122816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 101164465455116) (lf 1908841) (lf 1908841))) (node (node (lf 10671579283) (lf 3342661) (lf 10671579283) (lf 10671579283)) (node (lf 1098979476296204436) (lf 1080973869248479260) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709085573325) (lf 950356287794053132) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127393965) (lf 7674638249566820237332) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 11208302727) (lf 64328208916533) (lf 9003074048749571244070) (lf 11208302727)) (node (lf 31339370061861) (lf 1597475) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592287) (lf 11274813480) (lf 4362592287) (lf 4362592287)) (node (lf 614427) (lf 16376291444) (lf 614427) (lf 614427))) (node (node (lf 1171471) (lf 17114816759) (lf 8781695115361749106744) (lf 1171471)) (node (lf 130304007577771) (lf 14228414548) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486430125394151096454) (lf 954863182198341686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 101164197019656) (lf 1876131) (lf 1876131))) (node (node (lf 1237015) (lf 3326245) (lf 1237015) (lf 1237015)) (node (lf 32439284424723) (lf 1134993975837704220) (lf 32439284424723) (lf 32439284424723)) (node (lf 8117504253868195217548) (lf 112163608428616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110461608) (lf 8781505939988143390732) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671579279) (lf 3375445) (lf 10671579279) (lf 10671579279)) (node (lf 135802102669479) (lf 1135023662652096540) (lf 135802102669479) (lf 135802102669479)) (node (lf 942163) (lf 14161133582) (lf 942163) (lf 942163)) (node (lf 8523735143) (lf 6789149506826970382372) (lf 8523735143) (lf 8523735143))))) (node (node (node (node (lf 1106053) (lf 62129856946225) (lf 7674674287159932289060) (lf 1106053)) (node (lf 1351717) (lf 3162467) (lf 1351717) (lf 1351717)) (node (lf 35737953542185) (lf 102265185058846) (lf 35737953542185) (lf 35737953542185)) (node (lf 729171) (lf 1044951123033391140) (lf 729171) (lf 729171))) (node (node (lf 92919001325703) (lf 8523800631) (lf 9002947950159027896362) (lf 92919001325703)) (node (lf 128104447402121) (lf 139648916504604) (lf 128104447402121) (lf 128104447402121)) (node (lf 139650796011678) (lf 102266124582956) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510321693) (lf 7674476113383164837896) (lf 6510321693) (lf 6510321693))) (node (node (lf 3288440841) (lf 3252619) (lf 8560226103384309628990) (lf 3288440841)) (node (lf 4228259855) (lf 900803493189877784) (lf 4228259855) (lf 4228259855)) (node (lf 128107132035209) (lf 109963645616186) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564517) (lf 6051171644292049518604) (lf 7852564517) (lf 7852564517))) (node (node (lf 10330573011789929414664) (lf 3326259) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1482805) (lf 954862082686615580) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 123159127523406) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023324234301610) (lf 8781397854696597929998) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 872488965) (lf 132507192074449) (lf 8781695104366632828964) (lf 872488965)) (node (lf 8412490009117514285188) (lf 3244399) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1531963) (lf 9298077834343338311710) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 950360688256548912) (lf 1728711) (lf 1728711))) (node (node (lf 2885804043) (lf 17114833147) (lf 7674701315354766327856) (lf 2885804043)) (node (lf 8560118009301034107016) (lf 12080930868) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115941660810297348) (lf 139649520484396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1040479) (lf 7010501413119470108680) (lf 1040479) (lf 1040479))) (node (node (lf 12013756563) (lf 3457297) (lf 12013756563) (lf 12013756563)) (node (lf 4362477613) (lf 102264782405656) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 1135017065582231616) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 91268860657676) (lf 7449927719) (lf 7449927719))) (node (node (lf 14563877001) (lf 3375425) (lf 14563877001) (lf 14563877001)) (node (lf 99517816152213) (lf 1144016568389681180) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965263) (lf 1004392885984198664) (lf 7583965263) (lf 7583965263)) (node (lf 139104127639757) (lf 127552879132686) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 13221601413) (lf 16846332147) (lf 114360350015526) (lf 13221601413)) (node (lf 1035927981061849222) (lf 3416479) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1126004372998078618) (lf 819747495453573160) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973286937) (lf 950373882933149752) (lf 5973286937) (lf 5973286937))) (node (node (lf 5167620109) (lf 16980599029) (lf 134152364916786) (lf 5167620109)) (node (lf 59926672416811) (lf 524323) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 93467615510536) (lf 876645) (lf 876645))) (node (node (lf 117108257235091) (lf 3522845) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583834161) (lf 131951596797976) (lf 7583834161) (lf 7583834161)) (node (lf 112713566560397) (lf 1135023662652096576) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807456308923179341512744) (lf 8707691942095406694412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12550627467) (lf 3342667) (lf 12550627467) (lf 12550627467)) (node (lf 93694038668630720082395158) (lf 954875276826345500) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353743) (lf 14966423564) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007368015970476) (lf 7010591491709087449108) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 13355835527) (lf 139104664576213) (lf 9002803834970951778346) (lf 13355835527)) (node (lf 57728185999397) (lf 13087473688) (lf 57728185999397) (lf 57728185999397)) (node (lf 34638576148511) (lf 8265042157312772997160) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 950373883738456132) (lf 1810635) (lf 1810635))) (node (node (lf 5301854223) (lf 17114783935) (lf 129755123646526) (lf 5301854223)) (node (lf 97318390243469) (lf 15033720928) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 1144014369366474806) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 8707691939896383438856) (lf 1892515) (lf 1892515))) (node (node (lf 3691192343) (lf 3424553) (lf 3691192343) (lf 3691192343)) (node (lf 92487031301390908245950482) (lf 900812289282998300) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854109071898083468) (lf 8855446071655795523656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992018976014504) (lf 9002947933666353479692) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 105014032031887) (lf 3490133) (lf 105014032031887) (lf 105014032031887)) (node (lf 135801968418983) (lf 1135039055815114780) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990867) (lf 950356288330924052) (lf 1990867) (lf 1990867)) (node (lf 140203907735787) (lf 8560036937906308562980) (lf 140203907735787) (lf 140203907735787))))) (node (node (node (node (lf 1597573) (lf 62129722695761) (lf 114360215797796) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 3342691) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94298575369917379513745432) (lf 918821190502973470) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 680007) (lf 950356289538883622) (lf 680007) (lf 680007))) (node (node (lf 110511187370117) (lf 17114783975) (lf 97868346441776) (lf 110511187370117)) (node (lf 101716168319113) (lf 13087522846) (lf 101716168319113) (lf 101716168319113)) (node (lf 175926223028272) (lf 109962706092076) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369933) (lf 6493893499862860808200) (lf 8389369933) (lf 8389369933))) (node (node (lf 1225005487863463944) (lf 3326211) (lf 8781713133058793504830) (lf 1225005487863463944)) (node (lf 2886000655) (lf 10200776728) (lf 2886000655) (lf 2886000655)) (node (lf 8560262138234951729288) (lf 123157785346106) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 7674485122781442850828) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268893333) (lf 3408183) (lf 10268893333) (lf 10268893333)) (node (lf 29140480991253) (lf 100059853537308) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125265038) (lf 131955623329876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930637) (lf 6789194530728616263694) (lf 68727060930637) (lf 68727060930637)))) (node (node (node (lf 1409392645) (lf 132507191877809) (lf 6789194543922755797030) (lf 1409392645)) (node (lf 3691323431) (lf 3457393) (lf 3691323431) (lf 3691323431)) (node (lf 11585104751532957909018) (lf 116558836432926) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023647) (lf 950363986791481392) (lf 2023647) (lf 2023647))) (node (node (lf 11476770955) (lf 17114816755) (lf 9002866888664269963312) (lf 11476770955)) (node (lf 7181131819) (lf 12215148598) (lf 7181131819) (lf 7181131819)) (node (lf 112713432342661) (lf 100067638165556) (lf 112713432342661) (lf 112713432342661)) (node (lf 2089183) (lf 6272640657369000624136) (lf 2089183) (lf 2089183))) (node (node (lf 46731190509587) (lf 3277077) (lf 46731190509587) (lf 46731190509587)) (node (lf 401449) (lf 927825091357048856) (lf 401449) (lf 401449)) (node (lf 44535388872717) (lf 1080976068271767616) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 8707628891700623392780) (lf 15638257863) (lf 15638257863))) (node (node (lf 1269787) (lf 3506497) (lf 1269787) (lf 1269787)) (node (lf 134702591025317) (lf 116553870213148) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 1004403881100640264) (lf 6510223437) (lf 6510223437)) (node (lf 132507057823949) (lf 7674701296663068655630) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 7231862348606289805445) (lf 16846315699) (lf 7674701309857208188966) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 3539325) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564735) (lf 9297996775047603634216) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 14161526846) (lf 15101272265) (lf 15101272265))) (node (node (lf 112711552835723) (lf 16980549853) (lf 127555697705016) (lf 112711552835723)) (node (lf 26941055082509) (lf 139648916504640) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181895) (lf 131953475846196) (lf 5302181895) (lf 5302181895)) (node (lf 942187) (lf 6789194527430081380360) (lf 942187) (lf 942187))) (node (node (lf 117110136316053) (lf 3473695) (lf 117110136316053) (lf 117110136316053)) (node (lf 131953275011240) (lf 810734797835190300) (lf 131953275011240) (lf 131953275011240)) (node (lf 114912724033677) (lf 16107044928) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404873) (lf 107761535320076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1279072873654468628) (lf 3490125) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 93696104730989123407757334) (lf 1144026463994478620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353737) (lf 950373879980359692) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211047) (lf 114359142055956) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1122313) (lf 139104664461493) (lf 104465013653546) (lf 1122313)) (node (lf 57727649128457) (lf 98966985670684) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216705567) (lf 112161460944936) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826971) (lf 1071972723750453328) (lf 1826971) (lf 1826971))) (node (node (lf 113810124955783) (lf 9408965512754617893054) (lf 127556503011396) (lf 113810124955783)) (node (lf 1062946280693907620) (lf 16107724912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754527527676485877768) (lf 113261912113206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 114358336749576) (lf 1990851) (lf 1990851))) (node (node (lf 10268893331) (lf 3326251) (lf 10268893331) (lf 10268893331)) (node (lf 133602945179827) (lf 11274616860) (lf 133602945179827) (lf 133602945179827)) (node (lf 61028197523471) (lf 138551887888456) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742763) (lf 81373390077966) (lf 7315742763) (lf 7315742763))) (node (node (lf 1294488) (lf 3539287) (lf 1294488) (lf 1294488)) (node (lf 9076653869361651925158) (lf 1144052852273938460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 950373880517230612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735759) (lf 7674611236765148987428) (lf 140203907735759) (lf 140203907735759))))) (node (node (node (node (lf 1597575) (lf 13577312605488510992432) (lf 134151425392676) (lf 1597575)) (node (lf 95119098552453) (lf 3260777) (lf 95119098552453) (lf 95119098552453)) (node (lf 101717107974297) (lf 10603724830) (lf 101717107974297) (lf 101717107974297)) (node (lf 974919) (lf 950363986120392742) (lf 974919) (lf 974919))) (node (node (lf 900803497552822404) (lf 2056315) (lf 8560118009296671146032) (lf 900803497552822404)) (node (lf 128105521225897) (lf 11274616867) (lf 128105521225897) (lf 128105521225897)) (node (lf 565315) (lf 113261241024556) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 8781289765007005958152) (lf 15101305037) (lf 15101305037))) (node (node (lf 1225023082331209736) (lf 3211529) (lf 9003083072441500418116) (lf 1225023082331209736)) (node (lf 7449436175) (lf 92369177608216) (lf 7449436175) (lf 7449436175)) (node (lf 5302231115) (lf 138550948364346) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 6272631652368769122316) (lf 15906676901) (lf 15906676901))) (node (node (lf 101715094462601) (lf 3178809) (lf 101715094462601) (lf 101715094462601)) (node (lf 64325255864357) (lf 12214255644) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 138553498501216) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 8781442890692871716878) (lf 110016824881924623630630988) (lf 110016824881924623630630988)))) (node (node (node (lf 4630683653) (lf 16175177905) (lf 8560081975002093977638) (lf 4630683653)) (node (lf 100616656707719) (lf 3178869) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015911276699) (lf 131951999451166) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023575) (lf 1044957720908464176) (lf 2023575) (lf 2023575))) (node (node (lf 13624270987) (lf 16846250171) (lf 9002947953457562779696) (lf 13624270987)) (node (lf 837764100167843978) (lf 12482723875) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117111747289221) (lf 900818886352961588) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 91268592222216) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 46732801155093) (lf 3408153) (lf 46732801155093) (lf 46732801155093)) (node (lf 925745) (lf 7822320290746845429784) (lf 925745) (lf 925745)) (node (lf 100344237589254090412032012) (lf 1008919572671742016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 7010555458514021908492) (lf 16040911015) (lf 16040911015))) (node (node (lf 3959660571) (lf 3195205) (lf 3959660571) (lf 3959660571)) (node (lf 1098979476296319140) (lf 139646432968732) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7583965257) (lf 1071972718918615048) (lf 7583965257) (lf 7583965257)) (node (lf 132507057627309) (lf 90169885884436) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 4764803079) (lf 68727329415221) (lf 9002893904764476096550) (lf 4764803079)) (node (lf 57727649128487) (lf 3441023) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823350956091) (lf 927833887450071080) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007709) (lf 15570985064) (lf 1007709) (lf 1007709))) (node (node (lf 918828891447050372) (lf 14093884496544902398014) (lf 7674701319752812838968) (lf 918828891447050372)) (node (lf 11068262641749675245580) (lf 13690830915) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13490512007) (lf 102266795671606) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 8560081958509419560968) (lf 1892581) (lf 1892581))) (node (node (lf 954862087250813074) (lf 3195173) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466419) (lf 927828389891653660) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 17046683712) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388457) (lf 130851279847436) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10551960965571011592206) (lf 3457359) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135802102669491) (lf 1135020364117164060) (lf 135802102669491) (lf 135802102669491)) (node (lf 1080987069898670280) (lf 1098994316951322636) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 69826438324303) (lf 9002947938064399990804) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 40134925950983) (lf 1135041812513980596) (lf 129753781469226) (lf 40134925950983)) (node (lf 101716168335525) (lf 116559171977244) (lf 101716168335525) (lf 101716168335525)) (node (lf 8523341855) (lf 123156577386536) (lf 8523341855) (lf 8523341855)) (node (lf 2056395) (lf 1071984268823871592) (lf 2056395) (lf 2056395))) (node (node (lf 113260302033034) (lf 16980517089) (lf 130855843250256) (lf 113260302033034)) (node (lf 1062946280693858444) (lf 16913031292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912455614601) (lf 138550679928886) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 134149546344456) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671546515) (lf 3457327) (lf 10671546515) (lf 10671546515)) (node (lf 102816619585683) (lf 927836086473162780) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 116561923440716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 6272631653468280750094) (lf 16846266603) (lf 16846266603))) (node (node (lf 303139) (lf 3318163) (lf 303139) (lf 303139)) (node (lf 9076653868811560468630) (lf 6862999530218191224862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 1098994317488193556) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144046262788374758) (lf 7010555471708161441828) (lf 1144046262788374758) (lf 1144046262788374758)))))) (node (node (node (node (node (lf 155655) (lf 1974385) (lf 7674647265562168016932) (lf 155655)) (node (lf 1368227) (lf 3490145) (lf 1368227) (lf 1368227)) (node (lf 35737953558569) (lf 100066161770526) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 14161313828) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 4899282953) (lf 2023543) (lf 9002893906963499352106) (lf 4899282953)) (node (lf 128104984289447) (lf 1335324) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015844192414) (lf 100067101294636) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321749) (lf 6493884492663606050824) (lf 6510321749) (lf 6510321749))) (node (node (lf 3288457225) (lf 16913400032) (lf 134156257230956) (lf 3288457225)) (node (lf 4228259879) (lf 756688302966538264) (lf 4228259879) (lf 4228259879)) (node (lf 119310502109321) (lf 1008908577555349562) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693637) (lf 8560226073697495678984) (lf 7315693637) (lf 7315693637))) (node (node (lf 1253401) (lf 3227955) (lf 1253401) (lf 1253401)) (node (lf 8929043885775664726162) (lf 819754091852234780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405532717255) (lf 138552156323916) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 91268994875406) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1597587) (lf 16175194349) (lf 8707800041680603316260) (lf 1597587)) (node (lf 125906229502117) (lf 3309933) (lf 125906229502117) (lf 125906229502117)) (node (lf 101717040857240) (lf 9371846796239801221150) (lf 101717040857240) (lf 101717040857240)) (node (lf 1777863) (lf 14161362986) (lf 1777863) (lf 1777863))) (node (node (lf 1006739467) (lf 8523833403) (lf 129754184122416) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 13087637548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1613893) (lf 131952938975276) (lf 1613893) (lf 1613893)) (node (lf 1135030266232471756) (lf 6567779555349635563528) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 10403094675) (lf 3375377) (lf 9003083079038570184784) (lf 10403094675)) (node (lf 11142328850567661961230) (lf 100065759117336) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 15772278987) (lf 1008916274136809536) (lf 15772278987) (lf 15772278987)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455))) (node (node (lf 119307280490633) (lf 3391803) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973740197) (lf 954865381221548060) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465225) (lf 630578720192692232) (lf 5436465225) (lf 5436465225)) (node (lf 110016824881924623227781164) (lf 8707691943194918322190) (lf 110016824881924623227781164) (lf 110016824881924623227781164)))) (node (node (node (lf 13221568645) (lf 8892402629997261095088) (lf 8560118003799113007142) (lf 13221568645)) (node (lf 1035927981128999074) (lf 3219847) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 138001260109995) (lf 94569274638376) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385241) (lf 1062965522482430002) (lf 5973385241) (lf 5973385241))) (node (node (lf 1946263563) (lf 1711436586065756252) (lf 127555295051826) (lf 1946263563)) (node (lf 1417261) (lf 123156241842240) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 1135006070465888308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843417) (lf 8781397851398063046664) (lf 1843417) (lf 1843417))) (node (node (lf 83418980732527781374738436) (lf 3440925) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477609) (lf 9298113859841822457880) (lf 4362477609) (lf 4362477609)) (node (lf 114912724082885) (lf 1008922871206674496) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454227529) (lf 7010591487311040937996) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671579275) (lf 3424585) (lf 10671579275) (lf 10671579275)) (node (lf 1499191) (lf 13422362652) (lf 1499191) (lf 1499191)) (node (lf 132505178595533) (lf 950360685840629772) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368016167116) (lf 9002803822876323872788) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 13355786375) (lf 13724936101522781798452) (lf 96768432144426) (lf 13355786375)) (node (lf 26940786647049) (lf 10200834072) (lf 26940786647049) (lf 26940786647049)) (node (lf 8523358271) (lf 1134999473396121640) (lf 8523358271) (lf 8523358271)) (node (lf 1007643) (lf 950373883335802942) (lf 1007643) (lf 1007643))) (node (node (lf 5301723147) (lf 17114816751) (lf 8781713129760258621496) (lf 5301723147)) (node (lf 95119232770189) (lf 14227767363) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 1008906378532094006) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 7010591485112017682440) (lf 1925351) (lf 1925351))) (node (node (lf 1677910035) (lf 3162407) (lf 1677910035) (lf 1677910035)) (node (lf 63225878470707) (lf 1144001175226662940) (lf 63225878470707) (lf 63225878470707)) (node (lf 8707800064226900869260) (lf 8855365006862502707272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855486620552901755048) (lf 7674728317161321299980) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12819095707) (lf 3391829) (lf 12819095707) (lf 12819095707)) (node (lf 105015642841255) (lf 1144030862041055260) (lf 105015642841255) (lf 105015642841255)) (node (lf 679955) (lf 950373880114577422) (lf 679955) (lf 679955)) (node (lf 7449927759) (lf 91270471270436) (lf 7449927759) (lf 7449927759))))) (node (node (node (node (lf 1138821) (lf 62129856913489) (lf 8560118002699601379364) (lf 1138821)) (node (lf 29140078370853) (lf 3195235) (lf 29140078370853) (lf 29140078370853)) (node (lf 35737953542169) (lf 9297996769550045495326) (lf 35737953542169) (lf 35737953542169)) (node (lf 729159) (lf 1044957720103157796) (lf 729159) (lf 729159))) (node (node (lf 110511187370119) (lf 7986798647) (lf 9003074050948594499626) (lf 110511187370119)) (node (lf 101716705222821) (lf 10603487262) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356228145) (lf 11543248940) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 9002641686692668473352) (lf 6241820749) (lf 6241820749))) (node (node (lf 5435924489) (lf 3285391) (lf 8707800055974254477374) (lf 5435924489)) (node (lf 7449600049) (lf 918817891967795224) (lf 7449600049) (lf 7449600049)) (node (lf 8560262142083443769540) (lf 112162668904506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 6493893502061884063756) (lf 6778560549) (lf 6778560549))) (node (node (lf 10330573028832560988180) (lf 3391797) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339638579237) (lf 1008905279020367900) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297862) (lf 138552290541646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 93468018163726) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1409359877) (lf 132507192074417) (lf 8781713118765142343716) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 3285391) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638576115755) (lf 9371864810638310735902) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023635) (lf 1004403883784994864) (lf 2023635) (lf 2023635))) (node (node (lf 5033517067) (lf 16980599027) (lf 8560145030894435418160) (lf 5033517067)) (node (lf 1400875) (lf 12080144436) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 6863008549512073887796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778271) (lf 8560027915313891016712) (lf 778271) (lf 778271))) (node (node (lf 7748434236364146507923) (lf 3490065) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401453) (lf 9297996766251510611992) (lf 401453) (lf 401453)) (node (lf 59928820162635) (lf 1144024264971190336) (lf 59928820162635) (lf 59928820162635)) (node (lf 6912794663) (lf 9002758782482003574796) (lf 6912794663) (lf 6912794663))) (node (node (lf 14564139161) (lf 3408193) (lf 14564139161) (lf 14564139161)) (node (lf 134702322573477) (lf 109955995140124) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 1004393985495842824) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 129751902421006) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 11074183301) (lf 16443662515) (lf 127554489745446) (lf 11074183301)) (node (lf 1384489) (lf 3441021) (lf 1384489) (lf 1384489)) (node (lf 1126004372998013082) (lf 100066832859176) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272277) (lf 1044957721445335096) (lf 15101272277) (lf 15101272277))) (node (node (lf 5167751181) (lf 16980599021) (lf 104465953177656) (lf 5167751181)) (node (lf 24741897609229) (lf 1335360) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302198343) (lf 113261777895476) (lf 5302198343) (lf 5302198343)) (node (lf 942181) (lf 7010528434717234380808) (lf 942181) (lf 942181))) (node (node (lf 117110136283283) (lf 3359007) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833321) (lf 138548666662936) (lf 132503030833321) (lf 132503030833321)) (node (lf 130305886871693) (lf 1080987063388209216) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282128667113555558440) (lf 8781478918390379118604) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 837756402512576650) (lf 3375437) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730989123407855654) (lf 1080976068271767580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085556937) (lf 882782498349154316) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298226494919463764140) (lf 7674674278363839266836) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 11208417415) (lf 139104664576181) (lf 101166478721066) (lf 11208417415)) (node (lf 57727112224777) (lf 89620801110044) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216705591) (lf 7822338313941447966760) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 1062965523690389572) (lf 2056413) (lf 2056413))) (node (node (lf 647183) (lf 17114718399) (lf 130854635290686) (lf 647183)) (node (lf 130304007577765) (lf 15033172035) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 7527172402059630149686) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 8781478916191355863048) (lf 1990891) (lf 1990891))) (node (node (lf 2080563207) (lf 3162411) (lf 2080563207) (lf 2080563207)) (node (lf 92487031319405306755432466) (lf 918826688060915740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1695823) (lf 123158724870216) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 9003056020057410568204) (lf 1925227) (lf 1925227))) (node (node (lf 105014031999119) (lf 3539285) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015642742935) (lf 1144046255204073500) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 950360686377500692) (lf 1728659) (lf 1728659)) (node (lf 132507192090831) (lf 8781397866791225835556) (lf 132507192090831) (lf 132507192090831))))) (node (node (node (node (lf 1138823) (lf 62129722695729) (lf 127554355527716) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 3178857) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11511056563710617616408) (lf 927828389891932190) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 974931) (lf 1004399485067329574) (lf 974931) (lf 974931))) (node (node (lf 110512261111941) (lf 17114783927) (lf 101166881374256) (lf 110512261111941)) (node (lf 128105521160357) (lf 92369916002344) (lf 128105521160357) (lf 128105521160357)) (node (lf 1441187619047669808) (lf 112161729380396) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241755165) (lf 78074452492296) (lf 6241755165) (lf 6241755165))) (node (node (lf 1225023080049508360) (lf 3350935) (lf 9003083069142965534782) (lf 1225023080049508360)) (node (lf 7449436199) (lf 6862900447727854010392) (lf 7449436199) (lf 7449436199)) (node (lf 8560262142083443769480) (lf 9298167921729048674362) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 8781289767206029213708) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122774184073) (lf 3424567) (lf 84122774184073) (lf 84122774184073)) (node (lf 64324987412517) (lf 900819985864507420) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092016033906830) (lf 138552693194836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930605) (lf 96766553096206) (lf 68727060930605) (lf 68727060930605)))) (node (node (node (lf 2483134469) (lf 16175177961) (lf 96768163708966) (lf 2483134469)) (node (lf 3691307015) (lf 3482023) (lf 3691307015) (lf 3691307015)) (node (lf 11585104751532957843482) (lf 9298113863140357341214) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826967) (lf 950373882396278832) (lf 1826967) (lf 1826967))) (node (node (lf 13624254603) (lf 17114816747) (lf 7674728336952530599984) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 12214362166) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377215173) (lf 837768491032854580) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826975) (lf 6494001586253917896712) (lf 1826975) (lf 1826975))) (node (node (lf 15944596496389) (lf 3293461) (lf 15944596496389) (lf 15944596496389)) (node (lf 7583703081) (lf 954846689523925016) (lf 7583703081) (lf 7583703081)) (node (lf 59928820162573) (lf 13690830912) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 9002776796880513089548) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080612379) (lf 3522881) (lf 2080612379) (lf 2080612379)) (node (lf 134702591025301) (lf 131948912050204) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965261) (lf 14161084424) (lf 7583965261) (lf 7583965261)) (node (lf 132507057823917) (lf 8781505941087655018510) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1105927) (lf 9224480056519836713138) (lf 8560145025396877279270) (lf 1105927)) (node (lf 57727112241189) (lf 3359103) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244535) (lf 9371783751342576058408) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272217) (lf 14966833214) (lf 15101272217) (lf 15101272217))) (node (node (lf 112711552835717) (lf 1139548161054703836) (lf 129754720993336) (lf 112711552835717)) (node (lf 59926672416805) (lf 13423370312) (lf 59926672416805) (lf 59926672416805)) (node (lf 6912794631) (lf 138550545711156) (lf 6912794631) (lf 6912794631)) (node (lf 876611) (lf 96766150443016) (lf 876611) (lf 876611))) (node (node (lf 117110136283269) (lf 3490079) (lf 117110136283269) (lf 117110136283269)) (node (lf 16107577516) (lf 86865713807388) (lf 16107577516) (lf 16107577516)) (node (lf 121510062301325) (lf 1135039055815114816) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404841) (lf 114358605185036) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1279072873654468620) (lf 3539277) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105015777091763) (lf 954876376337989660) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322191048) (lf 1044951121422778380) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826572574799) (lf 129752305074196) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 1677795335) (lf 139104664330421) (lf 107763548586026) (lf 1677795335)) (node (lf 57728185999369) (lf 98960543219740) (lf 57728185999369) (lf 57728185999369)) (node (lf 4228309023) (lf 113260972589096) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 1071979320820219984) (lf 1728715) (lf 1728715))) (node (node (lf 86871016292486) (lf 17114833137) (lf 129755526299716) (lf 86871016292486)) (node (lf 8707655931444491223180) (lf 16912449571) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135754527527676485861384) (lf 116560447045686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990819) (lf 127552476479496) (lf 1990819) (lf 1990819))) (node (node (lf 10671562903) (lf 3391789) (lf 10671562903) (lf 10671562903)) (node (lf 102816485367955) (lf 1134999473395925020) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929465414) (lf 139651399532616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960523) (lf 7674512145478718750734) (lf 7449960523) (lf 7449960523))) (node (node (lf 15033680024) (lf 3359067) (lf 15033680024) (lf 15033680024)) (node (lf 9076653869361651925142) (lf 92369580261406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 1044951121959649300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773485263) (lf 8707628904894762926116) (lf 140203773485263) (lf 140203773485263))))) (node (node (node (node (lf 1204363) (lf 13577312605488510795824) (lf 8560145024297365651492) (lf 1204363)) (node (lf 125905692598437) (lf 3342697) (lf 125905692598437) (lf 125905692598437)) (node (lf 101717107875993) (lf 1134993975837982750) (lf 101717107875993) (lf 101717107875993)) (node (lf 581655) (lf 1004417077253636134) (lf 581655) (lf 581655))) (node (node (lf 900812293645844612) (lf 8523849851) (lf 104465416306736) (lf 900812293645844612)) (node (lf 128104984289417) (lf 11274838056) (lf 128104984289417) (lf 128104984289417)) (node (lf 614467) (lf 9371873825534146887724) (lf 614467) (lf 614467)) (node (lf 16980386013) (lf 81372987424776) (lf 16980386013) (lf 16980386013))) (node (node (lf 1204243) (lf 3227913) (lf 8707908152260916215888) (lf 1204243)) (node (lf 7449600039) (lf 9297915701458217795608) (lf 7449600039) (lf 7449600039)) (node (lf 99740291179273090748661770) (lf 139650460008506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 6493992581253686394892) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268876937) (lf 3211577) (lf 10268876937) (lf 10268876937)) (node (lf 64325255864341) (lf 1135007169977434140) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434573) (lf 139653010145376) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630630956) (lf 9002803819577788989454) (lf 110016824881924623630630956) (lf 110016824881924623630630956)))) (node (node (node (lf 4630814725) (lf 16175145169) (lf 8707655927592038826022) (lf 4630814725)) (node (lf 127005875314855) (lf 3309941) (lf 127005875314855) (lf 127005875314855)) (node (lf 138001528610995) (lf 9298239963929923944478) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798002143725928598) (lf 1062965522348212272) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 11476885643) (lf 9372081034555501134010) (lf 9003083061446384140336) (lf 11476885643)) (node (lf 1053944578930204834) (lf 12483584058) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125907840311429) (lf 918833285130879028) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348688) (lf 7010510420318724866056) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 29139004465157) (lf 3424537) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416605737) (lf 109961363914776) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827885064449117683724) (lf 1080977167783411776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 7674638245168773726220) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080595987) (lf 3227973) (lf 2080595987) (lf 2080595987)) (node (lf 1098979476296319124) (lf 918844280247222300) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7584096337) (lf 950337596096102412) (lf 7584096337) (lf 7584096337)) (node (lf 139104127590605) (lf 91269397528596) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 2617368583) (lf 68727329300565) (lf 8560226090190170095654) (lf 2617368583)) (node (lf 31338833174537) (lf 3473791) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592311) (lf 954855485616947240) (lf 4362592311) (lf 4362592311)) (node (lf 761883) (lf 15839420524) (lf 761883) (lf 761883))) (node (node (lf 112161729912970) (lf 14093884496544365527102) (lf 8560226100085774745656) (lf 112161729912970)) (node (lf 11068532859376786292748) (lf 13691805772) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15503843527) (lf 9371783759039157452854) (lf 15503843527) (lf 15503843527)) (node (lf 1925349) (lf 8781442887394336833544) (lf 1925349) (lf 1925349))) (node (node (lf 7822230218758660702340) (lf 3227941) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 32439284441139) (lf 954849988058529820) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886822541) (lf 7600977402648716738632) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108474212521) (lf 134149814779916) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10551960982613777399830) (lf 3490127) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015777091751) (lf 1144027563506122780) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080987069898653896) (lf 950340894765252622) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8523735147) (lf 6272640672762163413028) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 1677795333) (lf 1135041812513849524) (lf 130853293113386) (lf 1677795333)) (node (lf 92919941079177) (lf 116561319460892) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911309471) (lf 131952670539816) (lf 105015911309471) (lf 105015911309471)) (node (lf 1663131) (lf 1099005866588143720) (lf 1663131) (lf 1663131))) (node (node (lf 113260302033030) (lf 17047716080) (lf 134154378182736) (lf 113260302033030)) (node (lf 3288686631) (lf 17046683683) (lf 3288686631) (lf 3288686631)) (node (lf 119311039013061) (lf 139650191573046) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852597349) (lf 7231979435594699227144) (lf 7852597349) (lf 7852597349))) (node (node (lf 12282159251) (lf 3506479) (lf 12282159251) (lf 12282159251)) (node (lf 133603213631667) (lf 954857684640038940) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644899552838074382) (lf 8855446073854818779212) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726091) (lf 90169483231246) (lf 15906726091) (lf 15906726091))) (node (node (lf 319523) (lf 3375457) (lf 319523) (lf 319523)) (node (lf 1515577) (lf 810734798640676894) (lf 1515577) (lf 1515577)) (node (lf 134705007206549) (lf 1004393987374891044) (lf 134705007206549) (lf 134705007206549)) (node (lf 1080995317913796814) (lf 7674638258362913259556) (lf 1080995317913796814) (lf 1080995317913796814)))))) (node (node (node (node (node (lf 155659) (lf 62129856946281) (lf 8707664933691781955620) (lf 155659)) (node (lf 1400995) (lf 3514795) (lf 1400995) (lf 1400995)) (node (lf 35737953558553) (lf 9371765731446508404766) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 14966620196) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 40134926082057) (lf 8523800691) (lf 8707800044979138199594) (lf 40134926082057)) (node (lf 101716168335497) (lf 548892) (lf 101716168335497) (lf 101716168335497)) (node (lf 139650796044470) (lf 9371765739143089799212) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510321741) (lf 6789032397843495747592) (lf 6510321741) (lf 6510321741))) (node (node (lf 5435940873) (lf 3162371) (lf 7674728344649111994430) (lf 5435940873)) (node (lf 3288653839) (lf 810731499300290584) (lf 3288653839) (lf 3288653839)) (node (lf 128106595131529) (lf 12482773050) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 8781587002582412951560) (lf 7315693605) (lf 7315693605))) (node (node (lf 31337759285257) (lf 3277107) (lf 31337759285257) (lf 31337759285257)) (node (lf 8929061900174174208146) (lf 837768490630152220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 113813078204559) (lf 139651667968076) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 7674593210272011567118) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 7158066364012550996100) (lf 132507192107217) (lf 8781587017975575740452) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 3342701) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 101717040758936) (lf 8855355976573503766558) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023641) (lf 14966669354) (lf 2023641) (lf 2023641))) (node (node (lf 2885787659) (lf 8255332411) (lf 130853695766576) (lf 2885787659)) (node (lf 8560118005452542083208) (lf 98966985769012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412161093) (lf 9372026947921477763116) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 6789140484234552836104) (lf 794719) (lf 794719))) (node (node (lf 12013707411) (lf 3408145) (lf 9003083094431732973676) (lf 12013707411)) (node (lf 11142328850567661928462) (lf 9297978751853001097240) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 13893197963) (lf 1080973869248479296) (lf 13893197963) (lf 13893197963)) (node (lf 7449944167) (lf 6494001588452941152268) (lf 7449944167) (lf 7449944167))) (node (node (lf 119309428007061) (lf 3506491) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973740181) (lf 1008908577555300380) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192783) (lf 950337595827666952) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 104463134605326) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 10000375941) (lf 7852679219) (lf 8781478932684030279718) (lf 10000375941)) (node (lf 1035920284480454790) (lf 3375485) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 855786745484361882) (lf 98967321215016) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288969) (lf 14161477688) (lf 6510288969) (lf 6510288969))) (node (node (lf 1946263557) (lf 1711436586065690716) (lf 129754318340146) (lf 1946263557)) (node (lf 26941055131685) (lf 131952334995520) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 1144013269854847028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843409) (lf 6494019600652427411464) (lf 1843409) (lf 1843409))) (node (node (lf 83418980840614172431630340) (lf 3473693) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62126769446953) (lf 123155503644696) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912724082829) (lf 1080980466318344256) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 7674674273965792755724) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12550660251) (lf 3162443) (lf 12550660251) (lf 12550660251)) (node (lf 31339772796967) (lf 1135017065582231580) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573321) (lf 9395920908) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368016167084) (lf 97866467393556) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 10134610055) (lf 13724904574675183108148) (lf 7674638261661448142890) (lf 10134610055)) (node (lf 57727649128485) (lf 10939990040) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823350956063) (lf 1144006672785080360) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 1062965523287736382) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5301723143) (lf 17114816703) (lf 114361960628286) (lf 5301723143)) (node (lf 130303739125925) (lf 14228676692) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 12214337590) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 7674674271766769500168) (lf 1990887) (lf 1990887))) (node (node (lf 2080579607) (lf 3211559) (lf 2080579607) (lf 2080579607)) (node (lf 92484965266054652776169490) (lf 810740295393411100) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707854109071898132620) (lf 113263120072776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1049465172316979368) (lf 8707800028486463782924) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671546511) (lf 3424597) (lf 10671546511) (lf 10671546511)) (node (lf 135802505322675) (lf 15033171996) (lf 135802505322675) (lf 135802505322675)) (node (lf 1745107) (lf 950349691261059092) (lf 1745107) (lf 1745107)) (node (lf 8523735119) (lf 7010510435711887654948) (lf 8523735119) (lf 8523735119))))) (node (node (node (node (lf 1204357) (lf 62129856913457) (lf 8707691955289546227748) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 3228003) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 31339638497305) (lf 9371783745845017919518) (lf 31339638497305) (lf 31339638497305)) (node (lf 974937) (lf 1062965521542905892) (lf 974937) (lf 974937))) (node (node (lf 110512261111943) (lf 17114783987) (lf 9003083058147849257002) (lf 110512261111943)) (node (lf 97318121808009) (lf 10940039198) (lf 97318121808009) (lf 97318121808009)) (node (lf 1441187619047669808) (lf 7600959372857044434988) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369941) (lf 6051171642093026263048) (lf 8389369941) (lf 8389369941))) (node (node (lf 5436219405) (lf 3293443) (lf 8781587032269226901566) (lf 5436219405)) (node (lf 7449485327) (lf 927825091356753944) (lf 7449485327) (lf 7449485327)) (node (lf 7969930299079227113608) (lf 113262180548666) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 6789041407241773760524) (lf 15906709733) (lf 15906709733))) (node (node (lf 10330573028832560988168) (lf 3424565) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339638579221) (lf 12080021532) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191291231262545068174) (lf 139651802185806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930667) (lf 7674611224670521081870) (lf 68727060930667) (lf 68727060930667)))) (node (node (node (lf 2483101701) (lf 16175194321) (lf 6789167522324991524902) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 3375473) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11584834533905444192282) (lf 113260301500446) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1728663) (lf 14161412144) (lf 1728663) (lf 1728663))) (node (node (lf 9597722763) (lf 16980599019) (lf 8707718983484380266544) (lf 9597722763)) (node (lf 3959791659) (lf 13087703092) (lf 3959791659) (lf 3959791659)) (node (lf 117111747322053) (lf 819754092523339828) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 8707601867903835865096) (lf 1843423) (lf 1843423))) (node (node (lf 1220629) (lf 3522833) (lf 1220629) (lf 1220629)) (node (lf 7583703085) (lf 900803493190172696) (lf 7583703085) (lf 7583703085)) (node (lf 59928551710733) (lf 927853678659469376) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 6494019602851450667020) (lf 16040927463) (lf 16040927463))) (node (node (lf 119309428007049) (lf 3440961) (lf 119309428007049) (lf 119309428007049)) (node (lf 134702322573461) (lf 112155286831132) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 950356287525617672) (lf 5436448841) (lf 5436448841)) (node (lf 130307900154029) (lf 130851414065166) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 13221666949) (lf 16846348531) (lf 129753513033766) (lf 13221666949)) (node (lf 26940786663461) (lf 3473789) (lf 26940786663461) (lf 26940786663461)) (node (lf 1126002723126591642) (lf 9371765736944066543656) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368585) (lf 1062965522885083192) (lf 14564368585) (lf 14564368585))) (node (node (lf 42334217805837) (lf 139105067245805) (lf 107764488110136) (lf 42334217805837)) (node (lf 59926403964965) (lf 548928) (lf 59926403964965) (lf 59926403964965)) (node (lf 6912811079) (lf 116560312827956) (lf 6912811079) (lf 6912811079)) (node (lf 876647) (lf 8781415865796572561416) (lf 876647) (lf 876647))) (node (node (lf 99516071190661) (lf 3408159) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879678120) (lf 139648178307096) (lf 11879678120) (lf 11879678120)) (node (lf 121510062301381) (lf 15033172032) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960348811304) (lf 9002839847275296391180) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1279038238836817932) (lf 3391821) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 93696104730989123407855638) (lf 13690830876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579145) (lf 950367282910494732) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007367613317292) (lf 9002839851673342902292) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 13356032135) (lf 134706483601589) (lf 7674674290458467172394) (lf 13356032135)) (node (lf 31339370061833) (lf 92369915805724) (lf 31339370061833) (lf 31339370061833)) (node (lf 4228341791) (lf 8265060171711282511912) (lf 4228341791) (lf 4228341791)) (node (lf 1810587) (lf 1044951125986181200) (lf 1810587) (lf 1810587))) (node (node (lf 5301854223) (lf 140204578824383) (lf 134153170223166) (lf 5301854223)) (node (lf 130303739076749) (lf 15033983072) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485877828) (lf 109963377180726) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 104462731952136) (lf 1925315) (lf 1925315))) (node (node (lf 3691241495) (lf 3244331) (lf 3691241495) (lf 3691241495)) (node (lf 102816619602099) (lf 954855485616750620) (lf 102816619602099) (lf 102816619602099)) (node (lf 61028331806791) (lf 131954818023496) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 9003083041655174840332) (lf 7449976939) (lf 7449976939))) (node (node (lf 8191210140077751713934) (lf 3359063) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 135802505322663) (lf 16912449564) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 14161182740) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 6494019616045590200356) (lf 140203907735783) (lf 140203907735783))))) (node (node (node (node (lf 1204359) (lf 62129722499121) (lf 129753378816036) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 3211625) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11511025036863824265240) (lf 954849988058808350) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 679959) (lf 1004403883113906214) (lf 679959) (lf 679959))) (node (node (lf 110512261243017) (lf 16577781943) (lf 7010591507102250238000) (lf 110512261243017)) (node (lf 128104447385737) (lf 107213658521640) (lf 128104447385737) (lf 128104447385737)) (node (lf 175926222979120) (lf 9371864818334892130348) (lf 175926222979120) (lf 175926222979120)) (node (lf 8389369885) (lf 7674485120582419595272) (lf 8389369885) (lf 8389369885))) (node (node (lf 1225023082331226124) (lf 3514795) (lf 8707800059272789360708) (lf 1225023082331226124)) (node (lf 4228210703) (lf 86871619387416) (lf 4228210703) (lf 4228210703)) (node (lf 8560262142083443753096) (lf 9371954898024021098554) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 81373255860236) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268893321) (lf 3506487) (lf 10268893321) (lf 10268893321)) (node (lf 64324987412501) (lf 918834384642424860) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 139652204838996) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 7231916388498450808846) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 4630618117) (lf 132507057856721) (lf 7010555472807673069606) (lf 4630618117)) (node (lf 6912663591) (lf 3506545) (lf 6912663591) (lf 6912663591)) (node (lf 11585104749883086422042) (lf 9371900839435329765406) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023623) (lf 1004417077924724784) (lf 2023623) (lf 2023623))) (node (node (lf 10403045515) (lf 17114816699) (lf 8560226095687728234544) (lf 10403045515)) (node (lf 102815948431499) (lf 13087719478) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111478853765) (lf 8855274923874838855732) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 6567788562548890320904) (lf 1843297) (lf 1843297))) (node (node (lf 29139004497941) (lf 3326229) (lf 29139004497941) (lf 29139004497941)) (node (lf 532529) (lf 10201071640) (lf 532529) (lf 532529)) (node (lf 59928551661581) (lf 1135019264605519936) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 6789194529629104635916) (lf 16577847527) (lf 16577847527))) (node (node (lf 1946378259) (lf 3547567) (lf 1946378259) (lf 1946378259)) (node (lf 134702322458773) (lf 524316) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 950363984107126792) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091597) (lf 8707800029585975410702) (lf 139104396091597) (lf 139104396091597)))) (node (node (node (lf 1006706695) (lf 2007157) (lf 8781505954281794551846) (lf 1006706695)) (node (lf 31339370061863) (lf 3383707) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592315) (lf 900812289283194920) (lf 4362592315) (lf 4362592315)) (node (lf 14564270233) (lf 14161576004) (lf 14564270233) (lf 14564270233))) (node (node (lf 94567463469188) (lf 2089087) (lf 130854232637496) (lf 94567463469188)) (node (lf 59926672416781) (lf 13690830883) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893181639) (lf 139650057355316) (lf 13893181639) (lf 13893181639)) (node (lf 942147) (lf 7010555456314998652936) (lf 942147) (lf 942147))) (node (node (lf 810731505810817156) (lf 3522847) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16107577512) (lf 900806791724777500) (lf 16107577512) (lf 16107577512)) (node (lf 130306155323533) (lf 1144046255204073536) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608430249) (lf 127552744914956) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1279072873654419468) (lf 3359055) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 101717107957927) (lf 1008919572671741980) (lf 101717107957927) (lf 101717107957927)) (node (lf 1080978823360118984) (lf 1062926485121818636) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8523751535) (lf 134150351650836) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 2751537159) (lf 134705544077493) (lf 114360618450986) (lf 2751537159)) (node (lf 89462576903014139050622984) (lf 10939269148) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8523341879) (lf 116559507521576) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 1098994321514725456) (lf 2056403) (lf 2056403))) (node (node (lf 927828394254614662) (lf 17114833121) (lf 127557308317776) (lf 927828394254614662)) (node (lf 1062946280693907596) (lf 16912769148) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128106595147973) (lf 123157516910646) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 129751499767816) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268893319) (lf 3457325) (lf 10268893319) (lf 10268893319)) (node (lf 133603213615283) (lf 900814488306286620) (lf 133603213615283) (lf 133603213615283)) (node (lf 100948774286038799349235726) (lf 8855365009061525962828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960491) (lf 9002677718788222386190) (lf 7449960491) (lf 7449960491))) (node (node (lf 1835166) (lf 3391835) (lf 1835166) (lf 1835166)) (node (lf 9076626847213796245654) (lf 9297915704756752678942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 1062965520469164052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773452495) (lf 6789194542823244169252) (lf 140203773452495) (lf 140203773452495))))) (node (node (node (node (lf 1335435) (lf 13577312605488242360368) (lf 8781505953182282924068) (lf 1335435)) (node (lf 99517145063557) (lf 3178861) (lf 99517145063557) (lf 99517145063557)) (node (lf 101716973658265) (lf 1144001175226941470) (lf 101716973658265) (lf 101716973658265)) (node (lf 974871) (lf 1044951123167608870) (lf 974871) (lf 974871))) (node (node (lf 900812294652502150) (lf 8389615723) (lf 107763951239216) (lf 900812294652502150)) (node (lf 128105521160329) (lf 1144021519011135528) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 8855392013067104190508) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 9002677715489687502856) (lf 14832804045) (lf 14832804045))) (node (node (lf 3422724115) (lf 3293449) (lf 8781695128555888640080) (lf 3422724115)) (node (lf 7449403407) (lf 94568200896536) (lf 7449403407) (lf 7449403407)) (node (lf 13893214411) (lf 918844280247222336) (lf 13893214411) (lf 13893214411)) (node (lf 16443547813) (lf 6789140486433576091660) (lf 16443547813) (lf 16443547813))) (node (node (lf 12416393365) (lf 3277113) (lf 12416393365) (lf 12416393365)) (node (lf 64324987297813) (lf 1144014369366392860) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465229) (lf 138554572243056) (lf 5436465229) (lf 5436465229)) (node (lf 110016382146554406048989228) (lf 97866064740366) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 9463472261) (lf 16175145137) (lf 97867675353126) (lf 9463472261)) (node (lf 127004935774343) (lf 3252619) (lf 127004935774343) (lf 127004935774343)) (node (lf 105015911211163) (lf 138549069316126) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 1071972721602969648) (lf 1777753) (lf 1777753))) (node (node (lf 13624500363) (lf 2072701) (lf 101167015591986) (lf 13624500363)) (node (lf 1053936882281627786) (lf 12482797626) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 125908377182341) (lf 927840484519837748) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457315920) (lf 7674593206973476683784) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 46731190509573) (lf 3473689) (lf 46731190509573) (lf 46731190509573)) (node (lf 3288703017) (lf 112160387203096) (lf 3288703017) (lf 3288703017)) (node (lf 100344827939109294114947084) (lf 13825065024) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 8707655913298387664908) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080595979) (lf 3260741) (lf 2080595979) (lf 2080595979)) (node (lf 9002839869819446395028) (lf 954873077803057180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901350691461298487368) (lf 950340894631034892) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104127590573) (lf 93468420816916) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 9597689991) (lf 68727329300533) (lf 8781587019075087368230) (lf 9597689991)) (node (lf 57728185999399) (lf 3506559) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356211743) (lf 1008898681950699560) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007699) (lf 15839518828) (lf 1007699) (lf 1007699))) (node (node (lf 918828891447050372) (lf 14093884494345342271550) (lf 8781587028970692018232) (lf 918828891447050372)) (node (lf 97318390292645) (lf 13826023502) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893165191) (lf 900819985864589366) (lf 13893165191) (lf 13893165191)) (node (lf 1990885) (lf 97865662087176) (lf 1990885) (lf 1990885))) (node (node (lf 954862087049461892) (lf 3260709) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 32439150206995) (lf 1080950779503951900) (lf 32439150206995) (lf 32439150206995)) (node (lf 130306960629901) (lf 8265060189303468556360) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789159081) (lf 7674701295563557027852) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10551960982613777399822) (lf 3539279) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 135802505339063) (lf 1080980466318344220) (lf 135802505339063) (lf 135802505339063)) (node (lf 696403) (lf 950349690858405902) (lf 696403) (lf 696403)) (node (lf 7449960527) (lf 6494001601647080685604) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 4899020805) (lf 1103514964915290292) (lf 134151828045866) (lf 4899020805)) (node (lf 128104447402149) (lf 123156241842204) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866551) (lf 138549740404776) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056347) (lf 1071986467847127148) (lf 2056347) (lf 2056347))) (node (node (lf 1006739465) (lf 17047716064) (lf 129757942218856) (lf 1006739465)) (node (lf 4228259883) (lf 17046986878) (lf 4228259883) (lf 4228259883)) (node (lf 128107132035269) (lf 900822184887844922) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 7674701293364533772296) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671546503) (lf 3522863) (lf 10671546503) (lf 10671546503)) (node (lf 133603213598867) (lf 1008900880973791260) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858300559) (lf 123158993305676) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726059) (lf 7674584203072756809742) (lf 15906726059) (lf 15906726059))) (node (node (lf 352291) (lf 3408225) (lf 352291) (lf 352291)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 1004399484933111844) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788374734) (lf 8560081973902582349860) (lf 1144046262788374734) (lf 1144046262788374734)))))))
set_option maxRecDepth 524288 in
private def p41578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3650389b2a51727f4944ca5714a94a1e1b783f4a50b1aac445846111b5498e0a09262a5071aac445847911b549662339258a503192435d527f91b649f652a8a5724f726ac24852798fae237293bc1c111421ab40b7835d08d610cc4d28a4b129e077293ac88b08c24972939c339092549c626b8514a4df45bc4624a4994962922936c6ad08b207040ee526b949a279c2fb526993fe44f2933c9eb140e29444625265918a45bc89e49e79482279a931c69124c3177c32085f724bf45dc89e525d8d56227492188db1492292c52c525b8bee06344f2c9e5149624ea92cc6ab113a490c5248a4b129e296492bc1dd0c3e236a92ac5f713ce29044a281d2a2df45bc524525390ae2312928ca0712a9493e22981dc9287292c4a1524d88be1efc925c49124932534923ca57135549160bc889507e9490e44e88c4a48306d43df923f83a648f64a68a571281084e01e8212a4771a7c2578602a473149c8af52378166467239ec73f0e7a18f291ac7850ff54796102873f23c9481e102842307c618f439f9206a4671bb4378812b070d48c637886e500c6091a917c0b301ad48b64c08958a4571c742ff8882a4531c443b1522783f60d9c0018216a3c31dfc05982e905813c1e39a91e09d7f3a5c783831f1d7d489639d87fa81c302f434040dd81ba0034070456b8e761e142b5824aa4471dfc15e52218e6221441f388eb113148461049210a43f1c7443d521d8ef20be290dc735050a472a90cc0bb0b0e485e07a921580ce18f2909c72f0ff5484609383af2351483e4188356a41b08241f28244a4171a6430252099d7e3c1c18e8efea40f01bc123520581720afa901c49b0a6e12b2900c6812262152c06f51ff801603d28fec209075221341c249c193f627022afc54d0abe1a028fdc4d90a2947e60238156a3ef1dcc3d151f58e621bda8f9c2e1058147c626d8026a3df126c2f884aaa3db082437286ed0496005c1c451eb8412005400e824b0dce0e228f4c64f0c79479e02785ff02bd47960378248943328fc50c51e38396072401351e180d2092a8efc8ef0ff5477637687fa920f241c00451db80d20afc372824aa3b3072422551c38e5e20a48e151d78e361f1a0f6c1ed01e915663c386808993127c2ae84c88a9315642a486809303290c4c051d591da121a51ec67b0acd24464888a3ca3a71cd43b151d1893e13228e7c06f0c7947363978764a39701a41234a278486091400a86e50585245648a8a2692cb290c4b247cf814e14dc3e782b4a393080c02887210459471e397876292d3287c3cf490b921625a2509c6d9122a284a8e2c4a100d6162c39c84e2a38723b43fd477d8f8a1dee3bd877d0d01470637b802704821bdc0138897237f060c1fc51bd803a0adc1c351bb909a21ea8d7c279040646ec11586db0dba46ba8ddc00b001a091c37282bea3731dfc15f4987823e0d9a486c90d130d46de24f80510e4213128dac8ed120546ce24f80510e42131a49ac1471223244449a496d948625b28d8c77f0f91260e5228982a35f091c2b5c015057d15962b5866b0ac946b62918566a357195c28a492393f6248a490c921137b28fc4de51a9909a0e1a8d3c20300a21c8411551a59446257651f895ca3471c1c01c8216a3431e2405f82c0941f242c50786d8a33f02e48cec785057d1f3e3cf896d1486287a3e5c7cb0dba1f3a767c92501fb295c4a640fb81f6005407e4d77909a0eb443f4d6587520f542124d5d9aee35746b0859f1ac935762da85ab1ab935de2dd85af0b4a35da766cc450e8e324a763cec71d9a3b5c18c8edc9d9b0c0c17f8f029d8f3b1c767830d1d99466e8cd8eb31d8e0c14766519ba3363af417f8eb4a3370c4417e8ed6a3331d84148870f05f1465e05f8680a32b213438888788ed71dac61051938036002c38e84c68ed72fd43a38c3a8ed31dac36d8768a323210c1ab518f8d5e179c326863ca31b096c1278eaca3171abc2e1851f0b1d462606c869b03ed458635891608a0702cc17080d689ef140c27b863ca30f1e143fe51858f0e0afa8c1c63d0d02213c37b88b511314606227917f917622e437b517da29a07bc28bc1c5004d144628b86250a2145ee3c187810d0145e632b81b0a2ef27fc3a8ca4b13c91d3e3a886c90e9d45d634885f503a245ce4f38a41128945c64a1916f949627fa8b6c51b0a7545ae2938594a2d3080c10282a693bb1acc31e88e30d01245e48b89dca2c7194c2e384d722be458c28a85250e5e1d7c3fd5167883e054c0d846198c3e186446d51658d62135c28f85c10b1d458e35785c722c3135c2c9515f89ae1abc2e3858ea2bb22c446a515b8a3e15828acc8b710a60e1a400c78505851ffe40086e50ffd455e4a68a571271455646d915392aa281c52f51518c7a225c37b514f837610ca224c7890d01111e224867f088d45360bd81c303dd452e3888760a2931eac3de86f6a28f0d2c2da80cb022d1efe35681b522851eb63d687bf0ded45161ff845506ba0f3a1d1c35d07452aae5578aab0ded450e22f9136a283203440490fea27f107c0d8513d8d4e190434286baa27744ec89cd13919ce100c661513b966e2c941ff8b22a27310342038cb2a26f05bc0ee51358d0e16cc29d51338d4e16f432486bea26302c405a8680a25f0c741868eb4a25b049c1c2512b83f6084a894c04701b140b6382870d2059) (q (ReplayFast.packedGroup 6 0x4de2999c69526654e2e10183baa71323442b25255828249529c3c14103a54d8633788d4a5a70eec96983bca5cb0e5c0e9524f994626446468c45271232941a3938b1906493c23192e4921f00244fd890ea5cb1a2c0da86ad25d24b9424a8b1f080a3214976c47f26c1493e652938b19061a2c0da86ad1956119c9c392e507fa101458f8c85270a05e41b789fd14ae253452a924f25d94e2e1a3868b036a1ab4205849708c64ba29c4d38911ea32aa9c4c68b132232340da86ad188a119c974938319064b9458f938513fa295c4a680e903bd4e1e23386ad0d1606d497492aaa5cb1a2c0da86ad25c94e1635d913d0c7e3284983c875260d4e0e2058490a33b081c8ce53818e1e1bda9bfc16703194df643886f6a633179c3509318a49f1ab4442861f249e0fd29bdc12f03a544de3568479226d4de638d822aa6bb177c09785f6a5a701341154eb189ae4b4a643c943124d26464c88c8717f1329e097869526b927ae50389ea925f26dc4974c979e123ac412a8ec493af295c4eb4c87991a071c6228c87080a102c6428c8308fa3272643c1f1038e4de44588c8d188a321c64e84290d3a1abc198834f1c56425c34086c711ee23ec84c8465192d3276458929c992f329c2d585b5193a147c64b4c87884e3114198834f212e23dc2328c86a6f3311464681f10d3a22c423e842703d20cc41a78f93066238ac35786c72132040c0838f371da644c48dcc03f01ad064610391b8831306443088188a6ab11dc9aa5377825e4dd6332865b03a54dce0c69371a5ba26ba9b7c5a90d161a9c28d936b124a24ac52b8a3513ae280c2bb860d0d714db6308860f07a54b162f392c4a6d7032c2cf8116a477179c91d53698096035a9b3ca09262e125a9b2c33126c711742474a33946a28ca9aec0cb03ad26464c8935d17f14d861b792448c0312d4300535d991a22c424081c7089608248cf935d084e31146428405066211749b09096a6bb22c424081c7089608248cf8c85089a1acc0ba81ef0172476c622834526b94d8647a8350a33f22548cf92ca93232644655535d869e11749ae4991991a26445fc52ab8662119424a49918d5622c40e392ab089626441b78ca30d163114641840b26bf0d1424b89b3140e281435e913d25e2165c2de85a90b6632846498ca51936325435084af0f6e456a4c8cca3132231129aec233206d26463458c85080a11844c852aba556328a9adc9ab09294d66322930ea55711f462292ab080a3212983c5e70d424c1a955c68b08a631144c8c6ab190a222c1988233092a26ac4d98a57140e264450292ab07a525fe4db897ea6af0cc424b4c8788ba321a9aac23307a54d4e2e49160a6a329744bdca3512f54d3e3db86a311a94d3609c81d2a4971ab49255245883649129a5c5e7260d4d26403880d22194d1e22c81670922492493652c38d5a0cdc07492c309254d1652489aca6871a5c09b92f7256e06328cfc8b708fe071c8cf933ca2ab1aac8aa527f8d5649fa9a0d33f077a21bc43b86f6a67f05540a68026a67b1ad40c081c703dd4cee23888daa67306ec97b53378c7218dc1fa53358d422352999c0cb03a14cc628f8680a61b0f0c1eb83c087e71a9c344889d26190fc61f8863b07e54cbe4a48a0714a145568aa81dca4af229492b532d8cda19bc22546058bce21d4302532b91ee1222994c1dd264f492424a5325a5aa124a991d32306de010c1dc532386de0ef41dc887304554a1e23f92869327264c4d2ca4b13494c862ef84a70be54c7e52b899093df295c4f78620a63b223c44986f6a637199494153198ca2181298bc9b713694c5652e89db946a276a989c083031d4c4606580831d0d4c3e09c818ca5b71ab423c92daa61b236c94586baa33f467c226530b88aa1242984c35d229d4c1e0a98604a48f491c24953058d5611ec93c530386de0ef2980c39d0315495e23981c124ad4bfe1b783f6a5fb17ac34052fba262009a97cc89d25054bde09b81d2a5eb020c0c552e18d56222c97052f38e2a08a296dc89d25b644da978c6470b721ae2977ca5714aa4a12976c7d711bd4a063459280a5d7229497152e9935626cc52b8a07129a281495581dca5cf1f5c40f520b8bce482a971c45b0d564b8a972d28102ce28240ee8957936e255a971c9fd140a295c50389a314aa26cc21a88dd0606124a970c47711b54b7e1e789959482265296eca4112794b6e8a99282a497492c0ee52d9913a49f296bc9ab1366295c503894d140a077432e86baa4fb118493e9284a5ab491c52a52bd8d561a2c95e52d38fe6163294bd29712994b4645a88b30ded4b3e2f588b310a94a364aa928d09254b3618d90a6a5971acc45b848111e54b262f3869f0c094b1e2f38604a58b12bc30052c3936649440ef52c18bce180295fca0714094af632492910d754aee0dd81d2a573074c95bc943127548fe0da8167247e07728abd15703194ad60b3926ca56705fc050c4db0c79027e04f800b01414ac619b8492a55f101c24a52ad8d5a03a40f052ab8c221aea954c9b714114a9e19c8494a54b04e492ac5df24a94a8e1b78446a5432284462529f86ba430294ec36f08954a6e3f587ef0ded4a6620183cea52b1aac94a529794ae27f292bc6ab24ad4a5635d89fd14ae495e4a68a5524ad496634b9258a4b719142ef925a933326dc4cc5293a27a4a46248928f940a) (ReplayFast.packedGroup 6 0x1a5c9214a2d8d6a4aca513c207144d28a610391da9443081c9114a1d840e47ca508c705240515ae103856a941b09648c64a0b803e46f24c3c201130d281e0fd91a293f719448b341df8d5a077a35fc6a70d7d0dae100836a86d308041b4436d84020db21b3c20106cd0ad60ff82b48953126c25444ab893612aa256c49b095908460fd8210842f07ec10b45778d5215da2fbc5df0bed17ce2ef85f28bf3177c2fc46bd8d4e1af246dc6ab11b5076e35681da83c31ab40f048dd8d56237246cc6ab11b1238635588e08afb1aa42be457b8d5215ea2bac6a90ae915e63548578842b07ec10a420f83f6083a496ca07125925265038948921328fc484491d947e24724f9ca4513e526ee52289ba92b729144ad49f1948a28824e8ca3513a125de51a8976925728d449549c79482271a4b5ca4112d5263e520898e9397292c4e549cf9496273a4c6ca4b131925d652589749353295c4f849a394ae268a4bcca5712f1244e4d4891293f326a450e49c39352270a4f0c9fb13c1247e4fd891e933f28b44cf4933945a24ca36cca430db11476521851c920f290c48349f7948628a236cca0b0db127d650886d893e7283436c466793f2199a4f8c9f50ccd272e4fb86668c4327cc31049c793e2188228ec9c70a3927264e4851c9227272c28e400992260022484c90900114eee394823983fa08e29dcc16f03bb1ab40ee53b78c921ae635386b8a76b10e415e86ed05764ece00e8386a58b193c34f92c491bf1aac46f51438d5a450a300c6a10c013c1e1028f06a40b081c90251cb840a472a91bc207246d35de38f8d76a35308248d453b18e76461a8c2c207230945ae358916aa2b308248ac4801840e2002117c203045d08b6101822c8983127c26044c7893e131a42ac5eb10a904b62f6812c8453080c114422b840608aa113c203044d092610282488497081412542bb840e0aea123c205048d091610282448487081412146098bce1822301c5e70c05181e2f386068a53128c29444c3893e130a262c49f0989163e358858e89c7128427142c3840e0b0a15ec20705790b0610382c0857f081c15f45918d6216422c6c6b10b19164e35885928b2b1ac42ca48f38d6623ca1c3c209070d0e261048388870b08241c2438184120e021c1c209070544b6104912ca67b11f499e52cf911e4b3a8f0c20723c1486e102921aa343081c8d051af85be46ba8a6c6b5229907be35a81eea75f136431e53ad8a3e159a9d3c03f01314e8e1198eb88c03179c4388600a73f1cc43b353998d62135c31e5385873a0e7c804535f88fa06041fa53298a32030c2b3526b90c249aa987c69725754bce43092f2a5b706d496d530794a2274e50389d2a4d7177c34b926a93d727ac528526b918a050493552818d4e4a02979c69724a91aee35386baa5c7147c95ec69b0b86158252ac71d10f1253635b88fe8c0b18144a68a54a5531ab40b381dc936b1a4409c92ba929b25349cc8c8d188a329499486a7068e125c58f89b525524a02502c20325e52536646894d273218145028a5591ee328a502cc450d4e1a2c52a840b194a322c6418347270a281450389b324af115c2494a558d161a9c9af4605a73232344a68c4514aa1812923d2dd031d327e96a84948c0b181495e8c8b1946194c9d14605a73e322c6518605195524f609792c68c0b1a7499488a508b6329458f8347091e49fc4d7861f0c1e29049c8893d19064c3c0c68ca1025e181252aca55193e19546514c9fa73232344a68c45193e4c1c6558ca508b60d1c24989ab14ae495c0f88bf8993f25346454a55a73232344a68c45274e19446458cab0d4e229422d92e30c1e190446d8c9f14aa0d1c92353ab9356124a9d4c8af115a1bda9d3cc8d0d6e25349838c44a74b19bc33f88d4938b29044e2539d927a29044d78490a73332344a68c45273a23d49cc53a192aa123a9ccc63f2742194c9cc49b794124aec4a5c9b712954e869d092bd1916328c9d1c64d26522c7c6498ca1010e1a4409c8189256e4aea9d0c63f0caa4e66651939919154e76646894d273a23d447d8ca3273f322c58f8cab0c924b8a95ed32919162c7c655845b25794e76646894d11ea311447d93079946322c65588a508b64b8c307864124fe3284205930719054e6e52b86ab14aa236a9b2c40526c94e6665592e383761a2c35388a525c61aea4c2ca3f13094e5e96e8188a4f3229493c51e59c6a40e48f2863ca72b295c52a927988e21aac93c5393914a1aac236888b11b54a5694a861126f3183c8aa533b914a11b498445178386145a927c651260d2a8e45286ab267517d62ef85f49323032c0ea494d929a2644646924f036a31149bc88f7154632aa9c8c13726e6125a551d32908ce32941a38aa302ce2c7a9bcc8fb249d4ca62088b1ea6471a44766c13924b5253692788f7129a32aa551c6ad265125564a189ac929b493c47d8991191a06d4356846706b22534308860f03ba25545038a5f11be1f5c652494d988a23ec1a284670d3a06d43568ecd1546295c4a6939103be171c0758c9a95472a8c4588c451356278c24a938307fa10146418c8506de05e49bc885710ea32842ef86910bee04bc9919178a7231ab44a68a5503be077407180eb0c3e326c46f87d122c13b36652876919263b342dd86c7216d4e3e4e28a4112514e364eb8924a6f323541dd83bd009a))) (q (ReplayFast.packedGroup 6 0x362aabc59b2aab146c2bc525b8276496aa4fc653293d554e458844aaaa31f5446f554f81d20cec08b551d82d65472aa6c853070905ee0bf817aaa9733ec4308cb2a2af04e432281b522ad3b36348816b1d9955263c688c6aa8f06d495453b98f2622844634fd990c23f6292dc68f24b5455e0b791572771499e93385f6aa8b22d447955438f32231aaa0c7b905f554eea9d95432a824192aa1c2c705a63cc2aa0c2cd1e7154ee7fc953b1fe154fe16382d520f554f616790a4aa770b2479055398dce21faa9bc04d2a6b1c7c117553382ce455c95455318cb61aeaa97c16f02d62c5a399c7330e6218f2a96cb430c923642a95c71b05de08baa94c16b0319549e25385f4aa4b27ac92155238d1e1a4c6bd552188964614223551f801a0afaa8ec1671809546e1748190aa330ae437b533b9332298296fc88b25be296a4c9c16b06ba11b4445933b13260f3aa8bc1bb0d2e0752a8ac4d70b921452a89c5bd0d795396a72850ca687100c9a15511931624543cf54f1826e53c2a87c7b728f5533e0b794ceaa1b250c0ea550ba5ba4d6295cd2b90315269e4a489a6a4d3250c93441618d461edc2b0415b82c2003c0ad5509a8da15eaa83d0e702124272a82ca2f25cd4e5689b925114be11e444593c4938722949ca89408013032c06284a913860022a81c04901ad540696e808103114b9e19d92e6a9ff02e401354fd811e009a4e4ca0f139128a605c8a28a9f7284c03a8008a9f3160c2ed54f7913a49aa8ebc77f23ad53d69879171250153ce11882a8a9e3100c0c654ef81660afaa76d41f13f953ae98f8938a9d317142c854e780c64e9aa72c04523a1538e2518680a9c31c7c43c54df810a0462956c47b2559537634286b8a9b71fcc2c654d9a2a6237aa6bc33b01d20462a6ac86125414b8644e92e0a9a718ec0f754d18e5e1c4437b54cf88ea4ab2a66c789017e0afaa65c1c1263711bc0ef4997932e26549288a5b263532760e38c9ca993012411754c7811e025401354c58eae1d7437b54c38e2e53063bc86f6a97f27d44e084a8a97b1d74258850ca9770dbca5cc8b7089552de331853ea96b070423792a8a967270c4b154b18fee1fd437b54af8e32131289bc1b5226d52b60da81dca957138c31e54a9948e2302a35c94101fa275ca3581daa94f3d1c1cd8f229ecb129c7b254a581d2077aa51c0fd03bd5286373887aa93f1d7c2e98514a93b4afc35d549b909621eaa4cc7b70f621312a4bc0af01ad525645b88f2a92718dc28a54918e66452aa47c4d70b194f964a18a4927c95236330853ea91706d40e95489a57e1af2a43c51b1351521633e8566a907012ca40c71d098d4fb634286410b5a129c9f6547f898e1c642b3547d80d2092aa26d44d11a951ee2e2915a92d31b644b4547988fe23caa3bc771135151d61be8854a8e7189431c81b0a8e3222c9f3546f8e4247428cac3b9232a0f0aa36c9db140551ae30e8576a8d3166c9db5467a2922352a32c21f004d518e2bd85790c3a198c0ed54618ef21f22a2fc0630545517633d88d4a8b7012c262545989c2463aa09d41314b9515e4e284f0a8ab1a3c09d88610bed514e0c0889509060fd2a28c4a5025e180aa27c61d031d513633d8568a89708f444b8740a8931b1c0fc5447808a026aa22c895090623caa21c53f13a2251aa20c05f013550fe04d943d802e055aa1dca5b02d6271aa1cc9db12a5028603380a0a86f4ea434040db8aae036aa1ac85726b950ce022803f0ac950c62b0804b098d4da62b080af26d150be34a8943139e0744a16c6630a7550ae02380d6a853148437b542791220dcc42a54258cc22362a11c66511b5508689880daa83f03f4944931ba63644daa0ec6f7283714943f6858ca8331fb437b5417838e0dbc99e844b088e22ec90254158ede1bec3a5879f13e2285aa09c9db0af150460e381eea81f00740ab540d807e158aa05c6e710f14f760be93dca81302e48ce54078f1a2072a02c7e711bd24f642b893ca80745ec2c48528a80322ac48153ff82d6100c0c753f790ae4fda4f9c74913e6285a9fed26101354fee19d8118a7f31c5c3e353f7894a17ca9fac5210d0147ce0c191f2a7e749440f05389a58a12bc9c45177a2ee17ca9f8c9fd01fa076a945d28b0d754fbe2bd931511b94fb62fa875127d727fc35c53e9922e28da0bdc17b004d4f9e44e88daa7cb4dd446253e38f2620729f0ca4d11894f7e43a8608a7bb0dc409653db8e3a13129ecc51f0b19220e3e880e3099a15ea43ec8830dbe21f29ebc51b0aed4f563318576a7a71c0489553d18d7245dc2fb53cf82f604b29e6c73b04954f2e8bd87fca793114c0f753c7921e27d29e2c7d711bd4f0e38984c4a7831d7c28853bf8d2e4a828dfc23b237d24c64838930a77b0144390822ea76f146c2ba53918d164eda9aac36f07e14bde33088c6a5e34b04974c04f09894b5e3eb847711bd4ace28c878d0acd4a96052899b920e266a932c4d70a19498602080450c0549560c1923f80ca18f2911c7d91039480e26b850ea3e705f401351e59c6e47928ccd1990ed1476e20693908f9f1c143e751bd8d2249528d1c68924c9463635392d6a2fb1ab491f51758d224a928b3c6a725d13ac635a917c94af177c8ba4a4b91164d52522c68524c1290e34b92f687470ffc1d14a418b923ac251fc6a725e1084e3868212946b) (q (ReplayFast.packedGroup 6 0x49ae979866524d559be0e386b511621a8c34053fb81064feab36d0e7091a434295ed0d5220a0e6c80b526790c2499a830ca4911813fb624f84a325793b0632686992581325e7608c9704c209b47f6502b893e1bcc37086510c064b040a9887a9e131fec2ca4edb851e08aa760cf0920c2094c8154a0d9d463b6c5068feb04ca3b02239c47311b659ae30f81dc887f10fc3405669abb60bcab33c6b30bd21284b30c8952cc105862e2849f0946058276dcea31db63ffc129903aaccb1a14ad890bca5a70a44969566385225922b30c1790c794e469c891712671597e0c083f8acbb432486b838d2031596e16a82cf05b242548368f43143b02cc50e565984320eea9f1c5b527c549962e49264a2eb1a6430144318bfe131a217c4310cca10ba64cc00b02ad3246322917491931cbc3c086f69187230c32d88c8991f1ac43578c8f193216946484c8f8b5216e46475295836a4a52a02c95714c25012b2bc3c30e2e546e1dc884d10f138c6b218dfd1c0d389e70396430166546cb274e079c62381c71344c980961c6426456379a6216bc692522d93fe42f2710cd5b0fce34fa6e5d6371b9538361048207089d37f6059951a9b731e2c37b4dada45a0db26d5c83f1b5a37f470682611b5536b67108dad04aa36e2710c25304da3882b2ac0630131594eab58748aca3125496a88de9c0f0b1c703564f9cbe38c416a8e06ab7f0124adf564d8dba08aab25c0b30575592638a9647809208aab22c7350489590e6e58e0705a638c2b20c91d12dd58fe3888766ac7b0704954563b8e2a0a5cb1cc043045558de70382d91cbd38b61b7848a9c2f247c4b04e158c0a2e0a285c50b013911ae2358c1e9c0711cc66c4dff9c0638b46ff82511c29380e7018dfd04c6385a701c257049e380ab0ec063049158561b3922d042d342635986b52c2a587468456358e760912b17c06904853426b0a86b30d6a302423d8d089b6358bc70a8db104a637fab17d62f049e09646d5562f9b5a09946fe4e4d808202726d9ce4d2c5e36cc716825104d258d2b17ce4d049a37fc701825704de37f4b178daa9b670934127826304ca385cb178db2ac6b09347268e152c5e36c2b19c063048d58c60318242ac5f018c39a82469c7738ecb178dfd04ce3882b17c25b049e383271dcdff1c76095470a562d8c8e348ab15c41907e958a6233846108b63002b13c44b07ee122ab12c24700361bda94ac89d2529588e12083f6ac4311e42368c08ac3f12241fa446b88d63422b0ec46f08e2307ab0dc28300c6586639d8246ac2f1acc35a8488ac2b1acc35a846508c6115c607561380b208e2b08c6b30d5e240a407c701101e1c9cab68210ac1f1c9c3a5560d80c6009ab05c6af0d6a07dab04c7af0ded537605c8800a22b1af435f86590c1a15da85ec64129b942ce62f8c5b0b363162835c73b239539368358e4d1c5a099c70150838732406a835d06b1c7609ac6ff506b84c609c470643cd879a42cc835831921793f660a08fd8879b0f3488a830321050f3617f830d211d0f2e1e6861f0795581e017912aac0b01bc034858eac071c1cafe9601a34a1e7aaffc7270e0255b4afec0352255264e2018992abf71f9c46e55f9899a16842bb55f78fb2169c2bc55f5909a0e12acac03f2b2957ce3f884dd0b1957c634f851f0b8a1eccaf7c4b90ac157b63519436abd7141c3898045098d57a632385a10d71579e32386beabcb01a4ac355e3a8da15d2af0ca5d14be276c95f85750c1a1ae2aefc68b25221aeaaeecf391ff20b6485255db857a0b0c05982fa9dd31dfc38d82e70f91037e172804901bd3ab6774900d1fd609747564ee99dd209441348ec09dd33ba41299044ab571a8435191d09d6b004400f80d69d473a8c133825b04e63a82751cea304da095475a4ea3ab563a8a8ffd1ff01b1576638f83b310fd575e1e195d5824e0e22adbd5d52b6e3cc41678f20ab6f0b44adb55d59eb2405c166907aaba7003400e8158aba3002c00b8158ab9f572c34055cd84aa096c7fc55cb83c602dc07a55c9a1d641cc1688f50ab8f088443983baab8b067404c55c38032006c98e55c1808656fe38d822aab7b000415a53d18c824f42addc92f141156e6065811aab6f0b647f855b58092089aa86d50d129d56ce898942aab6345c40ea53eb92864faaad7c785057956b60458026ab5709847ef55a9851e089aad3ccd11a260d7467b55a5803a057aad1d1312ae2035a114c71b045151f6023815e83af1ceca3e41cf839e19740eb55a18e622262acfc5790cb21ae2a8ac75f2a29567634386b8ab37232c340559981e603c401355978096565605780d8ab27215c9625591810655daac7c0b301b1563602680510c05562e37180110dea055c43d92c6ab131b743fe55878496224c39d88f2a9db53b435d43d183fa08041e855858cc215d2ac1c64d0d3255f4426912d2afd5606326869929b34b04a6c92c6aaff21ec38e8602aafb4b1c960812729b3013c0ab513788f2536489b557b80160362abcc73d049555de06585af022955d62938026a477193c91d5573825a009aab8c0470096180aa95c0492a5555be05780f8aadb1d2cab5c9f912c555a633d8560aacf1c7437b55658c5218e428955638e3a144aab0c6ed10fd0fce44583f2aabf2184522555da96612a29e7c1c3279d00260638008aab7160c2ec5559807e) (ReplayFast.packedGroup 6 0xd1e5ef834716dd5ef698b8492af770db43668216926b24d44c457b98682124abdbc8d711f94a1e20c9286af6b03240ea57b387f610648e5569b869603acb4d57b180d203d2bd7c419048d5eb6ab880d8af5712dc93095712b1a014abd4c339251b4a340ee548d8f261a5c06585b503aa251c4a589d114a65232bd3c62b0d015e968b39272af472284b5b88c4af430d2c0759674ada7198cb69579f89723b02a2bd4571401526e43e867b0cda526c25c87170ac15e7634486baabc7198426685a12bc55df6bbe8904a947528c4d5579ba62e27b22c0c5810c79487e301921f258d5e662318492af2f118c0ef5795a65e0752a35c0eb0a3651ac0ea5793a38a18f2bc8c94b13bd4b0e0da92c2af1f06d423181dcaf1b0d1c24b54438196510c4c853d78b364f5abc5c7f32ef5380e23c8e02af1324bc4f6570d883e5c32bc3c1772df55e16bb586809bc3392c71581091bc15e0e04b9514af03225c9d74c79868a31e2ab1c657012e107c10c94732a360f0c8ca9562aeff49840d8577d91fe20bcbbdc89508fe5252bbcc42b06ba0e0c85f577782f210740d85775a92a48dc226577382f2025c20e9178aa871a4caa1577190e621b437b5351a6a20c92bb7c52526395db626b85c70ca65394286871d2e8e2352ba9d1b72ea61312bb5c8b7232e1134bb4c7890a515d9e1a58496a2db167c8b65765866e045abb1c0fb1f515d868bf86808c2f0dbcb2c461381d6146c34986ad0382116445081df0c26253c30b89caae7b5cf42a0520b8c9a482abafc61b276d5d7632984d70b8e143abadc219084d5d6611282f2aeaf14348f8c4a123e15d562d7811aaea71c6417949d5925e2752ba8c92502315d3e3c6853cae9b03a419d8925022d5d2e20c91beae931934ab896fea9cb171c26b865329ca5acaba3c7190e1e1432ba2c29b08515d0e4d78494ae831d0c15356ab9d9e045a309c6ad0a3603ac2cf96ab03b6184c4e5894eae7f1b1c745573d894a215c760573b8ebe2112933c13b24cd5ce638787609c5b113c716844cae6f21c496356af866e5aba3d8c8710f622352b9ac9d70af95cce28d89d71352184c9db57318dc61bd443d572f802e08ec0c1972da3520feab95c0492da1528636d94a0ae53402485f83931f915c9e37086f310f55c9612584dd0e761652b91c73d04911f1636d87c4ae431ba437988992d295c7e37186eb0ec15c7639987609e131ba425086ef09463c22b8dc595105e163ab8cc0af2e295c5e0bc83f88f970b8c3e5571580be03d2b89c3f907e222441c3546f80a251bab88c3b12e1f01341164997932e11e41e7570d84320f0aaebd5d707755c2e05780f4ae131b7436f88bcae0f049c1c35705912e22443d65703aa6e46dc760570184860914036873cadff193490593db22e95bf605f82c2adf7136c8f456f98efe0b02b7bc203040e0bc22a1c20906f6470229ec53d0cb2150ab7ac43905e559ceb398a4ea78713fc9e156f38e3608b23e2c6e50f8918a6313862907e95bc626d808f0a255bbe36e86ed10f55bb60758576add7017c04c56e9934610cab73c6dd0dda21e2b72c71f05d6591ab71d0e1201e09b477556e187e20fe40be8386ad7b0a8cb5e82aaadbf2134b6056dd8fa24f8aaf0c51b0b361f9caf088deadb7136c28a559d8b365672b6cc71b045d5b5e15b844cadab46fc01356d38c3a15f2b68c71f04595b3e38b8878ad9b1ac426b91e8a8bf517c15556cba2de4a82b64c87d1f9d5b1e11182faad8b1ea437b545fa8be026ab61c063013945de2d684a722ee1ae2b60c71f10f5465e35988b7232e1132b5fc5dd0b195af6031824aaac31b74ab05629855e10d266ec66503bd303e22f845919b9301eb148c07181d5aee0e092c2a7d31f64aaa93e910395ae62da87d92aaa4fa49f155558fb25552b5bd34509255ad6005800d01e95ace32985c724e15ac636390e6ad5f03a4231932703c15ab61a2834118895aae28d80eb03b650e42bb56a9825e215c1e156a7a68a125aa46c8c70cb65232b52c89709ba463ab51d4c529fb194c2e384d70a1a145402294fcad431b1c850569f8d8e43e2b4ec6c721a15a6e22c9674ad33274c51b56978eaa1d6c9685695894217a431e56938b3216b45eb5691852a13fc029568f86ea5a360b9812cad1705dc0385689841208141fb5687a13e42a42f88fc0ad0b136c0384c0788b2301a8e8c5150a1e1c4c8e84a7d80be00fc04e4a7b94f629f4013568391be4c54aaa568187860ee44268388acff22544478384973f116c22a8b9eaa4f1a34a934c0788aa116c6035625840a5892407c267101d36ae6d58db0ac070b64b01567d8d1653b292dc86124b54ee634993b893231a544c854f182d653c28d1c86123454b0e23192c2ac431184b10567b8e22471aae2c0412b894b5e44592d6a7a31a149e85083873a420aa9ec2c72a7952ee23f94baa9171a2ca45451d893a1472489c49d122549660da925888631c742185679913a4a12a73c28329cd037e05980deab53010cad4545581720aea64ec47d19392906322945484271acc52041fb83f6084a508c037142159de42886ed0dce1ff442988f2a2eb19348ba5537876e54da300c64f0c0156163ea958511b959d694681deaaeb164c2c884df2ae959ce5198820a3d3179c8f454038d0202eca015287912a4a1ab38c06509f2138aa8dd51b0785)))) (q (q (ReplayFast.packedGroup 6 0x63b634385b30d7928de5178a3713ae4afc35e86bf0cb218342ba54878d521a1ca4358eb8a36167c0768579271a4daac74c46527894fee2dd93fab1cf025cb59583b8b7260eac72c45d254d638e2e784b30ac2158c41a803f0a21638644a88f2a84b15ec2bc861b284959463f38465066e594298ac1e103be187430f86630cca15f498a88e0b1bf13ac25458dd88722002c6dc3e503ad069e033806b0c7a069c21258d987020e0c00b86e7049561dec3b8d250b7635328dec1bb2379635e23093252cf1635622f816f31a706d4946536786964d9ca89525d8c1e4972c68c467081a1242c67c77f24095386a7083bcb19b018c1418246b1971a2c35d5863827245f2c18c3ff091d567e0f081df0c2260c2a31c9d701fa518aa6fc34529bd55564a9959f13b618342bd54398d121af29eac5a927aa27f4a1c5347881a4d1a607c59d2aa9301e6078c06b0bb0724c3156fd8c826172a3ac89128e9549e3219526acf720a4b3d51ed8f125bf28f5c3e5087247ac8f682c2ab47179cad1558b8046562a9a1c16b26851f3e0ff87ceb19314843c558bd8d125b2cbce4cdd88f633728b7c68922dd11ce0e0928901fa229423958b190c23442c1ec6b33079625e0758fa8addb147c4588e0d0f6e1714c4b984511aa1c74c1b515582de455266ec0fd19ba62c2a1cc0eb0b5262f435f865d0cb218340ef94392dd9631e05c97b0b18b11ec9828cdd81d23372c61c7f32f4d60be6778759305d5ef6bde8a08b183507cc5658bf850a0d5aaf3c5b92bcd62f62d486bd27aa27f2c5dc7bb0b9e159ac5cc4d90a194e6e9cd89aaa31b03f494488dd11be1994b35461988ce26ac4d9918d25124afca988618b16f2274c5ac3ff24f962ce17b96f305e162c694480fd08f6186495658af85ae3c82c56c9fd0d794a5ea6792970d7962ae251849f0ad1150e1be8542b15322744635301a602063a789cf1302163e62c53c5ed0bd60e12c52c4050929628ebe88864ab0b237c30d9584a7e757ec52f80ef27e5628644e88dcb13f51b42bb589d89ba163ac4dd17b0ff5292e2048a4aa2ab222c8aa5489a912297ac4cc47b2bf5625e45d87ed2f4d625600d8021094203d42c753d593ae03f407581e103be18749ea589382ce0782a79c75f29e55e9e358851f0b8a5e9c9ec589181d20cdc192575f8b365d7ac28c41f30a1623e39b8898aecb03a4bb258878eb2621aab2c6572aca06c2c46d1950555622e1998118b1130ff41fa58878ea61bdac32c87111a951e644a9689115611fca3c844b089a0df41fc878530c9621629180c0b1071eec2b385650a425bf417c82f7069a4722c40d80b10da1bdc439980aa9c717a4a71587f8fe653a2c3ec7bb0acd6136c268a5eb0f7067415454e1a9c20ee2c3cc5a91a4161de2dc85bd1a4d61d639c87fcb0e7188c2f69871b0d6009ac37c5690aca147c2ed586da20a41fc16590a8ac3f05e420e961eb0d7022cbbb58698f6e173c2b058678bd621fac32c73b2762452437b851f11aa1c742b4586386f65a32c30c08d22f1617e28f8590a8bb1f0c46a45ff8aca159c2ff945ca2df45bc46349bf926626fac2ec6850be5616e2f685eb0711616628f97a70b29615e45098558f2a231ac29c51f0b8a159ac28c09722f1613e03981b0b09b4afc35f584b8b9e2112c24c75f0a1953a628f94e8aec3179c358851f0b8a57ccbb053318d624cc2c23c4bb0c056116358851f0b8a57cca3d87b30f4e4bf2c21c74b095261064dd8a16a8c703aca3154078a3e1704c1f85670fa2501a98dc1c1263560fe28f85c1291d60f628f87f725f960ee0418118b07301ccbbb58378d6257cc97e583583be0c944bd8952aec357c4bb058338b8a147caf986b109ae506c97e87b3096251ea97ec6f722fe4bf2c18c65d0d71567e4a980fd13b627f4acf54db8a3e1714a6d582f8b9e145298dc0e9263560b628f8212a8af1684a2b95e8b0573c14811825320b960a6317817725f5609e26e863cabc3013c28752cf8d0e578294dd2cf2535609609c85f6b04711bc66c5821a58e182432791b6ae3f5c7c8b4581fa4fe6076c008490b037049cc0cc04d02bd605e3838210a8f32254a3c4431809e10c2c0ac23b00e1604e4d992bf2bcd60468b38492b01f16dc35f580d8d6e240a9edc60327b64b1aa34c4cd2bce27f44eb9468a93b52744d9580ba84e519ab47c1492d1d60260b7845f03c1601e32b81512f555fc644a85ed024a049c9cc97f0a6f74dec963458582f2225423f9805292a1acc45885e70d421944b33863d23c61ce427185850d016016104820507f5600e20f82a6b00326b44a19374981f119c60757ff90ea482abfec85724155fee20c81d6aff321aca3a57f784765a12bfac209040e111a99ac87526695e3e0b3978eafe711ec0ef57f1912a11fca4a83fb27621142bf7c7190e2e4b02bf6c04702b15fae34b87992f9e5fa699788c6afcf1adc48257e590ae181abf1d31d0c795f863ec8324a4cf1a3c93357df90de509abeec83f12095f6e02f8026afb3124cbebc95503a95f5606584a714ad5a3e0e4968ea8ff51fc2b157d3860610d2be8c6d914755f3e34a80cf03a9593602480b305ca593415f57cd86b610cabe5cecf02315aaeb5581deaf93235c47f56e993560d6cb744935823e24d2be3d2ed11fd5f1619b8118af8720c447957c190de2152bdfc701042d) (q (ReplayFast.packedGroup 6 0x384e7158e29078e384a73dc80b102a39eab46c05f007e5a32d08c1b5251a124c30f89ab135a4a244a19a0fa6ea236ad06c8ad284d682e34580c90682648ad04c1390be94c1e98388c6ae7b251c4a589d114a6231c46186612e795f3ebe786652a8560963489824a7c3279c33293e0b40f04dc2069a07039e25144a192dd135a06240888496b40f043c0869a05892e4dc69b88188b40721ac458912d089512b60628907137212b2d00c03f013667fe00a80d8b3fb1a4409c81d0b3f7321c0e7516d8d2a032c8b659f98d421a02cfbc94112864a244ff88db33eb183c35d58598d466162cf9c1b508ce07544a080fd251252b430f93e6b3e302440d859ef894a61bacf6c0e92fe567ae223844d039257d2cf4c12f2665648ec9186bcb3cf125c08c83fd309d6796071810103de114c24959e3917e2412bb2d4a51d9e5d92a35c1b50196167ca3559e1a63648f4a8b59df8be22312a52c46329494b3e23292ceae874b74ba159dd925a26cacedc6112f3967662ec91d0a89b1a8c3e1944cb3af154cacb59d58b061fface9c8f72d661ffac94c0e932515c3e38f970eb3a3082410283f0b1bf1bfcc6f59cf838e22dc240844cb39b4224189905eb05767347f4826130556736105826d3055672e34f84af0ac16726c53912d10a61a02c7cc33331f1671e19a87d9064d671622b97b8b38732e4c58d8b11a35670600c801f01f166fe104820708a114e62f5838689df14e440384eead5b0cec6a9433fad5a323419f834318c166f64308d7ab37366e45ff59bb817603e2cdccc3f10c230cacdbc6ed07113006231845d08ae3002490c92101a159863599660b36b23ac31e4fef85a23fba9fcd6e727f166ce6ac8d4910c2330acd8cd9f19a621846c959af88ae302ac3ac63d22f661d2cd6c17902ea1212c14c173305166ae4218354b3530cdc0da80e92ce954fe23381b5113a49fc30f924aa28354fc8a090f7100e43e2a9fd0fb2202204c881553db35254fca9e9064b3533fe480b82cb1fe1669e91e9386a70b4e147e450bfa17e0e441cd9002a17f40241ca90bea70b4e1486c59a5811a024cb6bc02723c65b5acd1c7ed291d66861ff924ca70f1a449c3599f8b1603eaccec6a30f864572ccdc1e901f55856c20874ca44f489c4b782b50002001cb0a522792ba261491354138346010414c96eaa40f481cb8050258e0e0b64afe5021a82640943829020a8271c34383911691b31f9c076941311b152de34b80cb315229444a489d3296e0752c46c091029e087cc4658558d2e6152cccc5b10d79665e3cc8f58b32b268ccc854f5826e53d2cc9c15f036158a60dd9628b3232284b14598f9142453acc6c3ff0921662e323949da93a124abe8d7d110cd662630d857cb30f4efc097835b10ae0efacb1c89d32e54fd69fa86f6b0bf170cc2f5287a50e658acc2c88b08c2607acc1c8a532e5660693c997f94c265f698b9976b2f701bc1235979855a0bd2cbbc33924ad5e36205978ca84763fc4fe4619935618648b392890c1e508acbac7d7231965ce203927cb2e323b471954d3a9a623cacb7c467231a4eaa89fc62f0c4644facb6ca4931511ece3d986f6a8af191c2669456b2d749849ed59698d324984b7f5967844a1f0417a996581a603540135963b1c2225483583faa97f126ca5f4dad8d961b4c6d68216b2c323b43ff595f8e6a472a6dcc5e90bd619d433b8db8b2bb1c4c263595b89fe1302bddc96f12ba2614bdd520787c2481acacc7730569655e3dd8564b2ab469410b59539a4a169469d5951802a003404e50cba1963eec80d83972005432e8658fc7072a3f5a865c39f0726432aca7c015001a0262ca6c03b137d652e42488510781652608f8146b28f211c1b559458e020852ca1d5972b2a143aca0c6c7221d64fe0c098e10cfe07baa94c4072a5164f60b781e0a627192c989593b8cae47c4013808d0a1d4fa63c9833927d149ee02f956ea3ef119c66e927a932f222c4cb4911859e47da434c11f0be2211c0a3891110d126fe0a389bf095964e61d7912cb26f1c4443d59358a4a1652c99c017003a03e2c96c00d325964c609281ccb25f1f54c7f53f1836a4fc435e592d817262cac95d1c9045a1c542895929836a11ecc1a59278b660334c92d8ed324756ec08b5921a4a6482ac8fc8b72662147c31685670b065252c8ec9651302584c368836ab23745c498759198086645e38a822cb22b17b42f3815eb22721341c153eb8d26032c9f59516ae1f0edcb8759118df61ca427688130e95643e14c81a90131643605c82c2b21716a4a1c5909a67e482ac57c00d01f15776aee98aeaf0b12040e388b70d665e12279c6110c3a13cac83c085320b16bc7795903838e22dc96594090899561eac395e502fe07ba9a5c65126955eae32797aaad1b02bc04c80272e2a070cb465901a196406c1c690d8b11327f450489a3262e10cc248835b31114e6e44e8467036a4a34249861f273563fe4eb9289284963f63479862a4b7103492d57fd8d2e250c524930f2ffa4a82c7dc941148e4c3c9df97fd825e5ff2abfc6510d3e55fc96458f984660c9abafd28913ae1f9cbaf88d8b1ef16342c884df01e963d61d996d09fef3fdc806825b1fc55776c7a95dd05a63d62c7ac2d905aa3ce2c57d017315e5772c79c73d295563c644583d2b1df1e1c15e4931826e45f20a2c9310289) (ReplayFast.packedGroup 6 0x2adc32697fd3562253c95a8a928fc3101c0b5930b34ca26b4bfe8ae68fb717a425086552cc22a2455b81bb08aa07c4bd08a928c2703945798ad115be2c042f2d97f3575039656f9acb15aa039454445e395ba2bec3098a9281cb23e40724499894e45b2072d9011606004c01080d903761334354849f0932006c5318add1602146c2cc869501962644a3588a512822a4c4eb89a92e6607c42bb85e30bca375c6e687e10fb6026c53580e50e0a01f46d24b039072640437786e1160623ec3e64b03b20206ec3dc8b030026008406c8add0d2a146c35485a51322032c4a08dd11351640624f801309460084c805acbb5962b52d14c45734516b2e56f8ad115de168432386bf35932824d63d317350540ae34f902ab58b17a425086512cc16b0e04c850eb583173c3dd99cab57f45d4a9b8ec0b27f120cc9f59018d3617442b099010ac5612624f84a10ca6174cc2459018f76035ac45c0ed31153e1e7c78f87062a3ee28bbc0f903dd420632091769f6b3ed482b8313210142fe85f9900b57b52249c94b03914a22845815abb88b66aeaa43c59b290e27f4a1c5abb914a1f5446e5ab991626ad2933c64524cd6ade3288602b56b1ad40e394e2b5671a648155919852e6462d58c6b503025a5294ac47b25296abe33b86710c796ab63b787070f3a4694b034d1788ae345ad55c7d91a856aa635092c0b54f118c22b8c41267a3472b62c7b52d896a9638b86f6b547225448151ef8dfa13ac8f75699a7c65a6429f5aa183d25c52d4fc2df1db56a760a9923a939316f4ad844cf899a133c4e4557b815e55ecab75a9b82be62be00598aeb533274429d5a2baf3a183c9f356779d5209647f25521aa420afc3768384a6b759dc1c252998d464cc2941d5e9099a5422858c40731c92c7e19c9a788cbf11b444592992725188632f862119522e0c64681f111f623dc3638b1f1955326e4d798e4963f42c49418461194a2c7c1a5935b1926125464d89ab1362135c944892b34566a62d45c16b2e852c7e9418b1f194a32ac0b5834b08c24112941c407163d42c64458caa8cbf42c4642462197f242c46548c8d03e63214d4588f70d8e2e0c22f816f0d5a1efccd0895312ae32ac641892b14c2222ca12924f2506237c64d8ca10cbe1f44d4c84cb09ae18843218c92b5334f642c99a8d19296a5e2da9a62ae87020c32584072e86063a9adc34b08c256149ad5a93a51263a2858cca921626a4ad4ac13734096a4e47b8caab523145428884b323e16a3e92a926101316a360719146a137094484d5a0d90da6832cd4d15333d942c68588b1f191a11945c181f133522fe2858cca9191a42c4d46846517f22e0c0b398d2b1476094d04870931456a3619c9a8aa16342c4d45c8fb194942c664690b1267a1f5c232833919166a264529a78a1631f5c402818111ae1a743579a89191a119419c85bb192607a40f1865306aa38cc858978131356a263eb880511ae3234232833903d20d54ca099d521556a1e1aa909cb50b19f42b05299a67605ac1ae9298b5070cdc92b5a6fb4de63b28b8c0cb31da45c40e75a81b2065042a12c5ab28495d962d780cb2ec9561694489d70faa16acac25a7f8cca2642a12c467284969f642b934aa84b1f54a1280eb262952de3c985b5296d69eea019494b4f34c9446e5a77900a23f2d3ac40d02764dfa97ac64b25e969ce31b858cb1e75634a9a534d8d224d328a1c695019606d4a869142a39f473cc795a71880e3b32bc4c1390106549cbc495b8b4c706d40749a62a47b06d4a45923d03b969be8b88990889311242285a6d815e63daa87c6a32a1d64e64269938949705ac5255145a63e4512969d2d3077550fe020943ea25302bc8945a6b812e1442d34c40734cf05acd32c9b5256e4d62c6fc03131bd698e19d80cb2d5569863f5878ab4bf020c26680ed0b4a04649c6857aa08b5d0c9895033a08a099c8195a5d8c8617da0edc1db13fa184435c5a5ba4763252d2cd0351f2a0c4c8325a5787ba58d2bb0c69f2ec124c634b8930b4ab1f44d29c5c9291d69463738766a947528c24758638d22618ad27c5352c05693634a946aa53f115494f5533836a54cad25c33734931f9cc755a478e1e208c3e341eb83d602dcd22d8f701f54f0e2a993c2b487163c40157238aa60372900c63d07c65c8a4dfc04b240102ae0ff80ab00ae241a434c5f10e0a047c4348799137d690632892c0b47f210c4825a3d90860d628f7c03b23dd066e030819b013168ee04d9a39802a035a76dc0431db5610606480cd179d1d3ec20874eb46f0b1406e5a3592aa65dac52c345314913ce4d789c525ba13cc9895a33836a5292929c21906de106422583bb1136494ad18c1b50d166042d17c153241568b6bfe89aca31b119c8c655b18d1606ec06495b10d7950964ab8a6112a6276c07587d528494c16cf69153260968ae3e888deb18b29644a798c4b45306ecc4454b38e1a12aca5981fab44f193c04f54fb80d203e203ec07d29f568960fc81f702ea50428abc45f080e455ad11c691027211648be5a2182f618f2d0fc5bb29ae03a4492892901fa271427981e0a757119c23993aab43b07049465a1b99ba2494a6b5a19899a16942bd53ef8fce4fbad0bc8a511b9508ea1190bcb3131984cc45a158a3257e2addd5bb29bd09de1198276b42756ec35e581380e65f12714d8130929))) (q (ReplayFast.packedGroup 6 0x23b4363858caa932254358966127321ccc035973901ea02bc05c82f8a5fb07dc35898490f5e170c34d95490b1a63dc34088e709ba007c97e8488b09307dc35886c30d021df445888ab0911470e3bc91c2a3bf260c4f883690d9a1e8a220c6b131ee1cbc340917b23bd10fe220843ea3eb22448fa584787ca6362c1ec12702b145be8b786bea973071ca5c5751866e337407497509ba30d0c6e844ab89d612aaa7dc0af0b0653eac12c8332ab518662338618b0231204c81580f815e64b29f8c68b27e14fae2d993eaad731a8cb5c569b86765a6a81dc03d2075602e34b98a8aff302e4d5057f7916a6982a59c03d29655fce3229a08afe31934cb449118e0e2442840c68721011f3e16887cea3af0b9c8eb57e98ef2691abd0c64530495e5e29299a2aed32124c9b554989465522a52c8b92949521e0c194869e133c24072566385d6598aadfc2ef2b7d02fe05f97689fdb3fb4072416182c20392bbcc337065a3232a3cc8f528f15dd645b9774aedb0e2cbbc576b8fea60f2ba4c6a331015cfe351980aa38367448e0573382465fc2b93c66b2ed55bb634e976c8013126c00445ff8d4217fab65c5e930e55ae60b096ec8d531aa4b99569b81da5ae2b48c29f2d21265e0b78996a32f072c8cb47cf8ee61f3aaddc6a330d15526c4a80e4a9ab1a3ca6a550b8c8e603aa52c8912ff1521e04797f6a8eb1a64ba447b18d421ec2701c4671c05510e15181a90549293e2d9992493a31a544e886630cc25fa44c849d18d2a032c29f944313a2199452788c6a8d7032c3498943149226440e78665025e6482a34d5bb147d518e0da97b4a7e707043449810a7bf26cc95f9512a76f00fca4b509b917251d282ec29531e940ee386955d03f540ce90381ad0851403602683b1044d3f8e80682611fc53ffe66585b519a53ff634f98469fef3fdc7ff8ffd04b6408a7ffc255049e42da7fbd05d2072099c7f44feb901233e27efcfdf21363fdc12b825f1ffd3f7e7ef903304c609ac81d4fdf9fc63f7c1388feaa137093c12a909aa7231c1cb0352b58d22031c09f81d0a55f086420f82a0a32b03bcbcb517786de596415f512188f64fca815c21923292b565068ad49baf284c4c583689ba3032408b4afba2ea0ed47604adfa5820edc3014ad5abba3112555c49f002600940ab97270c0d2a963509ab894d71f9c23288de931f06d40ef47e188c259e453087dba62e4ac2379d50b135d1bbec7f98ac8dc3166c343860f0c361ae4a3693b68bcb297c95f990a8bc70cdc9b7449988ba4aba1f9c0ef2fe503de09c952881cb2b7c0728ac101ee0fcc24c84a30bd207cc2f1966f0d366ad445b88fc8bc703dc5688adf07e61264579834b0b562a24009802115ba036406585e30ca61b1c24f80130942006c79e850f0a1a0a7404c45e395122b7406580130042036456f80f707e6126457985ab14d6006c56a809b0bae179224cca6b1512004c010801b3202178c56e80d915aa026c065859f01065cfa1f9c1f901ef03945608adf07e603dc5498aef15121a2c2d480eb27e22a240ed87d102de2adcbbd87e71601076e34581b50b5203acaaa946303b503de1f98a9315be03ac00d802101ee1bbc3748ad115120cdc0da94a512a6276c495936b15ba640457987fd0b561f647dc9a190b9a2b521f9c3f303e22bba1f9c0e5158205d40e3802100360fcc580848122ed0fce56f85a901ca2b0456881750d6a128c2f488d70dc22adcb9084610c7e195c32886bf07e62b5457389ff15f6273cb378a8909322b72370c0e51582008400d80f926791a0e09788570c2517960418e8a8bc7127c00984a10036194cc2485d335850e8e22a97d881cb03945688adf07462b9c2f18aef0d0a2a242f28af30b4e1af44fe89ff14124a244a19317357626d45808a6b0cae599c55b845524e517960dd83a315ce127c2d496650186032c0648add154a173ccab45e395be2b442f28a6b0bc61a0c57945e391f664040f885e28d072a240dd81f12d362a4a2f2c0e50ca62b7c56883a315ce19142f288fb15e62a244da8139344625044a28a9325124b74a948ab735622254d5d8b008bcb2b440728adf07462b9c57d8a890d1e22842ef86a9093e128c0dd89b51282252c4d48a530a362b7434d85cd2a9215821d1c49f07462bbc8ba8ec1025e215c2f28afb1512184e34b930f1296294c95045e59b4a6acc47b88fb1602179457943a38c9e184c54481bb07462bec81588a115ba521c2cd860b27d50e8e24f8a890d161bbc37986e90dc21a84927860325822aac0978857257625044a289432512263c4ff83a3156e6b1458086bb114a116c30788da8c2729ac327849f00260094309812f0d061a8453192c08d07192457d86892f3a26dc54446138c9e127c301860715121a0c350885725025b2c57d40e595be127c07286130fb61f843508af315de2b542d386471bae29acc0789ff12862a243459391257637445574dd78c8e127c3288a890c061a2c09789b7301d374609793de8fc32b4430980e515be2bbc5798ae70b4e42f4cbe8a0889df169c85e8a01138a27fc4e786850c8e133428d84a709de51a23edc61301ca2412309c0e515a22b7c3098af30fb61f826e6c6c72241369624f8013004a36923f0c8f70fc136968ba8ec114c721d40ab47e1951229ac57d87e1156e22545318ae7160768d44da4a638fc2) (q (ReplayFast.packedGroup 6 0x122424586550d825ad422988bf11f622c43108357083a2e548ae80b9016e1f0c1768e2d02be1b44364408983d22f2c245848903ee07cc32a8001011222fc47d88b111a218841ab841d172a02bc05c80b712ce35dc227408983d2666c00081f303ee1b1c4c288571796122c36186550d620ca422980e301121df4460891d1a92247c619491d8d2a24745268b57184230fc61e89eb14692d5e34a83292736263c4a78751187a35ca526c6951836263c4a78b571a512476194891d1a5a307c0da80cb0b5e5aaa48ec6950652293448e8c3c949b247c612491d93c603f44c78c4091832fc44608b7d17662efc5ae85af069a5d440428b6e91832fbc46080fd25124f9c30f81e116c1230634689e3187a2f123bed6b52902215c19480e306aa0d5c5ca80af016e2d643be8a4d118224745dc4a4d97c62d745ef8693113a293248ec52b0d1a230448e8b63178e63145abc75118792306346889d118230f45ab8bc3149b33743c994a8918322744f189e701fa4a2452693e71182187c3c981e116bd1df62958bc917ca2fcc5f685b5094e1e4c73591170e2e1df25acc69516b22f3448f8c25186e124cbcd8c3c979b307cd4b8d5696b31a542958b5918222f3461e8d47352e305a5e6c9e313d203f4519898f183230743eb93e296b32d645e68bd1ad6e28d25e6c52b123a2f344c78c23019616d47b24bcd92a624ac8a34b778c8617ca5acc52b16b22474d4b8c3496b34964a5b8c30811307a4b5a999b000207cc0fb86c7130a520442b8bcb09161b0c32a832901c602245ac835506ae2e5405780bb28fe114c5bb84531746247c6164bcb83d207dc36386c303e61954ccd88eb1da23ada5d1cce11a0211fc69c4b7796ee304c69b8d33036a22749824b7796ee4b0c6154b77913a496461387d734f12d6641d88f928f6361c69a8d8524b230a2044c1e92d6a666c00081f303ee1b1c4c294810d8602241268357107651ec5e74089b33607a4b5a81f70d861b1c00081f3130a3cb4a4088570caa2ddc044878d1e6a0d5c8ad8ba316b22f2c5cb8bd1175e2f3423f86430d1e16ec5e99751318a01cc3a8935d2eed3cd61a6947b16d902260448b729e5b525c5bc851f28fd02260f481f70d8e07cc32a800133360d3404480f5172a01ac2458b9711da4f62044c1e9333600040f981f70d8e261436196b5015e02dc05d947f01122f4c5ac8bcb17a22f34c62889d0d1e41825cac41d0d825ad4b8a97b12eee0a9c10c815e96ef5ad45de8b9516d62ddc28f947f083a02bcb8c82eb2f620a9a4c2c6571306483c4c245dd90861772770c63d0d0201acae54ed18d6219d490c4ecf8a6e39aa761c58d03d6246a75bc8ed03d60226ccd88e7123623b40f486c70b1a19d40444c478822311a3e7ceb71d861f3c831831521191f3e3e79085062a416a761cf2d062a3cd23e7c7cf1da204348454eb7a236423c7b787cf224d3abe36d86dd0ff539b629a8e6c9d4b01a4bd895cb0176246c2c64e17815e5ec26c1cd1318725aec6a74d719d9e535a6b0c5b90b7a35826afc01b004203d261ec6432641259e1aa81e905f2631c4b34c119a3e349c5d69a9718212616a4792710a4e5c524c1c657012e49c24b3c35706aa000417c97f9054d25762da85bd1abd247e0da9674923b2fac6c18c3d1ae206d4bb2491b8d6218ac2c38680923302e407a4001907e0002485c38b21961b441ea84228da34e148418fbb07363f5a366cbef10c22f82364cb8f1ffe334c6659a6317fd1b0600b801d01e90226044852701e90226033806b0d8a0222220c7fb246a487211cc71110fd022635899b480030d5c148829b053a0d54ccd81e903e607dc32a8001036218bc03395cb01ea02bc05c80bb05f21c3c8e192fc800355240f4835705220d54b5a999b000202bc05c80b701760be438791c325fa19dcb9c8e2d322900060f481f3032655240fb865506ae0a6c90d999b30e6054c000862d2e724bfc245400183d203d4035954903e607dc32a818506ae0a741aa96b533361ac431e8733000219ac360869b231216348e888f1246a4662000c885071603d4035805500360064215835705220a6c14e824d06aa0b1490d96b50652114c071984911d623f4910848b117e5c14ae39a0d078a61a43b086f70882163427291d10eda06cc3e8852b0d920004c1a4007805e083c001ce170111000611c86cd00060d9c003896f056a00040448919123625944ad9613041e3f82003c90b123a584c044802f1fc1000e00180070112590415a46cd9312243448f89712b7a022211cc6d112ba3abc761922704721b344b3898306d125768ef896704723a8438392268da33b8475b8ea50e0e1e8c11c890b14451b2636486d112ba60d44c28ee11d4a1e8c8d28210930b489c1b48eaf131624543d1495db06a257436482b5312a0c9c4be897b24a229740ef988092bb1b44364896f12e625744c289152c0e0da480358958002001c0448919123664744ad89f12c0e401e3d19006b06b60d4192897b14ba620646f8c40b0e703d4035801b0032005c1ab829d06aa5ad4358815f322a463c34c873330e623ac47e915d2e0a122ac39d14b23ce5d72c34c01b003219ec29286f70e222352c24c6b10afe170c2e3843f01b24662b9cc6750c5607a40fb9739333555260f481f303ee19541ab829106aa666c2428489335a552431586752e73) (ReplayFast.packedGroup 6 0x81c1e18c1701860bec4b7873b183b537460ccde3060e386260bc3fd048638943c2820706520ee41e195af06de15ac60b82a305a6381260bc5eb0bd25342151c2a31fbe3112609c7790e2e23443e34217af7e085c3858e7c84870bfc1218bcd05fa0c047298e1931b6378a608c0350066379a5f9c5331cd9090e1218e4292e3160c41799608daf386418a8e60885b1b1c482424386060924121842d1ca61b5c73083011c8e695c1df82870216369a36bc6d704160d6c1fe83b892df17ac2f494c28daf381418186d70491243613e96328daf0c047308de320d609f436ac10b1b691b4e36388fe86d3096c70542438486092617e8e1884870da416480a70716090c3698ded1c0200cc08f82488da7090c16480a7071637bc019811f04920c046ef83bf060638421dfc73b2ff6472a124cdad2f760ad2121cdef04160da41ad82c9014e0ab40ff80c30066047c3698989121a25c418182b50daa0bfc4878055048609241ee8e5284930c0c1df8e5084870924121827b1ca11b4e08f80330592029c0ff838b06da261c36b86d3056a25bc4848bf304f6391a5f9c3c500aa090a124c2050cf219d42f485ed0e76075c12480c128c90da61ad82c9014e07fc1c583fd179a0da44ac8bf31bde00cc08f83bf06da261c36b86d3078a0f1c15a896f121201549e68e18877f07fc4c4890d12e2656415a876d0daa0bf44878055077e38624b6c8ed09150efe2f585e9040a1cec12386f704420efc38b8e0e86d325b44c082b506021b4c17e836906da0f1408f8ddd03ae37a25f9c03504c6083a5f2ce2f179b0c0c7304bcb907e0d5a5e4c52b28dd2f1e2f385ed0c5e188ccc94bc3852a645a5dcc5e70c56188c28985150aa651ba5d1c5e70bda60620aec0430bce17b41d881a302b92e56402835696bf1cbc5af4b7d8e26143a11cc5eb0bce08e25bcc41904952d8e4308ca096bf17ac2f4870f29812d663bc87fc96af0104c1e4a4d91a25b3a50dc83111da23f24f5c03f0bd217b405797da930b179c2f6819d02b1259e2f385ed2fd9247e6f781871b6923066f581871b5d07ae8528f3905a241920efc1df05a60b5c1648ff483bf077c79282c71e65077e16582d51e35022643e986d068266ca015c2d305ae383a000c1e933365ad400081f303ee195436186c7130a2f2c244848b02f20f1401582c506aa0d3ca4b883b106223ec20e93ad0112230443e96e706de48140ef81b12e2a0a0c05d9a7307ed077e16295372b6d0226162949703ee07ccb7f819d03d65c0cbd880b92b6d00ae0f48bcb091210ac044802b03bd1f3e8db970f258107ae1a69703054d077e2f381e91796122c244999b000207cc0fb86c7130a1b0c32a835506ae077c28f88fd11621f0c998915d0ac2572c218986a83bf07a45e5848b03e60d5c20e8001333607dc36389852d6a5bfc0ce9169025e0d540bc96a50bce122436186551abe1ac4194845301c623f445894a50f5a457443886f70a4a3b0c77086810fa222140d981eb03be124c4d589ad2512250c46f86cd839e032c6c341df83be237c5f841df94be49440ef8b6083d72edc22981eb11be297c928898f183507ae244842b08a62f345d1402b83d22f2c24581f302f2666c0fb848908560224b5285e700021b1c4c286c30caa5ad41948453107620c447d802b10ae1b349d696ff033e054cb7781eb0cf63b44752888510925b040ce82a72d6a5bfc09780e3123e34d46948c630b5e1f3a48fc493135626b407e92891286247c5f79375131e236c621491f935a29244a189ab251203f49f38d870d262314332937503be2d920f5c6cd275a215c6af86b108a663dc0f58ec3087e007cc1b889b0e3e0be46548c8d092626b452488c50d2e1a4c5bc46cdad6a02bcc7b851f01b100ae0f481f711f620c441d8bcb091607cc0bc999b091210ac04496a500021b1c4c286c3030a482c760934b033a067c01580af2b2e147cc7b402ba75a5ad426291b70df200aa261c727005e09b4276956d225500ae402832908a6038c48f802b09861b344b385352579259e790839b12ce09a4746496792ce0e6c74646cd99ae1b3466a4967ac0e257c4b1899f13f2105c1cd8f6f1eda1c9c276874c898720143e784c31ed63d9c7b48e8b1e46529cd568cd717fe330c5c7869333e51f3e12691cb0efb60ac77944c3900a122c19484c31b9a447c88e8f0520460e6cd568cd70d9b2ffc661939b171d130e40284c30e521c9c82f9125204e472c1cd834d1905130e3a48a15142e286c4b2895b133e57f420b90291de60e44b09900507ca3fa2015c4c31e8e437c773900b21ba00ac13687272ca644aa261c4c31e963d347438f1f1e9209b42769aad178a34a46ba953f1841130e29a96e321ca3bac870900f09da57fa044c1e91796122c244999b000207cc0fb86c7130a1b0c32a96b50652114c07180890efa23f4402883b106223041fe83dd07be106c0d48ed131ee02bc05c947f09861f3ccd999b9092a26ac07e898f0d9a2e3a48fcbcf1a6a247c61448c1906205e4460834f12ce3b44af98ec3239610f41fb49679062426c0bc8d5f0d825ad431b889707ce506c2c685272e2a03d40d8801902be1bdc48ec22507752306418883b02f22614b5a834d292e230431b83e728361634902867b0cfa113a460cd5f2d6a3b44b4495f328fe3b0c8bf84c3087a1c8c13c83f68efb))))) (q (q (q (ReplayFast.packedGroup 6 0x10741fc83f5047a4564b83801d001e0094bb986f7184a1944abf93da984b21f4368821d04f202246544c19912a22cc45588b718320fe41fa8069048e4564b838c1d8db6003c11694a10da1306644a88ab0cee1acc1fe81ad240e0fec8ac9933273230645049317066e125a60cc68b0d76305e3238d729823102c63f4bc9843a0bc417987c101b1022616280d72a761c6c04481ea96932d2452684830cfe06040f78895121e22dc45588b3116a115cc868d1503e22cb42068137066e2f241fa83fb08520a04832831911ca429a5e4d7071f7e3f2418883d71f792d2652684830cfe06040f78895300a243c45b88ab116622d43368bc918224564b8380251fa204dc0a08b49168a19348c78603258e64cc26e95669823243c5268bc90906060444a83f507f610a4140833721392f262418181112a19dc35981f1066e2f241fa83fb035a2fce20e9206979322ac45b8d1511360d6c8a789a5135a124a526c8e7149a22dc4598383253e22ac67d4a4d916e22ac68d496f84f6432a491c9a31355243e4558bee90230c7c18a880f9f4e643483945e984da3f9212dd049213a093c12d8259202243a47778043178514e62f685388ad7170c28f9431275913060dd97d888831e4cb3993b8877f119cb3593e681cf2fcc7678e7081a3029449180d101ce04cc48743698e0e65543cf42d38e0e580450342438486202c40b8e72848739fc4088e70842f18b4317962a80570efc10b82431c4a081c2f585e90c5618b4015877f06d2110426091eb05a61d04d5283c2898317ac2f38a4d078111067298217061a39821b4c217048638941df802b088223441e183c105a60da439a84c1060a3862260ce690612386a169c5eb0bda0b4a220c8350e1e19dc2f585ed0c5a07f41e183c111fa23cc169c43907aa0e220fec5eb0bce21e2015c1fd05a6085c0158e5d088215ac26086d58a6e395a2b5c5e7098214ac29a856b1cb11306b01876f1cc111064058e60805739740fe802b06520efc06182fb07163044169820f12c6245410b82431c4a11041c58e7b0e0e179c7308e5b1bc61dbc4b7880f2c06395c272852b09821b74902456b8e26656a169c3bf1c0900ae16983bf0486389401582c5042e3844c67856a877f085c1218e250daa08641df8a11182e39821dfc6d504320efc0fe8217048638947308bc9182f633c1878de28dab0efc0fe82170486389436a8c4505ce2f262f38e5d1cc2396c73d876f0e4e1bec3a48a1713e225bc3cf8bc91cad1b561628a110e3608ac02186d494230b5c72e43bf818619a41df867512da15a40fe82170bce1b5414b963b058a39746f78e611cae1c144b780330a6e288c63689bd0be212a473184e52c7e1cd41848e1893eb0f1c67c43bf848638944b08735042e38641848e6083fb090c712824d077e09640fe89f505ce2de24fac3bf049e38120fec3bf049e38141df825b04ae07f410b80c31bde391c72e8e611cb60e941d9876f0e5625b47218e631cae211c38185f1093627d44e08a1096f357046da43bf877e38624b7c80b0ede14dc3cf456b861e377a1b4c2070bd617a41b443bf877e15ac39a8e0504ce396a2b5c3bf049a085c1218e252c6609144b7856b07ba47ac1dc496f92de0c34708496f84ca0c346dd456b9c1209946db43bf8ad624346da896f048638942b58961077e093413782730066030c72e8e631c8e396c1d2995f12da390c6f18e570402047c0528057093617c448389b9142125be1d98db504de391a4b6c6750bce19a4a3791b309fe159a4b0c2070bd617a43bf871b0ded15ae39a856b04e6396a2b5cdb50486389402185e90bda081c03180270172378c10b8441861e39821dfc2170486389410385e90bda37e41df856b0e6a37d41398da90086018c01380b9088115ae1df82171bf209344868da904e637d4caf8441861e37721dfc24d1bce099c6fa995f020237721b4c77f2701085e1218e251832085c60b8ded06d237741038329018619e433a85eb0bd218ac31783071bd21cec2b58961056e0becb62896f276211041e0858f29766374b1a81ef083e1b1c0fa4369842e305c6f683bf1bd20c1460c82170486389419494090186537417d8df108720f0441288ed11a223f210bcc191822090c71282070652030c1c5821728120b1417d8b5f16f238647028369041e25644c08e1907163094a6e842b087207a47218987078a25b21b4c24f06d12de639d83bf12de0f0a10bcc27183a30646088c170486389419480c3042d258639d8801002a2de41234217858a1e14103838b0bd617a47238e051c320bec39d8b5f0dee25bc72d82170e320f0473189611cae0f5c4e091ef048a0a1c6da4c1d982e090c7128c271c8e38642b5c73b233a15ac00a97ae9833090c7128c1d183230b470c8c27040e17a42f680b92812088c6158026985b09ecd2b4c19983a0e941218e250cf219dc22594dd18321e1410385eb0bd21cec37b82252b5d30767238c17982e0ff41218e250f0a081c2f585e9183a1cec37b8221044a1c7cb1a93032b5d307670c8c1d182e090c7128c2d2812309a616c2431c4a081c2f485ed04460adc0138c271857017c36a4c1d848630747124c27860e378a611c25704e2387a60bc3fd0486389410383290186305c1e182fb12de1cec61183fd0772090c71284391c3230961828e5298470ca41fe82431c4a) (q (ReplayFast.packedGroup 6 0x32cc212913b171e32e422e90cd037623bc86b8c31183109ee012827b0bd224f44b78b23116e32e4d4189ad12865ff44da8cce92df009445b827b0bd224f45918cb90302120c44a889b19a268a4940493d916e32e40c08483112a22cc455889b0cda07c449e8cd110f6333cd14913c8d5b419418c90a68bd300945c7427b804a2e3c2f4827b004a2ffc356894f26351ab634b88b3115619b44a192bb025e1ab459198fd2c7a333c07e921f13fa18fc326979d19a11ab634b8943257604bc44d81bb134a10d4a8b8a490d5a22cc455866d10f6333c2ef89cb055a030c33d889b0cda231c3c682d10a5e320c66582f90ad24724bb991b2926b047c0198935328d230e2488b2d092517a645b8025197109ee45b802508c6115c5fd40899b2207c4619402581120094455827b0bde21844d3427b91ce22dc45a808911ca09ec2f48c11085243b4408880f20920a0484e45e984f622dc012808911ca22cc45a840b081a44ec58d8b430bd22cb45fb45e9916e2cac589848303ea5ff459689ad24ad09ee0448025115622dc459889b0cda09ec60883ff11862e6c2f48be091873044455889b0d2e230c4628a51129225bc4d3c87d11ce43ba4b7c697116622ac45b86770cda194443d812f2e0e074c98781b519b6302cb308483266d230e45988ab116e19b41ce83910842344466d85e990f62254473893c88434c3c4d3998e84f70ff40cf849110f626ac4d68d1117c2268c4a18a49037610cc34b92e5277d055e2f4904c825308341578ff08113022460688f903f102262108157030204a4606889508a619fc33d86770cda09ec38b88e50d8e1b144ee9ab111860d2c04448c3912a601445988b70cda5c1c0ad83fb07ea1cfc14492d12fde4502044c8b7116a10840ab818108a619fc0f7812904f622ac012871711ca1b1c362990d112a6ac433d86770cda2774c0288b31136487c43e896f22b20074007993309ba4b444618bc901122d8c85448c386aa087436883fd0536125c8a089ad0f1a1f0452488c3118e1a4ccde496f87f625bc1fa47179156241213dc453084222540ab8181300a04a46068025115622dc459889b0cee19b435989050d8a6ac458a970702b60fec1fa873d25a25fbc13d8716962b487c43e8b4b3362499c7eb813717bd1c5e44a8453116a22dc1fd83f50502576cb34953d08ae32220abcc0d03e504a66068421112a009445588b7116604a42f7886102b610a443e8c2a825330340ab915908a6108438b88b711665c1c0948b15183a453258ac8b3115622dc3368b5d03e9055e38b8c0d0842114c45588b7116619b458a81f502ae2d765ae8ba58c9a487a5aecba508b22d7258ac6770302309238bc463116622dc61a8c43162a5c1c0abcc0d03ea108444a8453115622dc45988b50cda056c326815b08520fd40be815729b2010442b8717186f102c2068b1a962b303461b8b149887303421084530cfe060460e81ee986f10342148fc8983b22cc45b8677184a5c1c60e4c25912a1acc6124c35981a04bc09b8c3503f1307644a88b3115622dc21496e107ea472c60e9158986b303445588b30cda1b1490f8b42962b22dc22b8b14981b108444a8453004a22ac45b88b3113619b449e8463181a21ec43e8fd718560ff420e8c3717c21a5c4628c3518ed30de44d91a302822d840f88be6986b0d14b534b5196a207c45b84c2b9fae114cb7086d121b2102c24690a904f231dc0a08b72981b22dc4598453112a24f4455866d10f6115cc58493d82f25c1c0cf83f490f7194490f47179dc64364915887b2d821c4438b90cf2012434c86a84eb04da596ca59442188ae1082487c0692af1108622e88b719b5096e34b889b0cda250c52481d3127a2312012c8e7116e22ac68d88b7115622cc0128383253e33ea012c42104b610744558025187e4d1c5a6442191ce22dc4558025181a243c2108b2d04b622cc45a88e517ed3036231845718192fde84e90ed1022412413c901107320e347e8970721812cb645a88b7091a2394473880fa1da0c0c187880e884322d445b84211862239486b4421965a06d42318420965b22ac45b889b181a06ec22b8c2a84b7009448788b71156226c12d8b2d181a2fdc0dd845708160cc4615d0cd11de435c60cd09508ae43342478001135630647d04b2d836a2cb2608c8e721992cb65968459116a22dc6158c11219a23bc86b8c3186060c3c836990d1f4130464558c1098572cb44558c1108b2226c86694a3091e23bc4d590d71833268c18d8434965b22ac45b8c5308c60cc4205842181d2528a12dc90f116e22ac1fe825b065230ac6188421165a118c9939546884330c42108895121e30ac0da825b06520ff444d86770d661164a51848f135603f44d1926d229e10d40b18c18986322dc4558d1b084605e444a890f185606d412d832907fa226c33b86b308b2528c24789ab1346453c21a8c1986b6306447783dd185b0c4c18d9050985700944558c3e984f067c90f425b804a243c45586770d6640cc6138c2b17ee115c473825a9857309c0dd88ab08b231fc1fe825b11de0cc4a518b49969240d2613c3fd115622dc6298c0d08c60cc40da825b294640d44778b49863e429a012cb490d6e00940fc4c2587ea306681983fa949b0bc4a9d8ca8804b22dc45a8a4d090619fc0c081ef321a2d2444a9805121e22ac459866d1832) (ReplayFast.packedGroup 6 0xce4cb741bfa2a60efa0dec1bb331e1a5c9df930f2a2e4b9449a402d82ce119c44e98d110b6217c20689ab135a26bc93f924b01fa463452492dd0c1e22240de81bf312662a4980937f0ede015c01693c6a1c34a142038c9ea11f0d142088081092649fc4d7861f0c1e491a279c08309e6125a3e7cadf0f9d423687f901505b23d5a845c2551d71421605f843e95bf46dc56f5083899a11ec07793ee8f9f56343e796d13041418e34d9330923701ac3158681123666ea830cf7d073e3dca82dc385219540cea9d82f1188940a6024991696130954820463f941a54f4622413b8c7e04ec5844c37986e311e5918c471985403e07286b129c538c67188c44a01719440d1996aa00f19442f3957128413f867f0901291e323c4802c8491131400636f9a509feb189431387409fdf41f41878f8c9fd322c42274fe1a0ee0b1c8504fbf8942128c2c680e49f7b42547a182d721a93dbe1ba91d89edb02cc1604f6b8b1a3d96a0494cd0b1d3d36a8f822a9e9722c41bb886d329621527a4c68d18793cfe33d95f3275107ae0f58f3f1e920b247ac4f49a0f63cfe16b82cb1e613cd618390309e67179ccfc4f2f802e002c0af4ddd8ca23cb20efc1df1bb93cb635093bd31e66aa2304c6a10c113c7607c956f0a462df2411c7791046484a6eecddd1e3a0b647f74f1d9e3a0b3c7974f258e661d9a791c01d001e035a78fc6a12f553c6e00695a49e0f0b5c7154ee1a7660b02768c043044d3b3e1c183810dda00741604eb7865204440828f129d4b1b6ca054b8b8be22e2a746c7150ec53a2e0408b0a9cff1cf4b194e7b8ffe3abca724e738fb263aa736c0e902de4fc2735c0f122d539a637391dc9ca3111caa6844c98ab1a8ca2e4c4f914a4c12624cc4908e211a46274c49989211dc62a417782ee618270fc7c30d4661ba4b4c0ed27dd1dc63818968877f119c9f388871112185444e86ab0d2e06d492c939b077e67cc4a78a491396602c3b8870305ae14bc4b44e1b94461e7a1dfc1b5077d384622a93091246663249bc79f122a24da707c33919f1382ec999a9a8a7f16d43c9853e9c031294b7e4df18d165ed4bdc9a0b036637c26fcc8f50911227e44f9477118d37d6962923b10ae04bc6444df181c64f226f6c75f130537a60d8817503ed379ecef91349bbf4ff47794ddd83be400483482cd1e7d274e065894913a650b44c84dcd892626ac4d99289257e68aa6ddc6970b6a032c3c9853f132136b6beb848e9b531a2c4dbc9b72279369e67b913d19e9357e689913d1a21355e0ad983d0775345615f94cd057a072c3404c0198023454234847518113456c118c029a0330342088405164932dea0181ee995b1a84b9b4ca9883e67c264dd33f2475322634b93e498db3b04974920a98a7101ca948c43a5ba326a61ac64b138a4b74a2784f098631204a5c4c2b80be160c6084c25875a5b4260ec705006e12a260cc8072829304605c80f8981b2c6c631840718992fee38d82ed1db6154417691b3234e0a4428a4bf78e0209b48954bf38d46159a1bcc37910a92e3634f9330970b1a7c9d647658e2a0a443b241ed80ce07b25bec6a30ac514fe3318665260e14fa5b1c877258d2d1ea9686410c8a2d1a5a9c67b0cda57ba596c1bb0d2e5e549df4a758c9a5362538cb7d0ed12906a4b800b2add25be21a80c332f123be005943c91c7615ccca8a4682af055c75d48b3847a0fe231fc141026e2cd2305c00d281d14b60bc91cf07f500964b788ef14e2009431f8cc311ce238c45988b5115622dc33b866d0d6614b447c81f10caa2b445668d5314ea05e4305894b14a653549df93b91a92215c69a887b2f3e5c1c5b1460b83764c3c9c3812f10f63522296c1bb0d2e226c3368b2d10f61944097825b03a627fc4a0894b14a6231c9df88571a9e1a9cbce94390c16191c4d48d290a5a4b1469a463f92de23bc5388025170a2d4c5c288e711c625bc4778a710376009445988b5115619dc33686b311f218fc59b8ad1159a354c52189451296279c5298a41277e4ee46a488571a6a2e94abe94d9258a5e7c0918d290dee192c39e934307f6339a5c2c02519852d8e37b8b5d8e7a0fea5a9cd4f29ea2cda596d9b3198635248de86411a9d269e4d390be962b080c39091b32f021bda53acc1b24ee339a31fc63f0c9a4bcc59a815b026e230a538c025116e341a4d3c19f219525be0128bb6827704ec5d9493d97e60fea389c7130e224b02477c02511563562354c1bb0d2a1aa44a09338918721f4cd98fd69023003c04e446f88de6a5a407c085343d1bf63458a3e8403192420384552bbd009601282011156335233fc68b0bd34f7c958427bad6e231a100c02504f623bc2f486fd03ee1a5c45b893d11ca22cc1c188b50cfe226c0ba88e7218243b440781ef0402204484e990d2092230c8398f072c5e26b43bb90e9049a09e45248727202223144638701108e201c55689f28dfb239c47788b7116a009413d893d11ca17a45c6896f02ea1a2453a8b8514e22e1c45983830cfe4304876880f03de0d94408990d2092230cbd190731e0e58bc4d982b321d2093495f87270dfa544c4f9496f970e24f42428b53101e4fca2f4c8ef04f600942f48697116e24f447288ab1136230c0f889ad090a292487688c5118e23e4b58880933625ff465b493d88ae117465648ef84f622dc01288b51136))) (q (ReplayFast.packedGroup 6 0x45ae3ec8e7381da6862724cd49258630ca6b4cd49026a3644909868b0b621af44fe8a0901fa4a2498b892f1ad233d43df8c3302ea4a1ccbb8d11038e1204d4681ee9ad336443458d49242616c435e8a09125e4c5ccbb8d1122d66a3499e43a383760e8a573c1bb03a92b8e0da847b243d219e2409a24840322ac2419445341a080209acd931686219c0fc8d49026a101cc7289ab25124b5c47b8d9690cf2d0c0fc8d49026a33d44338d1111ee365c0f98c9d199e0d2c2068137092e26ac4d6928912861f5c232937511b9219e47b99811b2d1e4619d8e7284031fdc3fa81ef0f5a5dc49b04135840235246ca8d93168633d4203890526422d0c67a99631b2e101c9268c3315ca2b840b587911a22120445b81c715ce2b8c6bd869b31ca0ce422e89ab1362275c4958a33026a35a432985cd263639246c447918d2e06ec4508455261638444d589ad263e268c524998f086a4efc46383650ee61e444338a3b0db2223411b83d2a6435d9c4aa8dba9c9360fc26b90632ed63924a5e8426a22f1a5c88b531b8fb216ac076881d0af2045c3c69328a5ef20745178a3113ae292497b8578a60f60fc26b94bd29610806bf397b70402352447e86b3116e22544828b43258630cc0c081c7267a52ec36286c70d86056c6678137340e37cc650c91b0c7904d62dd8134840334441008ca11b2a364c9dc997d14a5486634a80cb23860752650c1bb1a8e352c9dc8a5112922642100cd111b2a06ec6bd88a1260e35246c98b431b22365c61988950302120c36392191942080422b90e684032b9c5718d931a9216ec2d59a071ad236246678653307e45949cc87f501e203cc2f685eb2d460d5c100530d8ede0b4a983cd491b262d0c22c816706726872959d2b3118d4c0e292878aa60322441fa52ffab1e0bca97ec4d910054bce00599fea5cb11ecd4b52c188ea6a5a94bd2770b194a560658a4ea50f4b5c6cb52818f2616d44e852778cf619f4225526d9492250cbe7525990ae4c32928c0ed1f51491e2d29896a44f365c96d8cf4a43f66a49e2521d839e321c08d48e383761a5c47152198d2e615499797b4a427076c5f051efa6ce124432e865b23b925be2de929684034594c1f94b129ba659a0edc1db040225ba8eec923086525be6a4868b1b26115c2f4420192de0f14100818503b635248ee88f508ae6a0c4d589ad1346250c52481bd1b29477e08786bca3bb076c6a4868b350626ac4d99289257e1aec6cb860f154547662d486bc92df25bc0ed8cf50d16352422a85e91b254626345951292df076c67a81bb23b225bc6a48455231131de06483412fb125be0ed8d7b23b233d43dd8d491b2a22844b749378e0624da4b7c85f199e11540dd868b18ee6a0c19b834d043226acbec89a312dd24de21a84330ee624dcca451d991ea33d46a48d97114a4a14d638a60a2d745ac6195189994246246ca51c3928646764d69a82a33300fc04d518d83765ed25a2d7cd077908060ed820116864a0450493171b2665dc6a442018402076c8c68b45250227f407e8895037652d46a48457186623d40c084831b2a2284c444b478e0622840dd9991331e10d4ca382b32a212d161e2868b0d6e2cd422b8b470d7627f44ff89a31286292447a81bd168946365a19281037635249758d968403076c67a8b43040235228c4d9911246671288dc4692c51076e5f081db1a2139b62418895237e05d40f78eb10cf202440a794732cc1076e8938d7b03b639b23d9c34332451e9e3d387b2a1770354b634e6d8d6e39b485d89051a921a8c0bc868b0d6e30ccd5c81c7267a038c19b89031b2616f49b3992307fa030ca3c50bb8d6e446c6a497c70d6e30cc99e847d231222dc44a977b2efa5f0c3f98e0b066e21f46678d951b12642c2d48a0921763f0c98b839d092d462619b8d9708ca37346ca511b9a9223d44588c33038e11f4cdf8d97066e058435184650d16124c4d992bf2bce1af46b485a930663622736ce6d0d6e24146a4980d19ea1174351868b0d6e30cc6c981c70902673c19c9a25055a038c2de95133416648c4fe8ca1018625e43e18325323e1f646c44e6d9a92446c6a4894d19ea11746ca8e6d2561446e47a8c33038e5ae467a868b1b2e36244458a6b0b525222815c41f04320d349579443033a40aa736c9b3257e579cc858d69305a362263bc68b18ee186622e8233080a62944d589b3263e4afc9b686ba83b7449c6bd8e6d0c321adc88d977b0fa224143f981db1b1118666a4861911ea45ae0da868b1b26456623197a48c331a2c6cb84630c324ac2736d16b1a9239b467a81b50d16118c8b387bf01fa27f4c658647346235a49209365065604bc63b9563194139b68ac88f51cda33d28acccf50d16365c44594ed226e191c3e887e722b145ae6a48ccf334233d2707ce0f09253e6e0768f9aa237446c6cb51698192648a88dd11b1b2939b66c985bd1cd9456e2e7973aa2b335a4c1f8d88a28b1bdc3e09758a2570dbc45b9286a24f1adc0fc512593fe632a88dc68b2529445ebda866530a92d5e5ab82a0a1d31adc46b8902986b6a4c4d547458192073a279c47b32e912b624088b7038e18e431b862b34f6504209ad767136224ac4d792dd0696020c27993130312046c61a874502ca05a409a84ac926b06d4cf6485f87fe1154aef930b0c22183c8a289aa90b7228470843bf8fae) (q (ReplayFast.packedGroup 6 0x2cfc4bc89a312862924363869b331e4aec463835b026604fc3c683f507f60dac9d68419046226245a08b1b01a2671a621c70b18864b0c58b4c438e16058c0fc88f7169a22dc44a86b30bde060499e81c705ba1b0c362815b164621f40a088611bf63282385c16303f217bc09c870b02b637cc7078c431282251407e89e72f425e3c47b99b89c1f22540c088f710fa23e46f78fd70d8a1b1ccd88fd30b7616acd038cc9273233326f9c70b0c8a07e447b8df31c1e49ac9ce8bfe9c1f191466a8c3f036a69d495b93869be7058c2f7870b03f223dc43e909b08fe23e4012815b027222543598181267a071cc0286c30d8a1b1c8078337123618f46f58df31bf60d5ccd89a070b7616ac7ff8cc9260e3332385c1f911f21c2a629cd0b1a1e0cdcd0c938d243d1c2e38581f298a330eccbb8c0a988704e434889b503a62c0e0da8c0a8e17058c0fc88f705ba1c2c6cf8b031a351c2e385816303f20b740c084830272225462183fd08220fd41ad8337268e519462886c718a536ee9ae87fc98a734647e98fc10b5616ec3628283317e343c9388d0a98871c2c0b181f905ba120c44a8181300a04e4621841907ea3f2c1b986c50d8e6ac47e684571a324c842d585bb1a1a343c9838d0a8e1717bcae8816303f20b740c08483112a1c2c1fe83f5075660f4006804f00820cdc3638ae51a32314cbae8d0b010616ec7794c5381f2343c2d5925095cb115c572470b871617bc621824d08320fd41b883af075660f4bf68f432d3a402486c8029009e010438590cf1dc6085429984e92ab9310e09c8b3d092e26b44d7894325ba26d40c4808118a12cf61a5834518f90b76241912a82c7058c16e8b230282109489d85ef02b607e46dd89778bde22fc43096c885bb07e447c8163227607e416e951d264625dca8e81390d2217bc45f925b3372490465942dd8bde058c0ad8425227607e459e82dd11ee33ea16ec1630bde056c89d8425027207e459e82dd090211747e54b3d827219142f788bf10fa3f3caa58c533361058e0fc88f902c6310c5958b4b03f236ec4508339164a11540fc869124ae09ec1d189ad167e030c524869b118e1e3459e878f16812cf634d833924ae26c4519892b1356275c3ec931b2766173459e4c4382c62d2c59281f918862c5ca97845f0672634a6ddc8f71699310e45b8b4b0902071c47b8b4d08ba4d0c4d689431b762cfcb588e530b56418c5a04b5781c61f44a1e41699286292488b416383f223e40b181f902d2301423198fd12ef23dca5a4169827219148ab84072a52310c61d416383f223e40b1816885bb23dca59416982d204e4322937f1c1e336a0b4ccf934d234620b1c1f911ee04e4322897703f223dc16e8329090222dc0e399bf027219142f7936319f2058c6808355339e0b8c15c82e1056e30c41bb837502d22adcb518cef0b765e2467887d38d361e3e2e193ac82d330c467c8cf30d8e16acb4d8fd319e260f4027856482c7191409c936315622ad40e384810d22125c4d589ad135e275c4a187511492322496e937503a6073cbf9885d10b24d644638663036e06e406180370a6e12940b181690f1a1e3c67894110aca4f1c34d991f01c6165c3e9857919e50b7609c864505ba25de6cf8c5319f50b7624081c7116e561c09c86910bde52ac67c833929720ff468082dd043230c45ab8fc085bb33e419c8c850f2a03240e7894712ee0b74a5dc2ad339d52e624b89ad128629240e7937530aa030c4638c850f1a0bec61883a5212952ae09c8645295552de44a88b708fe5f0aa5acc3f22ae33eaa59ccfb080e33ecd338d1aa2570604895933ca957117498554a9867206d48b39256a94f118c22e8c049c53117471449e58d224d644f297f2a9471a449c381d3291304e459154778bde26b44ff8d5f227a65dc6cc5465912a120cb2f545d912a120c38b543da87a4b2aa27c72f2b12471a38bc71711e54b367ca92cd20c92d265a48f94a8731a44a1c543d890218eca0844518902071c2285439839e2b9c09c8b2aa86305fcb42506f9f46410c189906e8a8f151c2aa8680a85b005c0b994aaa8430bccb9582f6a4df49bcbce53818dce4e0299cc6bb14124c5c99c53ef82ea1acc9f783f895cb495c4d589ad1346250c5248ae4a82b396472d88131cb9503e8e192baa817425484e83c9206946968d28910a7df4fbca22993f0cee4fc639e91caa7df120c0ba873b20d6091c0f7806f0cf25982193c0ed0b560c9c08c881f046201ccba053e588be05bc94653df892e32244d653c98cc64e1a9e2c1412abd4ece0768455343227644ef89a5262e25fccc7848f078e0c9a9b1c4072a524b744d79362a73b118cc31538581da57da9c0c6ed0ff9383e4da84571c1d4dfe09c864518a54db63a3881ea6c32284d14535d916a1484a2287790acd4d1e22b8420a6870ce499cc45d09254c9e19c85b1103d4c2e203939d2a5109ee19c879304f5383e4a2894325ba26b4a948e0e968703cc0134ae5b31e661c9874ae1826a35245a181f9264e4c2c2328ae115ca1a5c44e8337092669e44d589ad0fba1f8c9448a4911b628d4c54861f0c1e221c38191db2fa14ca62e8987ca64f23e46cb530b91f63652943c5a52f89487e04185a50231484e2e5836f0a3e4f64af986372f664cda724c4613515364ecee81169ad31b1c42241359b2604d46b481f11c91) (ReplayFast.packedGroup 6 0x35dc3c282f882db058c03b869102da1f7c3209ac90d751f7e0dd92ed1b3622846c1848308ae6a0cb74924489a34774249416d82c601dc976817908362254b4483c507161a442f78d131abe2b0468d89fd13fe28244eb894314924c5c497890502da302c2419465248a0dc426892b503aa074c062812f0266266c687851f29b61714c3f96050fbd266e19b8497157e2aec0c285a901da0464cf386571a16537c03c899b082d134603b8163090649141b8841b28ca4bb44028ac10a5605e444a96890d2206cc331866503de231c46280e300d22164268851f29b617143efc0f12be6189401388e32395134655f8abb1a1e2c6c2d485770af20b1426887df0ee132963f99352994346546c5416d836a357c4fe846301fa263c8ca80e330fe343a03bc07711ee05b25bbd2c31809245e61d833731a905b60b18077122e32840b68077066e2dda0b6c07702da32840b186550d66201419c98d5187e11746528485181632a41ab8bf51c6608ccb809036994b328403b816d067263549a189ad1286292422e880502c619543598ca506ae2fd471782332e0240d2652cc3f02c61a442f7841f0432329433293752fb204bc06195630772595c17c8c21087216ecb584ca58432107c46388c50f1a215cb2c83c3025e06740e780c305f210e4b58810d1ddd32860b181f100ed31fe32197d4981f23e468c4b77b1aa23e461d47c18f8258220b6c07702c605b448bd2c30aff07c4602416d80ee23e403b816303e205b46528917187505b619b98d517f230fc9a18169135901de1c5807702da15fc348892d0e171904385497d94124c5c4b5c45d256105b634885ef19ee369c602864113fa27fc23180fd12865274949833102d924b634885ef187206d43df9241249a4f944a7812f07fa10141948339128631ec6cc81d50432030c17d95412cad15fe03b8691125a190435d89fd01fa15fc19594a7293924b667b8c391946245e0da832b27c9117e67b8c391946117c0da8c7682db058c0c28691036a522c3df94ad131e0754099813f156a2ac420b816d254915fe64287bf17f10b4e2d980cb2cc901de2bf896b05a601dc2bf816302ea1204a088c3111ea038c32086910d762824497931713fe1d440b18337293a125c1fe845d19f231d42de86a3333a1f0cc91811910ae0ebc06180732dfa45e4cf740778afe190434886bb14124c5c169807702c617bc48b9a831a35245e67d88b70902071cac3861918fe40ac482457f99ee117416980771b3622ac5778aeb02c605d4348857f1a260cdc0dd83a324ae030c4d589ad136225e44eb89430ea224ac51992bb025e26446bf86a311ea1f0c46a885710e621b448b94b10a3e60fc2b48d6d094a2dda48bcd991b1603b43ec931b31f2176cc288c7a8aff11745778aeb02ea5a3c2409411339e0cdc47a80e3055a0adc6cc857f1afe451c492892b12f2275c4d88325181e62943e88d8b18f65254079862711c6009a2bfcaeb15de120447a8d99339e0ae415681752822038c61886a3333a21cc1d783a92ee24c7496587d10fee0c946c58c1112fa25e40bb8917125a28bc2ed931a85a701dc0b1869105a619042bf896b98861904348827a8aff05d42409411090222dc0e39587066e52741b188f5339e0d54a0490a7063a40d21b1c45d19f50b4e67b8d9b194611741958493135a250c169918d1a250b4e24088f5350d09de36d875b2d7901de2bf8c43117e0e2c0b186910bde32841628337092626ac4d689af1366268c4a18a4912d64afc89e8da71abe2bb457483a303762284bd1998f086a4aec463885d06c61dcc158813f019632a463d8405120a2014169879f04ee287c03b89069953107c10c8ae49943310c2f78337092626ac4d989a3257e44f46d38d5f1946228488d4c4388ae117466d4b1b9a1e322c2d48df0931333dc22a8d128aff1a442f78163117e678c24081c7116e561c19b8989205630c41bb99cf056e0ae4162880502ea504407199bf2d1e0e2c3598b1b0c5a18dc44988e91886536c07986a5356a1a0498e96c5004e15fc112802918ea117482490ed21d6404487382330ede0da42d98c7a98eb33dc94a8cf0988723a444982c5100a038c1c580e518224c74b62805f044a310c22e909d20923bbc87690eb2022210c119802f0ede0da48738c7b0b3631d2621c6370c4e33dc6798c4d0b524dbca34982f19e12c6e6188377339e0ae424081c7116e561ccdf92cb2f861fcc3f78829213a039460886f72146117402f82251d4631324c4c69102c6678c24081c7116e561c19b817528222c6c0648989069e604431b88e913e60374a6d8a4093e73cec7a0831d1e4d262612686910bde058c45f99e30902071c45b833702ea50440718b1b337e5a3c4c486270c6e23a4471949713e6536c07880f30d4a6ad401349f38d2227cc3209a0b293a16a422e8cf293e70324402869115da2ba467b8d8b08ba124c7b18c771e7626b43f287df0cca20fc52488c51ec2217442c89f2963732146518641267126260ba84813501238e0a78ca88e17117413dc3372939058e38581631646310c59581bb03f2528c4a58a5311ee53545a641638e16058c58b8c432d762caa0b1c70b03f2058c47c8b4a82c71c2c6218b2b02c607e447b8b4d11420604241869108ae0e2c0dd8a6514d222541e2833911c6495cbec97a304f626ac4d680c310b2)))) (q (q (ReplayFast.packedGroup 6 0x6a24bec8887135626b43ee87e7019603144d4894312264aec4c5813306d5272e4a1939324ea296442b89a5168924ee23097d9163e124a49cc4652561178e9928a6a87a303b42f141218b5e0214adc40f78d5619142ef9a7102d603dc203888b08c2279449c893b25ba27bc24d8709263e4a243a898f107a204841e749c7a7424aea484c411255514be22d81bb113a1aac34885df1286269452489cb2a2e4c3c950980b0a5e2d1a26ac7e734f105c64848a0f02e213544e34f1b88ca1f9c78d8a6a9e8311943794dcd866e3732793da8325aa2a8a379c40d0272607c248861f0de526de0a089b69e37662446e4b458376229422d8b4525753bbe44591369d471dd41fb472da5ae4b549a141218e5a048270fc4613061383e0da84671abd13460dd88a508b613425a2c12f16892d1e0998b469be7470c4da4df1a6ea4a126f3c7c11b7715942b384b12851369ecd399ec9b07119c0a09a108ad71a6c2b544f58b6a190c0428747094e56e49c784f49abf31dc3104ca9828217da557c5c30a3e581412384dd0e764f6251dc2192cb250d41dc48658b864f623bac63d0e7a65ea20bc24d0506105c848466788ca1c2a1b6c691155d048642386450d561a442ef98a310ca228c51d88e113021dd41b681210ccd322eb54952699071184310849318ee2c7e4d5866525dd2c0e208808126e25d9a3a2c7450c412abe64893e12f4128c62088081340925f64be913c8fbf04e42fb470b8d22218492e94f683bb119c308860f03ba454cc7445f78672119403b980109251626a9285f681ef191407b436387fe66120b1c7d708ca227458f40778fae119458f405b86c617cc02d88f706c6050403b85890bde1c2c02d81f102c51c2ecdc8c3f0c26302a2c4c05b11f2162447b805a8b130d8c2c485f3836a4e1c4a189ad066e5e622c4c5ef00ee21f41b1814102c6016c0f88655004a2a3ccdc8a93187e30ec644926b069626b451886432f1a124c24b8c2117ea114c1fe83ff012e30140bc88952ef6426cbb983f90fa21b1c78d97330e764f8c0af947d1852013c2b29a910f825fa21b1c07702c6016c0f885f280b7016c0fb416d88c652a202dc3630282058c0ba816d00ee009434885890c8244f4522917113fa27fc504885710c625e44eb89430ea24c5c49793872576073c2fa81b30cc606dc06180c9094a67943858d0d1576322c47a87c31c3e34642b284e5069616f42e080090232343c02d85768e1705d4cf280c9066e125c1fe83ff0e165114a3287d1046252ec191470b98ea6674642458986c605043488589281e344a2c4c16d11ea219c07181c70902058c0b6836302822bac5778077004a36643858cf7288a1f7c2c185890fee03c4079899b1afe1a8cbb5966f0dbe17b425e80269337032ccfd9146897b1a8c8a484bd0ac11f7e03b802502c605b41b18141066e12043858cf7288a1f446cc886701c617bc7058d8b0b5663ac6bf86a30fbe26ac4d689d712864f242bc47df866e1f446c598eb1afe22546cc848110ce5d9cbc683fd18f651948df97730e7655bc2ed8dba8e170ffc22e90cd033e3f421b1c0770d22058c0b68cd1155e05d401285ef227a28245019317125e28cc1b188f5288a334c3e8833932ee32e499e81c701c616f4d059147324620746418ccb01861e34351999d186251e46bb841d06ae0bea1b1c07719a244f4504892f262e27f44bc816302da05d4659845d066e6a0c24a8cb907fa219c61899cf01c60ab419287d111ea4b2c6698627111e16f4896984f2f8905b603b8363258605b22f9d2c317fd0d8e03b802506c617bca228905105e1fcc41885f302821c2c9e28d8d066e16a40768fc31c163e62385c5ef10fa366c6c58861066e03b47e28e0b1f3917ce1b18077004a2414a2288310fe620bc3e8816302f217bc6688ccd227a0cdc2d480ed13fa28247cc89d7262e24bc7059a1933ce195c664436380ee17cc38583ff0fbe4f141b192928fbf05046cd8861066e4f7a385c0770d221c2c66845f3aa9632cc9318cf682db2ffc61c93c5187d01de0b688f7258605b40b186550d2201dc2f9833703764bb420d81f1112a05e41e2838b187e66bc5468a9111425e8c63b849315ca217442c8bf9135626b410c89a312862924cc784352576231c1ad811f06d61dcc09783f7131606c450987252c6517ce0b1807725da05b40f88201a586302a0b6c16d04022c6c3ef42018be605b403b816325da05e434885ef1a26357c68689ff141216cc4a19317125e266c10088f51a3108069768c8b1a2616cc0658ac102f2106c44a9689228e038caa780ed1816080468745f382c601dc976816d0be62c0c58ddac922792c0e0b1807725da05b42f987df837648646bf45f38d2217bc6898d5f1a1a346c16989ff22e2032c3318665139e29246f3416d8fbe44f4504931735061f7c89e8a0314662824497931713fe1d444a189fd13ae03f4320816d115601dcd0686a302c605e447a92ed0d2234642de834b1336322c3e188d510ae21cc9e885f3025e12945819a3318152c0e9768d19158205e420d88952d125194241945d0e760fd43e894b1075a207c68793b105e61d0c98d98cd2aca176a4cdd7b51be22c0a3efc16300ee05e420d88952d1205b447a88ab25da1a442f78aef1a2651dc4a192c3231a2b9c61c8ca30186120ca32945d0f86491439d973f2e92) (q (ReplayFast.packedGroup 6 0x16d427a8c210b8e5bb48e390b88bf323eccce87c30a3e170c2fc856b17e659ec8b2971933a50c9e07d8c2f0ffe3e6a0dcc17906de106cb47821911c625f471692a323c6022c11d82a107ee000431b968a836f09ec1988955066e06dc03e800900b61a443bb8a93151e30fc602869d11f630ec3eb92d714b229745308751125625ec519931731ca3f341fe8219064e30bc0dc8c29019616d48a3881d0236038c3c6807322c6457458d8c20837322c434e86af0bde66743e1851f0b8606e44398bf3025e15ac06a982930a1255619882c5036e01f4004827b0d2222744aa841b06de07c45468a91066e01dc2499a79135626b43f187dd2512250c52493e73152231444388570ee2329c1de4973825e073a4aac0090eee1f84602477784f607c403e4331836e01f4004827b00b61a4419b8493135a25d419886211abe14bc641812f082e03240d988b103e23014716841b06de0ab41dc820b05b5105e0f88c3e866306dc19b827b092626b4524894313564a24215807d030a0e2c0048691113a635c9f398a9118a69e4442860f1112221c3b7885d0fa21ddc20d836f03e205e41fb8a8d15220cc45fc8a1300ee30bc064926d1342262c61d85cb039e30a44c393d9025e2abc20b94728eef09ec19b800931ae15fa2fcd99d0f8660fc439856a836f119400440f78d364ca203ec07d03b207ca03ec38b001201f407b85f901ee06dc03e8776908f1044040937125551dde004846502720e2c062827b001217dc3a2c8fb1a3114be310874512aa5ee207bc07d0716002444580f71e4e2caa0dbc07d071600240db852f0bf33d8c595452f80fa06dc1c580090bf2119461e80c5100a0024232889d04f60cdc2499a79135a1f9c29785cb1a1d17e632280090d22346c57a8af90376229422d89b5192225044a289a32512279c21a843311b623743bb88471112628a0dbc38b00121a441e2888b08c203dc0db93e716564b6422fca5907fa272a15ac51f20c61f0c2e18bf30c5603540698b430b1d06e634e851f18aa1f0c2e188570ac212942fc41b7969a03dc67d407d8716002413d807d036e06e464e8b17027223ec22f41b984f623ec51d41b7801209ec07b872d10c501f60f9838b1be601f41b7800904f630f40c0847d267a06dc5a6813908ca0cdc24989ad12861d140e780c3019649dc99693291b0906de071836f0856002413d8691113a06dc5328a6908ca0cdcd3c84930fa21f9c3ee87e3135626b45a089792512250c524921327ce62a44628b3f110a221c381899124da0fec50981b9046225cc15a8320836f002444e836f08560e2c09c836d10ae217442c8337146206dc95182b9056e2bf454e8a9b08ca69e486087dd0fc6375a0dbc13906da2164004889d100a1a442329a7909261f743f189ad12861d4452481cf2fe662a406580c909362a843b8407d80121a445928cfb156a2ac409c864506da2274232833710ba2164d3c84930fba1f8c4d589ad135e4a244a192dd27ce074c30f81b9036e01f40c54df3801203dc3f08b4c987b016c47e4afd883245da51dcb25027205924dbcbff0cce30fa431c8fb169518a60a094888c2f2ffc61f8b17113a499a2f9c4190c2d14be07b869112861d44524852f28725fccc5480c3094a1e3429b85651a190cc61b784650fce57ecd3c8a5906621d445fa84191475117e2fb8c3a81ef658c07b41658bee33e2004c05b00122d1a03ac7c30f1d002613d81f108be016c57e827b169e19149358da3001223ec6d04009881a19140a0869106965d9cd4a91db135a020c03a816512861d440e797a12fe6218c004445f84f6016c2f9805b08be37cc68e445f80b6335c13d845f0be707c45a7445f80b60cdc34881390c8a4d8c67e836f193a11f499e8da301c628c41b68c8110ae106430b93370c5232ac06481cf128a251c4f3892b2fe6045c08984a50b2e13a4039850f1ae909ee13d8c3d0be509ee2f9827b1a26117c66885f5914a116c0a08691257625044d1914f128626b494488db0922183c1c891bc8be7117c13d805b0d22367466b89b71a3909ee2f986410d2209ec2f9845f00b6335c0a093c51b461904348913d148a45c44ff88571b0e250c3a881cf0bea030c06484a5289a32aa2f9c45f19a242042f98c38a103071c22f8cd100b63674232870b1b3622c40a08ca91b320cdc24989ab135a4a244a181cf26ea032cafd88dd1afe362c3e8902b8d465e9a7ffccb32cfa2ffa7e6cc05314a2fd27e5c46108ce30124bec2b9056e1bdc01388972c452476439891c88bf25f461e845e84f7119413d4a3b86620cac5fa8a3b17f13f0e22d84671815322e0da81bb1815117e4be838b08be0f146458d131ec7116c0624c8b99163d869618c389917117c1b7897d193a366c0fc841b26be221419b8465264a4f9a22fc45f12fa30f689e8c3594122d1698b8938925b322c840445f92fa33dc445845f1e4e344a22fc97d19ee11844458691168a366c61a8c3d125a117a61ec1c708c2222c34883370bc624ec6c580cb2d7235fa61acd99069630d42494b458fc225f207bda6901ed2c6e42b8c3c92fb016c6ce897d163634724becb4512fa016c64e8b47a58631025a2c05b11fd2c7e32b978292fb016c67e897d1b39283ecbb8d1c93df0ae417949e581965f62489c5b921410dae1e280c5866e22940dd86ab0d22177c7939a8309a2) (ReplayFast.packedGroup 6 0x4afc4c680c9022601cc4fd834f2139263664998ed34b51676004859c8b63229c0fc80090b6225be6cb8955a49e23fa2d8c1f902ea114ca0880e3038e582c45b92ed337e255432881530b62673c15c833708ba2adc4b7869f18e925be2f3891b16c65f8a2d8c1f908a605d4a0880e325da25540a9896f066e1174d058c750b7216c24b7c45d19092556004845d19e9229e4538d9c927b63ac6bf48a783f24bb467b8481001236449278d9b116e054c0e381312b0e0cdc22e8493135a229c6519049213a08cc1a68c7a914f292434b81f9001236443288c7724da19946bf870b1189206ece289232c5119fe5a6840719f5161661784cd184104c6098890282cb0dac0b243cb988233f4cd08cd682db635cc6a8c3e826304c40b683a1a58630ea0b6c1310b0a34646cc8009026a07e41d08cf910be2fe466941318b0a002409a81f9026205e444a83a119163d8434583cb02da322c34583cb0cfe002409a8c51067226cca4e92bf0c8e1af461085a72d9a30ba33fc459335d0f2e8ac8c0a8743179c32896612cce22540bc86b328ba120c39c9805027a241435082370de61ff42c584df229a3ac48d48151258d08de0bc8235927a0fd209ec89502f2120cc0285e70ca25984b338153083606c49f78097238a39b2098c5851886002409a81f90ca2241492786a10cfe310c5768ae91a26334467b95a707fe66344aa8e11026204f419c89ab135a26c409788a711524c7c4d1898d14664b1c1e5842f10ae08dc11a831505620e849e387070e02206a42dcd1319a2366c42d8cf68f071c2c6bf45b1a47633ba2c2cc79187a002409a81f90ca2179c48286a10b0a36645788c3b15e6334c34581b5334233e4bbd9661294a1ce42318a8d22ce04bc9c18cad0c0631f4a5896712eed16160048135120a1a8463c8c3d0d6607e432885e712de05e444a847f2ef6599cb3094a5300a1ce42c28cad258e180ca5886f711a259c48bd878303625ddc0d983fd167a125c4d589ad136603f44a192bf17ea1a2c35e81d50b2e169c2d880c30ace35e25facca118711616004813503f230f463c890512de5dec2f386512cc21ce423f8179112a6014b3386a10d6605442c287fd22f6478c037819f07f116162f386512cc222540bc939909be16124b7cc830d1625bc6488bf51809324634583ff26cd25be3458bff12de32ca641ccd11872668467b4c79890222dc0e399bf03f205d4a088c3d0d66002409a86510bce24143508aa50d02246cb30863d111e30c4b3f912d139632b4bb74c3d801204d40fc8bf9a49e24125fac1b522b12d0e22c928c964721c48ae4b1ba1ae41b418d8fa095f304dc4aa4af5895e159255ac18304760fda224d17f08921bda558c1672f512ab6232927295530cdccc547bf8d1606d43df894f1286075407e89fd23be6352550da6f03b51e2e3c598c90cd64bc49634a9d82ce10349254a9b82a23ff2548d1e322f52a36a45923d128618448924a6988c24382532cc9f25ad28ee2f39a8e946326b449c4a13881a0c9a4f3d7fd23392796d16997693c713d467c49cbb26645324dbc69724e926d622d8697037631dc45283371e4e6a0c03b97a335125f644448887135a1f74065877132d9268661a98ec86d711841b58492931711946e64987810210440c74977869631e24aac4551c226004cc64863b1da45c4d3787df0fc327fc0978665094a2924bf288c48fbf032cc769a6f13fe198c4e791348eef215c19b84572f451d1622b89e48e17215c96446f3a46645ea370d29131d91b2619b83a28d0701ac2c58c108ccf45fc9fa461781da4dba2fcc68b0d7a27f44ff89d704b615da0eec59b03ba555a12dc5e70cc6146412d86808beb542435e459d83b614fe19b929489eb032c29f948c88bf116c34588a533ee4aea1b5c9ab135a4a244a18df0866319bc0d9937a864f607493f84910c3e183c9b9427b8fce1b8496741dda8da1af20dfc41126ad03162ce93e880fb48ec34192c480b711549854009801209ec02d8467037e03141a5807d0bea1c2c3a28d1a80fb016c0df807d018a0d2c004827b0d222aa45568cd3037223ec66a41bf8012016c0df83371b0506fe004805b08ce06d40ec807d04f61a445548aad03723354707869d11f6334ca128ccd0d9233740ee87c3333a170c28f89e327ee15820dcc46733e64e6c080834b037e263a02dc05b00fa002413d81b906d60cc4654832686d707c45ff41b980b6002413d81b908ca32a43798862837301f402d827b00122c8c47d87df19a5016e03e800904f626dc0dc81f100fa002423285ef10fa016c0ad86291fae3f44ce184870bea0daa0dcc3310371105e66a87e1196506e603e80090c2e06e420b8f411699105e3338008837301f431485ef02b6002466a81b908ca11f47e8432791f630ea0dcc07d0c5217bc0ad80092276109496c8977196501f6961807c818b002423381b504f61a449d5996f2cea5f643e880e301d6032c687985f1a1901f61c5800904f601f423281b90eee30fc60580c5078a0c9a0dcc00900fa11941c58777181606e4062433183e209ea193cc0b1f8630149c98a6111f64c5c9398c3a837301f460580090d224b6422f9678836f118422d8cda80fb09ec03e86550012016c2f7833112aa0cdc0db841b06de07c420b891d15262a3c45888fb341a30ec3eb81b917ea0d5c19385f91852))) (q (ReplayFast.packedGroup 6 0x527429f8d84818f06ec3458c7734de0cdcd4197d9135626b406389a31286292434592bb037622840de97a3118e4c2449b413d84b6117c2fa8d1b027a262c68e413d84b617d409881f903ee17e42418ac1157a05d435a86510bce0cdc308841b027a4914a32944506e61cf433688b516c61bda308c483112a0094a2297c30fe620bc68785a9214117e60fb8483112a096c2fa813103f21ad432885e7025e054c0a59171004a08dc8d48d0d066e5114be192c5105e244c68545f58bca07dc2fa848303f205d444a98050ca2599c35a85e70bf2106c09e9465288a1cf43368b6325a117e609881f903ee117c0dd825b34de17942fa8483112a05d435a86510bce009411b94450fe6272c8d492c91b0a35e49b0990a8beb07e422f86510bca06ecd37868b0bea368c6c3877725911796345812f281d117e0fc86510d16096c09886a111ea117c68e85f90c0612943ef8d0d247617922fcc25b026223d422f8d1d15822af40fc868b025e05448b88d0d0b6217966858c35147d117e22b813111ea117c2f285f583761a2c97599f51e4d17960dd9a6f0d16361c91d8aa91ae9117e0fc868b026204bc0a892bb08be45c44a18aff1602361c4ff85b1147e35d22d8c7b70b9e16764aa99ca8a7f48ec60b425b84b607da1e8c7ed05724c0a1e5c6b1112e609a1b1c6f710e212e4d20425b84b60d8c99e80e303f21ad40bc83d10ca2179c09883cb0d1616742d885e508ca0cdc29f8ad915ba262ca4e8d850c8e52946b197810b925e5c30086f68bcb14fc6bc45b18b3a0f2c345825b038e0f442f3869f0b6226ac4d689b32512250c95f86bb0dfa183c2f293311136119446d45e59ace119491d937711b516c649c825a8b3b0f2c345825b06c64cf407184178b521f9c37743cb84b60d8c99e80e303f2071c0bc83d102622bbc5758465066e24e44d589ad1362275c944894312563c6c6c597611afe032c4c881170cca16bc46d8d6d110a5b3212dc3cb06c64cf4071853f06c60f440fc813104b6105cbc58d86882f071c32885e70d3e57c428f85c5082e4cc4af98b0115fe45fa12dc1f907a20d8c1e5868b267a038c32885e704b6361c6bc977b2cc216a43e884cb0be9096e0fc8363267a670407283d1079604c407181c70d6a05e432885e70d3e105c6c7825b1b4622c4a52966f123614843d8915084b716a4d058cab0d3e07e43288131321617e44fe89ff099a275c12d8d7502a22554d604417a67a071c35a88b7123659821e5c363267a07e40e386b507a219442f381311b3a22dcbbd96610fa21fcc48d8d8b066e1a7c49e43638796105c1e8859d19062ddc7e585b107fe66841b1998d0dc204bc4d98c29257e48ec37e8c208b631a2c7e58bff1ffe3bbcc6093d50c8e1f442d98ccd199260fc2d844178796235c0fc83d10ca21ad40ba9721038e04c420b8cf715661a2c232898b066e24e467d949d13661a843078647257e178c67798ed19e660cc67844178796235c0fc83d10ca21ad40ba9721038e179c2ce81311116118430c868b082e1a8445885e507fe0d8ccc698b5025e26ac4d98665195a4b1c98f9289257e21ac46f86bd0d761f442cb86110c8e0f3c1ad839318ee26343dc8e0d089e0ae437b8733108a0d3416f8423201117962f388d72e42105c45886a10d160cdc230888b1276178c0658ccd2662332a20bc4610bca105c1ff98b715ee1b84bb08d848bcb1a2c23085e5331a62dc4d98d8d257e47622f2ccd5199a1794b3c46198796118444581c70d6a07e41e886510bce16740988cd107fe607c96c927d092204bc6cd86650cb6226c4d686a118ee250c3408603194626440ea87b91afe030c2a28b852ca2362a30bcbff316e30fa1e5c59d0c2e0f2c09888f50c2e07e41e88651026218643df87e116ed1efe5bb868b0f7e30fc614845d066e25aca4e89b30c8e4afc610990b305a30ba3f0c68b228663b4d3787df22e21f8461f46198c2e1674641461783f20f4432885e70b3a04c435a81c70c322c0457f8d9d19ae33f434588a70d4222c4340845d066e60c44d889b312564afc37e8d75300e25546c385b30c2e56e44e98d8f00e612942e4920292ab148c91d84af0b9e052cc9d48a78b3a335c1ff8d9d15fe2c040e383d10262368c22e896b0dc226cc6c392bf2ec2642c6c7425b8d3e48ec12d95f91ae91866098886701c6255447a853f12aa1a2c43383d10b3a07e409888a71b0a33c419b845d0c3225aca4e8c731366191c95f8d630d7a642c3af8597130635e24aac86701c607e40ba83d10ca216740988cd119ee117419b9831135a26c44a1892b114e35fc065936b0226045c0e78d8b00e616bc09781b11ada545421148a7890222dc0e381750d6a19442f3869f3186246c4e5863d2cfe30c22d8cccb334233c21e8c131001236440ed85b119ea0f444d08d9687a300240ed977b0fe60f446c445b1801216746678d9103b60ffc2d88d9708c21b822d8c0091b22076c2ce8ccf228630cc06585b310ce038c22e83371b2660c22cec1f703f2167446b89550b3a16c400489a103b516c60fc80091b22493cbe4859d914e07e400485b112de07e40ba838b02622014240941101c616740a98a8d058a673c7e88337213a20ec421883105c20b7c87590e721da3d44808853526192a360fc848102ea5044071859d02a61a2c19b8493293a26c44d986471256) (q (ReplayFast.packedGroup 6 0x6ec098411384b606e4063807f11f2368c6c3807f03e2032c19b83a108ae114c34b818100fe0fd44c881cf036619940f7813d01c626b44938113092e061c47c8b4e87eb250c4a5973d135a294c3cc849711f22d3c6558d1d037e10340e38c8124a6335a1d0c69700fe0cdc065849306bf0d7cbec425b8372031c12d8c3f1b0a368c23183a1352e367a1d0c8f900fd096e12d92c31851096e12d869709ea0e8212dc1b900fe4b0c47c8c408373096c23280c707ea361456d8ad718521a5c0dc43f58d2a01fc19b80cb2586124cbec8c3f06bf26b4193c665027b1a5c09e425b88ca096c063807f064e0d7c6c28ad915b62b5c56e8697113a26d419b89391a1a69e44d6933d0fce29246bc88c501e603c442b990886bf031c03f818107ea04bc8ba920b094a215c34a8465066e032cd2589392fb226ac4d689b30cca4a2452489d311b623142d788851b1a5b346b94327864e11941af83f51426332a1afc46500fe04bc09b920b066e335442b8bd0864f2cfc5a682b1913a1a5403f80cb127226b409ec943149225ccc9040c780fe002406388fb0269031e158807f027a031c47d807f06be23dc5a78c411b4206d455840c7827a0ac403f88bf11ee2d3c0638d8711f636842478cd710ea3274bff8d1d025e06ec22b99770a5e2c0c4d5832718aa32044d183fd11365f34b2c448f80fe23ec6d08361881a04dcbb38327935a26bc4a192dd039e062406180831aea17349c440c78d2a04f403f88f705622d3c1938cd7193a5ffc68e812f2576031c4a18da1135a283a193c07f11ee103409b80c71b420ce41939aa701c6266a193c695138e123c68e89b1267a24acd46413d8562135409e846500fe23ec19388752ffe4b1409785f718762d2c6b781b502ce4aa44a892dd25e90c9e23283270bee0efc2f28b16864f30ec5a58cd3036a2a7209ec46500fe135447d8337056222fc03a8875193a5ffc09785f7027a2d2c193852f09a2211c1fe835b2cb231f203ac46500fe23ec34e88bf0bea14fc55680771356199432d95852fb2357c1b080c300e917d623285f71696284c66945e5826e2ffa26ac07f09aa5ffc15880c7066e10ce219853f155a01dc4d589ad2512250c33298e91322187c3078b3f23b6332a29fcb4b026e334a26ac0c7025e10ca22fc7ad27524cd2219c5f71b020fd606585f5039d0d865a0813719990ac61b0807f056207c48ba84a50c9a0fd491d88fb066e119424989ab135e26c494489c514664b0c61d8c210fae63a42dd881f0c1e186c3b5983909e10fd603f81f1018e0cdc23283a1092626b44a183bf00ee69fc61442b185620d8612d807f11ee2d1a1afc46311ee3102158c25b018e04bc19b84650bee684461d425b83e201fa09ec5f71a3104c622b97d8818f23ec03fc25b018e344c29f8d9d114a00246c881f9027a493c668833700fe33dc22f89231c3d01fe0fb807f03f205e4063833704b6344c29f8d9d08b600246c8813d0d4206ec32885e7026232b4963886b05621edc91d8d6d06be26ac492848f07fa06c403983610186614c6c580ed250d0d865778aeb0236044c2d280e31b1653a41e5941886bf1edc4528aef15d6268c4eb84350bca0ab46c585c507963cfc37b87ed31910ac612d80c71a2614fc6ce845b001236440fc813d249e334435081bb0ca235fc06586951b5a0ff420581b118f6025ccb5407f83f205e4063833704b6344c29f8d9d114a116c0048d91027a493c66886a1037619442f38aed15d22bbc5758131025e13546bf80cb0d2a2644d258dad1282362c1fe840b13460f2c63d843508660acc158835b06be0d8403f97831ad901fe4c8894712562504944869501961ad40bc86ab0b5e045c90e8057063601fc47088850c2a22241fa89a9278e079428c86f9286d135600480c71b2204bc19b825b1a2614fc6ce88a508b604f435081310f6e17d40e780c330a613546c545f5928628c22f2c7e71ce514fe09e88f5026104f612d80c71a262bb45748d9b027a26d46ce413d818e096c09e8989066e14fc0638d9b0d2e096c68981bb03f200246c886512fb25e8c0658782827b04f429f80c71b3607e40048d910ca205e420d81b10012031c6c885e703f205e432886b3083607dca32873d04b6344c19b890d15c904f612d80c710b6009412d86b30a7e031c6cd86971a2606ec0fc80091b2219442f38131112a598409e8ae7231a26440618ca31afe1a7c964923b2afe180cc4194a1109a17142a2942d09c608dc34080150906073229fc25b018e344c6cd8697025e04f495d445f84b6031c6898cf713124c2209ec943135a096c0639a831a25031e12d8009018e34440dd8aa0818f1a2c12d81f9026204f40638cdb08be493c65c83ff0a7e23d468e84610dc2663468689b324764afc51f8d0a8a7f096c06381f908be493c65c813d026214fc66d8c43331914fe0a8812f15822af434589ad1366250c95f81cf147e032c68585b11a19117e12d80c7027a1a2c22f8cdb18860cdc4b5949d1366191c95f8d0b31da48ec686445f84b6031c68d813d025e45c46868cdb0d16310c19b896b293a26b43238c892b26342a063c13d018e07e492785e5037669bc345845708be217c6658337247652743238cc888bf33c419b923b293a191c67741bd8b726af2063c1f9027a096c62185e5037669bc3458185026220140048337018e) (ReplayFast.packedGroup 6 0x117419b8163027a01fc2498169135a250c100812f2ffe07c40df4201866e031c0b286cc837f0cdc0b180c7227610cc0b1811300fe1a643268d87030e36820b6c33702c6044c0638cf119fa33e434a80cb08ca01dc33297d882c701fc09e88fb0226058c0b481c702da07c403a416d9162179c3578875266a15247604075827a0cdc03a836082d30cdcc6a89170e5a31020b1c07f027a23ec08988b10d32179c0638cfd19f213542328939038e26ac998958519e5044e089813d818e058c0b4813d19f6361468d869501961b2209ec16d00fe07c40df816902c601fc4f3813d165506fe34b816902c601fc06381bf04020cdc06584f50746303a100c16902c601fc4f38d0c837f23e40df416982da01fc0f8816300fe1a6432680c702d233ec6c2867f0d2a032c0c383371b3e24ec47c8da282d3058c0b4813d167e0ac45a7413d827a117434b807f32c6101c6c3849101960cdc1af413d818e01fc6788cfd0196227409e893882d31a5c0b1807f11f205a459f84f5169505a6063816300fe23e40df8337080e125c4d6894302d236040658327132105a6063816300fe05b434c88f9037e05ac2038337092e26bc96e9313135a179c36388b7038e1204cdf9ab50d2e13d40b48d63192a1174100909d339e5e14618919706ae0ae41ba83772d45080606384251996681c86d41bf8d2e278c678416382da01fc0f88337018e06fc621816300fe124c4d689af12864b741008b4d0cfe346c0b5974315f235cc66a923b095e17340978afb039e062408690d0840301fc100807f080e05ac24b89ad135e5ff496e93131bea342a0dfc16d00fe07c40b681c702c601fc34c85e7018e14bc22e81bf0cfe368c93e83371116226c2f193311b1906fe03f80c702da058c29781c70bce69dc0df990104b6418cbb0889b14ce65cc57f425b84b6101c5a081b3169d096e22e92d909222d3c6c7833701da096a297c1c70d32179c45b84812662272c2979583186114be35786990bce071c45b86810a42148c24099bf356a19341fa817b004e5044035918f2b8608de43b979e837f2d2ccb18da082c701fc0638cfb02c6279c66d4163818e33ec34b816d00fe071c0df8cf902c607c459241bf956e2acc47c976119fa33cc0d9c0ed046d058e19b86990bce1abc0b18cfd116e1a04998851919e603b43ec85ab25ee15e43c689df125e4fec08b8cef018612bc2e6856482db13540b681b3069663542978c3e82db05b426a81b383e601fc48b88f9258601fc34c8c3f1882185cd3e89b682db0d2c40284d531aa30fc0d984d5069663540b68c41151e01fc32681f315366acc34c85e70d5e22dc9a189ab1362275c4958a33037e170c0dc906327b2462c8f188e9242906fe61780ed0fb24c6c2e681be8a5f1a5c27a8c2889ab031c5bb411391ee01fa02dc07f169e35d457c864b19ae044c02d44d188aa06dc68e44ad86ea4f3a247c7130ec10fd60aa8ffc86c301fc47d8da1169e0d8466b43a18d32179c35784af300e17349c49131327506fe6178c210b0a168c2bd413d827a26b20c3c0cb0b6a1a54bb389ad1366250c4e99451039d04c60a5985c822704bcbff40c780fe1adc00480c715c24b0c04440c780fe04c40c08699018e1abc0c381bf0226346c0e3933d11fa225445b83319236463a089c0c700fe044c09881bf030e367c19b81810d32193422b9977135626c44eb9289125628cc93c8da30d8e225424181f12636463c5a68d8d2d9a137c6b985bb01064ff477f41bf80fe04c40c086990d5e06fc44a918f0662071c99e88b712350cc6098818100fe06fc44a918f0996044c0f886c7030e279c68c8b2b0662343c07687d90b5615ec6298df513b10cc6595807f231e1a6432696cd09be342c2dd80831bbd06fe06388fd030f01fc08981310302031c47c9901030e2bdc6d181bf038e4cf4bb080e31b1a08de3f38465066e24e42f19a791356186c3309734837f119403f833703e22d3457b99010d32346c4528f2710361344d4488850c3e183c310835b0fa21f9c8c791db0f76363466a947b09be53a407884bb03c64cfcab94187826201fc08981f13202174447c8805030214ac34c818708fa071c99e80e3066e08dc57f8b4f2ec2363c12d8497037e0ff42068c8119ae0dbc9aa935f047a01a4448956f01f21e9c8d6425b935a26c4495921f1bea35d211bc6970ba21a643578465113a24e44d589ad2512292409e93e73152030c442878d0ace463c33d891a830f01fc0c389e71a39061e19b869700fe119444e893934f226ac4d687dd0fc64a2452497fd027a4f9c51a98a915762afc06488870ee104c60638187258604c2100d7fd165504c634b8131022601fc34c864d0bce031c3578a93151e30ec0b18c41112a06cc23f88b72ef61f440f9966125da132c39c823706fa21ec0a881b9185e1ff407685ab2dde45ec2bd9791066106e683184df23c506ce03f8201345a3142098c0c70262061e9618c3e82634b0c089833700fe23e4620889d08ca1a5c34c849334f226b43f38a49027a30bcc5480c30f1a614a089c1b900fe1a6406386af04b6060408981311b0a361c6c08895231e12b44f28d0c826301fc063825b022606040dc86990d5e1a540988da31b3e225419c918f095a346c0dd874482631a54089825b030206e403f86990d5e0cdc06584f51b4222548c784ad1a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241d080eb25ca34d2075c3a111f605e434e80090f863fb4cce86c70c6a2b3469485bb01d634fc3c796a50dc25cac8a58c6306ae2abc7fb40eb83b215b40759762874323ec0da8009074216762398d32874323ec0048ac71592529445881790d3a1f0ccce83a10b3a1b1c43887dd1a7a1e3cb5286e12e561bdc1ab89ee8fbb07642b680eb0b4a5d8a364c8fb13351aa649e88fb0012339c9ca8d528c6b3fb445886c90741167656383a11a4d100e0ce97f087430e840a5923a82c7044c4c68009080624f447e893b02c63562239c99119ba25020b1c00902c61674cd98a35148e29444a481b500124e1c2398d028b3b002431a8d0682c706d400481630b3a66cc51a8a51129226449c38d7a8cbf0024694459d836a002469a946b129e67b20b1c00902c666cc51a8cdd148d058e2e88009191a1eecc80857902c64b14b98859c82c715e42f385d1320205e40048acd1a52197cb5295f102c645fc0dc918e8cbf002469f889d0b4a420a31ac47331f510869978a348807002409ec93d1ab24b6c6734113931a2624089813d12e50db6041808118ad04f6004836d1836061409e815b15c2061409b800911f6354c6ad8def0d8e3f4c2da85ab1a6a34fc28f966f080504f60c28009191a10846d2864d0bce060409b86af11f624f45668d53027a1804bc093a90c6a5b3444886f70a4a3ccc0f1915e8c6b002468388a51aa634fc31a87d50b5617343548d34827b00240c28d290b7604f231acd531a7e1f542d587ff21f5184e3eb87e71a7910866d2864d03021a7435788b1038e529423e933d1c1a264a201c0091a0e06ec4e194a286db262c0c28425227204dc49e836d038e1a740c280091f92056c326842108a6339c44584032d3910860ad88b108961304abe44038fba274c083939686db0cc432f800919cd0cc60048d06831345fc31a413d81061b1c7e9943f1de5044e4c480091316353c00481850312044c57099b306da3562089c98d127a23f4063c0091ab204dc0638d070c264c3cc7d8471128a4a249f3842125ba187c30783910319031e0048d590d3219340c2958b1556179c0c086af038e4cf423e80e306622e94089813d1a6a51ac0658927039e252c5298a3510ae3b04abe80c7096a564469443318d321abc44888b906610f4e448837d26bd06260048c8d11fa24f40048cc3030a10940048ce7026e100c4e38477136e0d34445816b0012274c96e899525ea06241e98d2900e653ca4e9c94514b6683a4e3c00908ee292c4ca8a5b28e235624dbc00918c526d62e481632d9926863f3859f01da5a0a4cdc0091aa5264e48d844d0896463c15c957d112e4df24c6c0091985262e0048c1a931325444b9c0091a9d25be6a987931a6925460048c1b03e224ea4a3d2811a6924f60048d5a9277002459b4937819632f2459c8971165248e35a8cb6922f08641a682a49227087413b48f1ad2e1d6c27a88f291c32a443fe48db8d461edca87983f30a6520c46a48c58f72457245ac14906e24f3a454c85718a9229e83580931d6121ee3dd984a90d300ec434485f9eb60c74795485b81ba1a7cad14847a95e0bea40dc6a30f86215c700986e8fd70d3495747e38432510a3f0c19f30f51d8e38987628fbb43340f48fa08ec300343b042b391520acc21a47bfa59246da02cc059000d1e0e40289048eef1184aa8476bb1d24b5455647618a4651fa3a2d4c50b9a531cd48472d8f4e158237cc5d327811bbe09794748dc319340bc85e70796529445886990d5e15e42e193310a3e45248f185610ace61ac218999d2b451b36326849f1fda2344d5446c9b39619f4706467f867263a43eb93508c6b546422646198a3e0f2caf64617a87e5fc222cc45927e5185619b96ac874719f41d146119f7e55d22fcc73711e112ae37f84aa8bef0ff485f45f584c26442228c8b708a117960178bf68bc714dc60e45a3904a304a0fec71103f916161d696de8aff1a44bf945798ca22a6a29fc04b278514be2e4979689eb1fbc3f587f301ca1bda26ad7f5334913461ff976c899f127426744c190ea680a24bc6932e79124620f988c886718d4c1443a38cea5c9a1b5c4651a2d0d86358985886bf1c9c60c43278d2e518a158d03f1f3e0c7c864425b8d32193417d82f3040302ccbd641bf912e058a0dbd1f10a29061e426887a82db44c4bd64169912e51620b2c1c70d32193435785e706de060423e97f5018e22e4bef41638c6e2244a0e413daec2071c0f941138c16272c64c80f8818f112444b8b5c811305e434c864d0d5e179c29691cf06fa309c1fc407fa77a6afa03ad3311395016e0e388b7267a500cbbd400980b6002403f80c715c204d435b88fb11f23654913808880b704f403f88fb02c6044c02d816900fe01d40b24169818e310c6788cdb0d2a032c19b84c082cb016c0b1813d018e01fc0b284d1037e0d2c0b488752ffe3b0409784a506d605b20b4c05b02c601fc34c864d018e44ec0c38d871a1a2cfc4c98cca82cb031c6788cfd19b633e434a80cb036e06ec1a597d880b7058c09e807f018e23ec089805b040201d60f8816880b7044c03f813d11f60cdc0b180c700ea21d4bff92c5025e059402d8cfc840333f466d8cf906964eac2bf41bf9b423464cc18b4a80b7016c68e4163827a01fc47d816282db361c6d08b4f019616d4203942f135a12520b1c11302da) (q (ReplayFast.packedGroup 6 0x17d25aec2eb2a052d3e3978976969b018491f4a9b953669625a3c0432da1035e16280d68cdf19bcd424ac1947e2b047fc4a3d8cda28f25a1c66f29092d060ba81ee967f1c548e64b3d878e390a48fc91f1c8d2cbe01f96c28f031e043fd4b2b89b655ba592cab1242d25762dd895c962f575c1c14aeb8e420144116834d045d2b9e5738aeb21a6094480a4b05a0320b3c83e4b0380d255ba580cb0121e613b47784b0189ce13a477a4aff8b5e16cc6354af195e243fa57bc6db10fd0e3e7548ef7059e3b2a1c6c38d20060e3c7dd438d871a0e647e34aeb95d62b9a56ecadd21f109a613490151d5209d4804426995ee09a41358ef495f330dc2078b3695ef434c1368ee295d7097c12a90088e931ca438087492ad657f20abcaeb02ad2bce16c8f5095b72b6c8274af1a02a0b3c83c4aeb95d609541308ea895df3df41678f8c95db1c0413696530bc90286050956e95d7405477a825320992ba653e85c924f52b9e8268fe504d64102572d0f920260b647aa4adda0ee0b3c8094adb9fca0b3c81847cf8c9a1f3a56cd6e71d4a200a564cac916e92b5e34d947a8043004c0104ac984662e72560c2531da92afe4278898957b041c7ca40218042058406c4abb8356065c31e49ef8e5e48d2070c33b13dd02fe05f908501c1299e19b8aba8217042c5334abb86662da255bc333066e318215ec2c505792ace861901307263f4a558c6b534412ab60bd81ee95571cdc4014a9b95363e3417e8f8495531b6c4014a9b86023cd2085c11102163d52549d4dd0f0a47b4d214a919efa3e7c1c98f72941f283c77981091d29108621082aa951f010cb2a4a8da3e60fda53ac02b1b91299e744810f1de529360858f58948f398c72b85f11bdd290e7f7830306023eba0cdc063007e066a139ca431d5209cc80a4a4384ce099477a4a3facee09941278eba946b5fe48754a318ada1fa2509c7072c024e42507c111020a3ea24f7c3371769279e419835693cb0a6c1ab49e38f0a276617094ee85170a2ccaf49d385ca48da4e3c1e92e31270e0d481f8936f01a460848278b662db2284c82728c10f8e1f1863c89f7258c4fc89928337066c04e84fb0a124802285c03f0a15266e298903a932b16cc6b04993900e583a4c8c71b05da3b6a490c2df281100de01b892109511c6638c945a931b2c140418b6a93170f249dd498999ca08cc62f402d805a490c9a298d092ef160c8c3497392ee35341a48c5e81bb0d3406e4951807e5baa4a2c945173e2eac2308b90928b2e845dd846d172524ee0768bb09187230c5d08469172515662ac893188ae11945d548c388ae11745c846a98fae1aa23eec78732191f1e597808516311b8607480ed18291b360e08b428d532fb43ec8bdc81c303841614559974211c45dd4497a3da156209bc6df0dda1f1a075c8dd114a341a044c0091a9101fe4c68089018e061407581f9026e061400488fb00fe056c3ee86cd1f8101fe09b8185058a01fc24b86e10d521f74aee46a98c9a179c47d869d0d5e233446897ef1d8229d409285490d511f7647d87c9858a0d52370d20b11a21f722fbc03f3475108601f945e818f03ac04488ff0012330c0c288c3058a01fc32686990f9204dc0c288fd127a031c4c5842110ae55f42fb86e0884306d400484211ab1230e0ad81370012230a3eecfbb1faa0b6478b47c9826e0614162842522723f24305942b01923d0a210c42114851b361a18d528bff36cc3ba459d858a1f721d0c651277a63ccd20439b88f650141f9408992e624f4075895101120e6c47d80c9058a03744a281b5001216721cdc089073623ec0048cc3026a06d46d3439b8012330c04488fb12760e8406482c500fe193435789310f921b343268f210d8e17fc468920b1eba067c1cd8f428bff15e416295b72bba2fcc2ff820706b2148c8d0985d30e124c60048cf912621b1c9c48f550b76337a498c64d0d5e1f221d0c1b5283e0e844a0865b2f69044e80b838d218d02260048089022666cc43e893082270b1404480dd019223f449d800900fe3c843638f551312331465e8113064d2626004820d131234dc6329a4d0b5e35046f68d2a931306d4004889d2fd634d2044c8fd00120224cd9887d058a00240648f5d1e4651f47eb8989198a05046a5498988420c9a044d9010ba224ec32a869b058a1abc00485e700fe15e44c4885b292e035c05880b3016a526c00f920b1d825e7c962855d2a7a20c42c88991134e672442997070cce10f444b8088932332fc9238cba9313032416280091b8e3c847aa8989132233141068c64932326446a085a51a561d7c2579a6a9323614c28f883b104a2934c678590931306d43558697113a0c9c4a0894b1352294c959494586860d5479c4931858a03740648f5c8fbb5774a9d97ef23611f267968f2310b622b445888cb070e269a354c77b0f91125e326869d0d5e3c8c42d88cb14e9044e3cc849681d7044c075893d0d5225ca370c47b02ce06d48be95330cb64de2354c00919861aa409b86c911f611ec004917d2a8e196c4ab8a6111ba1f5c6a946c980123562354c009198611ec49841638ca2058a31ac31120c9061eaac82aa82c7061c96340eb92e6044c0758162874311e48aa40eb8d5224f449d80eb0d9206d40048c4f1a0d03ae0048cc311f606d40758da7026903ae45f80eb0c4105b62f3816c81d7) (ReplayFast.packedGroup 6 0x33ac0048d53231227fc4a189c9191a16f40dd91270b2a04bc0a98171266622a22cad1271036195c675800915a22b340ba86b50d6e614445385950c5a339c6a98c6306920d5cb8084690466327a2cac6b7224e00245668ad119d6206c453817530a200246738d5318c60d24893865719d646244fe89790b7a05d41ab8469046647942ca85c11a7e03b4ce34595a24e195c00481750d6e34d42ec929509ae4e64071867532e21652453c65702ea120c44a945d08360fe40bb88a6915335243648d3527a222ac454481b801233ac6a989c9191a06ec89397e7249e22ac40d8d4899df00246948d5318c61da41a4874706ae428a40dc0091aa646244ff875112861a2c35b9a6f03aa34d4061881b18a933ae0048d53231227f494492791ab5229e0ba9773114e06c266fc6791459336e104938a99af4bfc17d41d38d16074c9348aa08b13215c2c44cd5a29a0e1a591caa50d421eb459186f699a7087437b4b8d8bce2e32667c9cb26b533360a08da89997002469f4cc9aa423942662cd3f2ebe34d265ec3c12eb60ef265cce2111b9211e8db8846996f11f4a0b4cb3801234d2643c373260132163da9668973b50ccb75421f843e0f0a513ca271739307e19d8c1e98171a5c6434af98ca232124aac05f18151e3e34d878e8c272014309474984aa1d2233fc24d15f1066e143819a8947128c4aa45b188ca19fa0b0c1610b6121a61cb886898a3104462847cf8d321f3a597c2c52ef1264e37d89928307060cc0a43d191760f4225fc871097d2c561418b2e951f09f4547497da49e377238cc55d0e311e2e103897c81a3127c58a403380660342250c6dd0f1506e625081b8897b1b6c25e4cabb15636ea654cec30b2113461e284d092ab15e44aa45b18af216c2653c5ed2859016e35a805a8de714e437941dd8d0e077248dc63112352fee5fd946e974b1a645d24ca38d2e5ed2645c009191510d621a98bd025e4962650c0d50bc1322628f85c122ca4da49d646098cae322225fc4bf0c11307e07697e096cb23d46ad4a018fce697a4e2d28b272515ce6728009173115be2b9856f023122360048bf089e32d940048c1e899f00245d442d38ab626fa056c1bb05a6190421a98bd0266216405640a9b4de34d203cc1bb0d121a9c5508c990bbe44f4c5e843513fa27fc5008acf159634a442c885d0be204cc09f8c87128629244e293eb0b720754c54889f0f3e02a42678a1f09e201e448346cf8fce4d44afd4435b2365e72159d8ed179d05c60978153261e35244a1922c815b19042ef84690376228434486a70d7662f44fe89ff14020acc42e89a3190e250c52486cf111a10d405692b5118e05c470d4c9f91d640da64cc6412c591146104820708a22ae22f0c20729fe3ac21b2c68924dd0ace23481bb114227f44ff89a31492663c15992a1118e0d943b8449d893a17846434c958b7216cc68f4c93997a2c849888cba9297252c9a64c918db654e2645cb9b080a2dca644c41b02f2053c04981b0990f228464349e993d2198cd4c4c87837626a24eacc87131a0214585479781923232204c409010e292ca75818e8a7b03343cb811713aa14f2643c18501022632642c19d32d5301e0419754974307045d046c98d922fba5edcbdb001235025f5cd5500122faa235cc0708d5320e1938c871ba1320619d87d934bd31f622d9a8898f3101c0b58455208931dea23940c98eb34d46948f491a913196032918a951b5a24b068a8c98c31934930806180c2026a3c7c78f104a2192030c06100ca463a629c8f917f1062e3228139031531462048ce6989f275c6948c09a2d634fa601c1b51811184e3099aaa88d7300c2358cea9807380cb108c02953b4924c49465d989e294a233c009162500b6233802d0cba2a72498c0091261313e98b92a6988700245f746cd8b5664ba0b3c1670d99310625a89b4987f148c06980f6987b043c76949a5934a5f4a61dd54306565ada355c6ab111650ecb3c468fa1563cec0868ed68b131a3c2c44c398212043c7414c35821a3c32619cae1176530be5b08cdd135624e2613cc271d3130a669485af1a69309e74882551d1d308664b8c1d97e21f9c5ec4c1980122f125c1c0091705305e0048b72982b0c6c7f94c1398263c540868fb889f71c0427d85e49827041c07f8f68981f0b9c8d34c05980a439a05dc0fb2f6202ec2c64c0b830205e4b5a8098980b43ec18c907697a3003c023905a96032c045e843e38ef248921f0c3e107c516662cc8d3097ff1dfc173871b1e992fd618d9074859b0b3474445998b3216b42cd8d20895700c42554a7f97ea29fa5fccd5300122fa25fbcd4f17db00245f34bd1a1ee3bcc27590f0859b3b2c1668ea885fb0bf4182907297772f445dd8bec97eb00245624bd197a23c425f6cf95020642825dac77f176a28825e8cf3902123d525ddc10f02023ea25dac8b11a29036e17780af01b52ec653a8e2e97573c5c7a985f11eb9042e0858ed51e72043485045999a4a166469d4ac18c5e06c251fcac1147e40d25cfc8492d812e76b1796351487290c9664b9180d207a4b85427384e63fe476a826d21452e160f498c696d7283c5b58ed496ef11c46a84b4f8aa643d23d2c00b34710afe16282be8f4320ac5a746cb8f421b2c3d24b7581660b94a81499ba13e13a44cd4b6b957a42823a7c4eb0e9e637a2fad3912ad6))) (q (ReplayFast.packedGroup 6 0x5a3c019800908a205d456880eb029f19444fd88e32b59028e09080ad224e493c4a68c3106ee673c35b886700660024228868b1a7e028c2d49a12826704cc49e40ad801204cc0298b65015a00246a48d59278a330a056c1210d6e449c4a6886701c605d445b8033001211440e380532d1e02b43f992cb0c4e18dca6d86a5201e566447180eb801234d40758c62815b04844a68c3106ee673c35b8867006600242288d49227a282449780a3801234fc2d489b701ca02e4893968f01c6014c608805f03a60ae43f58c630666028c94a8d291a6a195cc4380ac810b18dc9654053a24e014c328980d0d6e048443380e302ea00cc00484510d165f9c0428c8d0192354c2de87b2810b22dc0e386b51e661a842f3891b339e18f43c48893111e2c8a029c0091aa60024c0686b70242219c07185bd026a190434586b9141224bc6e88c8d00a62414c0686b70242219c0718481038e18540bb81170d461f0c061991e80a7014c004980d0d6e449c090886701c616f409a86410d161ae4504892f1ba2323445b848101ca021432b89cb1c1630c4ce784d52cfe333c4db8c1125965dcc00584db06ae64aca278a0d18c5021600485bd02e204d2029c009301a1adc893812110ce038c0ba85bd026a190434586b9141224bc6e88c8d2d1e673c029814f120a02140bbd80d0d6e048443380e30012185494a8d34829f195c61899cf116e5a3c24080e51822135400584db120a0464cce99d882330ebc1d48176810b03cc24081c70d461f0cd5c8ca1323d014ec0686b7224e04844338135037a03cc61883770012038c0ba85bd0c821a2c35c8a09125e374464699cf116e5a3c24081c715a2185469485e1252a045c08c8085029e088c69a80c300e6318c89f970d00a64a6452a41bd801216f40b8c6410d161ae462789fc82c3053c10f413f971a137c28b413391ae449c0ba86b50d16002409081c70266195c09f90e902e222c455286a10c023ccc28c8161066263b42d980cb13fa27fc0de8943139e21ac29d84a50c0604bc99986651c1a3314b6685c924ca06fcad04161916238340b0413f80123524893813303aa0cc48748b1f227a28244978657001204fc1b2c33318c504ce09081c7224e05d435a868b001207541b285e70ca2105464a86bd13fe273c0b888b1154a1a8479985190a4a149c19880cb026614ec438886b094a180c0a581511c1a1bdc013959909ba1cf457c8070882b179c46b851f2cde2532198c009066234d21b2c0090662197c6598d49094e1f7a198c12103aa05c40e396b921d10756345807d1995074e3458009191a5de48b441bd8d42002409988c50f2d05c646b894c827f16cc2e492952b72038c0399353105249c2099c65126326aa409784a5285d0486019833081d70ccc94a40ad8b9e6a4203cda9d00f102a6345886281470214c45407d81da105a03cc65702c2173c34f84af258a128c2b1949b3582216a019c009159a00cc03c81710376449c004807d02c202a203ec03300f206ec0049a6f0d9201f469a403380122b3401981710d1600240518d4919ce19044e28b64814700cc0b888050d1600245658acf1a921b24673913d13fe250c8c680ac806700240198cc3199a3522019c009224e2b4403c8171100a106c45a86090066028c47a86c8814701e4004817103761a2c3538d491ab6177c89e88a513fa4a244d485191ab62294215847101d6695465c403383761a2c35388a134de074c550812f026604fc2ef8641227a05dcc5e89fd13fe009c42b885d10b2268c4eb8c0b093a250c52480a3077a46340ea88c7113e0d6c3cf8437143e28940ff89070db2147401984d30fca16a42bd407982e2449c345800900f219441b28d29037a1bf44ff8943257604bc47a812086cb449c03c865102e206ec34580091a5216e437e95b113fe69bc64689431a6a1eec0ea92bb0d3e030c09798530c0634fc252945700e60214bbb8c6280f306ec550800900f233346614079a24e01e4328924f02a604860048d290d92191c45093eb06ca1c2c69a4079801235240048c990d161aec4ff8943231a3234504892f0ea2449c03c8d291a6a31d49f68857025e5c346318333024101e60048c990a56076c03c841502e223d434586bb13fe250c0048171231a20146738acb159e02b4364441582e223d429591270836514c1ad81750906321ca3281710d161aec4ff8a49128627f44d185df100a06ec353800915962b3c69486c90b7222848b7836510b2302c651889f086a10dc3c687710a32323410c8225055a1c94bfb962480f306f40048c990d161aec4fe92890a56076c0b8842b103601e422981e929d21f440758d5a80f305c40048c990d161aec4ff8943231a32343dd85c5224e106c1e2852b071620140c2865f0b72356c238807921b6443445f84150d9627c44ce40798012356c03c86c89037002440d48a78b7261e20dec68b001234a46ad81bd19cd206e6948d5b1a7e38842dc80ed2845170619d80ed0231165620f8483112a22d4b6a4171837610ac89381750d6a1a2c35b8009159a2b446a989c9231216f464689ff1286292467581711986333495d9a6f1a9204bc69a85e70ca24b2434f923b10ae180c9df84b90d925c743e1886b0b2a339cc89835d218e431486188070bb652c4864459580122b4456691270d6e5174b3094b10e7259c4bbb8cee82e3) (q (ReplayFast.packedGroup 6 0x1ba432886a10bce54eca9e87193482180c467814b25f5147644b81790bce194425f83f707f20f2c3578dff0a3a311415187550e5e1d5c64785db1cea38dc1848e1c8a3b590cb278e070872478225fc8970e7a08f42ff8e271889088e0bc86510bce088c39e83dd07ae19c4339844b1a123952111c41d017e25f432886a1044612fc28e85791b6238ec0d185070c0515e605f897d083a088c71884be8a3b25f4350851d188a590c38c869e8a3b1a846d88e3b20161edc3b444bf8d661abcb278c45120606a46d54223883a02fc4be84bf0446577470a4223802602fc20e85e70ca205e4bc087330446232c25f8013017e10742f3865102f21ccc44b863d09c21ce44be83cb0dd61ba437286a1117e44c480380270262052c16086032a7a154c3028c450c4221145bd8ff716fe169c5c044bf802602fc20e85e70ca205e4bc0873311a2088e4be86db0d42179c98c9a4103464ba45068c450d7615745da9032817f225c37586e90dce1b6c0bc8651249e1a842f380bf0446457498c9a4111aa052cb838671355e5e0439e84e125d20fdccb2841d2e220bea111c2232c220d6635a87be8447004c2f3865102f2225c31e84e1017e1bac37486e504460bec17980b3004e04c4aed42238bce19440bc88970c7a138439e86eb0dd21b9c92786a10c0e10741fb822306b2052cb839965116205b21acc1790bce194444b863d09c25e0437586e900261a8430193db0a966594095959a85d307c499542238ca205e42f3873d083a225c1fb88b3017e1b9c372924f05ee10e450582c282a3054408081091e8d05467d1810f1e1d02fe3e187b9002605e432886a10bce054417488d1348202fcba9415191a21f0c3dc81790ca21a842f393193482088c05fd6112f01004e32886a102a24c641ac801311a215ea009c51d02f2179c328960b112e0f2c372924f0022004c35086a52ae256340a884bf083a4c644358359240e00342bc87250d42179c1ab87b905f2232c1618681017e1bf228ec5990bce19440bc800d0022004c2bc86a12ae256340a884bf263221ac1ac87252c16002c37b93a90f5a1a0417c87850a3a572c2c8451d8022054498c886b00260d6435086510f5a15ec0bc86a5083a0d5c2f3865100161a84c0381512632493c1ac8011097e21ac00986f72b1a55c43d682f90f0a1db42cc851d02f21a9420e960b240e00342bc82c51e4a498445f880511f603e42eb90b300121ecc0ec882716a1175e2eb8f05223a408cd56911e8baf3afc80987010bca258c48a879d21f116661ac8151263221ac35098070af2004c00886510bae1eb42cc857a8baf179c32881790d4255c4ac68359300e15e41e585d71086550228ec5e7249e19440bc86a10d4a56340a884bf083a582c90398071e4a49842bc851d141a1df42ccc6c70bb914762cb85e70ca205e40068011002615e435095712b1a054425f931910d60d6439298070d4a1074b058f2524c2003c005924f0fbe07c428e88f50f720be490387e501f2166499e8009100230823f2c6a10bce3cfc0df8681038e0794b964599914e16623efc7bf0bce19440bc800d0022004c2bc86a12ae256340a884bf263221ac1ac87252c16601c007851d1aba5a9446588d10dee1a0417c82b903991efe47d81f68e4b1c9437b87ad0f120be23d9c3590d4205e4352841d02a24c64328958d0af207dc46888fb06ae096a1acc151097e1a84c0385e702f21944352841d2c163c9498c958d2ae249842bc924f11a20d642ce8e152bba423442187b3182e2da462f8c5918ae033c2d68f548f671ecc0048cc30012083475490130f2e13b468f47b3971e083475490130f2e13b45de47979e42405c29a90128b3b23442f39aa30eea0d4456a43598ca21a8445f862111f60d642ce4771804a01fa392c6e5079614a2385c40b16e51bf622183fa8d4b194435246d990c22e3a365c0b9299a461434046bbabba48bca9e40ad875a02b2353c76f06d11a960a8977e881305ac204469f91a269020e5c1cb056e3fa219ac33526d905f62f6817d06e23a8a345c0e901da2d6a32fc6770ce21ccc9d443f186e20fc22a1c21d0436150a304d2291d1a0f0a303c65123925634b689a408af75634ab882fa8a3b265428e453baf96624a28ec95d1ad616bc6be44d59ae2533a269c23301da3e0a251d04321ba09847734497892e0b0a24ed1b30ac20bbca3f437f811e5b6a0c4d17f23c6009c225837f031104b60a5812c8123179cd628651004e5984048815128e5050634b814110c2697223cc3c3024e0eea228c5cf15e910dea32977b20d64cf2207c40f171d10d6b7a83ba882f19dc9d487391561105636e821d19090e1635b807e8663007c0088203040e5bdc06c87bb05e5088e0278846843f1f0ca10999c83ab2d845cd81d382de11e496f92f8837b292c23b933b28e105de63d802516e505c68088393218104ce26b929682430e1485f40ebafea5b5a056c3ab0f7e181a054c5611bfa158a051c0171021014e351946680675b141e88cd2804b02b409081c70066028c0998025171a014c47a8009224e19446ac80a91a6900ce3458ccb0b521af44fe89d702421adc099886701c602b402988f501460094019800908a2071c89386510bce1ad46ac80a91a6a1a7c03c8681342a34a2051c0ad0242071c893924f129a22dc0518b8d0d6e219cce780b901c6) (ReplayFast.packedGroup 6 0x123c3d34811891e326a3f5c48f23e91f9624796c48fbf123cbb8417b891e05ea219c48f08651f56247968c8f7f123cc9d47b9891e64223d9c48f310d1ec624798448f5b123cba4479d891e60ca3c5c48f306d1dee24797608ed3123cb4b4747891e53f2392c48f23e51c8e24788c88e33123caf6470d891e478a37ec48f29891bde24794b08de7123c9d446e9891e4cfa352c48f26811a7e247931c8ce7123c9684659891e4702321c48f22fd18fe24791828c67123c7584621891e4602302c48f0f59180e24786f6804f123c01345d78bae2f9a2ffc5ff04d62c222ffcfe504be40222f4cbe90e8e2f12200c40119cd175e1c5807e8b63453499e95f48b3b30dc63145998e1a00f413584e72aba65122bdc2eb234d14ee17582792c8d14b602095e08a530024536451d912a0814104848303020fea10fc21f1599145e10382032dee54ec2bc42f385e654f42bc4505b33a15e227cd9db03c1138e3369568899f123c10394fe898b4844b83885311a912e666184a180122e3a24fcb9b17524e4c5f8448f9512002456843f181d2118c29d436389ce3c020f5c1eb05ef0bdc2bc42f985f215ea1a8c5210ef61582151c41907e108ee252974e846b1a142f441318c8605ac09c8083257104a6a199a9081cb62648a9931480fb16a4232807d0cb619644b4861b11b102464d589b313ae4afc88a402189f2141431e401f923602dc03580f4802b22ac00a889502f25a24c02847f083a0ba492780e5040e080c00f8021001218140948ab880432a1400ac0150906006e47b81f6802b225435980152f0e05e4b669ac5017e23d445580130d42179cc7088e1112a00540bc96cd11ea22acc7080bf249e1a8435987fd0de6493c44a86b302f219442f38234802b00540bc9ac50bce1944b30801311ea23dc26f81f728ba120c8e28eb0802b02fc92785e70ca2598444a86b302f2329c27191cf00d6005499e848328ca14b40cf91a92631005644a86510d66179cb3080bf09c649540bc91cf11ea1a84247924f002a5dec04887fd230e107400d87790c0e0d4431f40158bce1944b3080bf09c600543598895194e6b1447a88ab0d42073479991ed2796008429483630bce1944b3080bf09c6005435988ab112a329c0e68f3311ea47b435093cb004214a44359a410a922352010c6b311563ccc44a86510bce598405f84e324aa05e48e78ca70d42123cd6288f70026493c37685210ef60e1c25083f7083a63d401090070b39024644a81792d121a8435986510bce04c423f83f9232e1dd411d809083471a84438871309721c8a0b6c4cf1a0d008600f924f0d42107430380bf0ca2067c98c8cad10d61bdc3d682f305f2582c0b6920f3191007e92786a1083a181c01082f305f2068c24f8633003e6a8c15187be803f008c00f801b0d4219440f8819f02da0734301854b1e65127e00d8179300a12240f882a3843e2b140128a76843f002454241a391ea0d5a010c19f004104b6096800914f22a043ea8a8a825b2b4c56187d5158d0396553800914e5008646893188037493c350841d0026194445882a3003662cc10f812d0ce605b200dd4a5116202fc35082070036072c3d6986480370ab4151924f0d42107430380bf02f2194424f80e5358a180c35881a32d2a221400d80212a81006e00d82470ec63c2450680e3152e2a642d88a9e86b3305c63142a385460d6225fc06f07c10d6620e835686ab16ac2d28d2685d32a540048a6e8547529445880bf10621ec44218fbf039604b40e387be8397081ca8c412d889a0f547f440bf817e179c32881792c165e0205fc0bf05d204b40fb88fb06ad04b615188970dd2004c0bc86510bce1ad431e84e1025a22c4098847d01d504b600981790bce194444b86b50c7a1384174809d025a493c1e586e72e0e0e1c0e581b0854702fc174834e83970f544e5412d85d202fc0bc8897025a0d5c2f3865107960d64296412d85d202fc1a7835507ba0ba405f88970dd61ba400981790ca2179c1ab88f5097e18f4270812d23c6145c244412d802605e42f38651112e02fc1aa83dd05d20d5c25f863d09c21bac374812d004e072c37586e9002605e42f38651112e18f42708027017e0ba41ab87b9249e1a8430386db1086131417c913132ca232c15144c5817e0ba41ab87b90026194435082e123da2fcc0cf93da897f18c4418883f0e810d5617480bf112e1ba437386db002605e432885e707ee1cf43399617069e04b43c58fe885d30d5417481f686ab02fc20e823d05d20d541a6946512050ba605f8355069a107444b8179047a0fdc45986510bce0f2c37586e90dce004c927918f0e72138417482df05d60a3c0f894730002052cb8380270876030436385231aba3e1c37080090d150ba600986db0ca2179c0bc8355097e225c8c784e10d5e1ccc20e823d11661a841538af905d2107444b8179047a0fdc45986eb0dd204c421c996505f10d5605f83550eaa107444b8179047a0fdc459924f276a194400986a10a3a180ca4c84c5263225f432888cb10b615eeadb85799706323228ec0bf06aa08f44be841d0eaa067415344c58c6220c43a044bf8d4223443e182a3898a6902111c2231fba0c6c7bc4223863e0c547bd40bf912e1b9c372801302f2194492785e7017e25f411184bf07f20fdc28e97810e6618f415184e10af210e477045798dd6)))) (q (q (ReplayFast.packedGroup 6 0x322c5f88bef24ee0d6c0ea421b84360bea217c8f90b96061c47d85930fa2002415683210d922fc45b0889d11ba29744bd989087a700245b0432188c61194278418791f607c462188f90012172c1568bf116260cdc44e846514d22e6c0c0818723da05b449c8c7d13561f444bc89a3251216442c69a53085e2a8c0718637178a0d6c30f8321208a08c41fe83f6830f002447c8bf1113a2c4c19b8a69173606042e586af040e071c99e847d01721d1c1fe840d08220f4c5c78b7306de2ed410c8a6f042e22cc996844b08920d343f282fb0e221c7427181868e8f002447c8bf1113a2c4c19b8a6917364cf405c80e308fa060423282ad040e12544d5897925120c849f38231110a187c1fc8ccd208a2b5c1bd8bc50ebe1d1a623c7b910ee059209ec13d183530d66568c3495af10a41b784268b3b167462347cdabba1aecd1b804b15ad1c3e3bf870f0f9934360f98d0990de68ba681c4dd0eaa512a67ecf451dca043486d4cfba21e414c18490aa958f2b1c1734c87845e29cc6434cf7804a2da267ac29d06ad33ce0578069004d33c6386844e987330e475b8ef299df00241ff8b9a98ab31545db4ceb95121a02672cdc51e0e393a560c623158130e675b8c38919f1cbc4674b5b85262d6a66bc36f0af119fe672802517251036004840d162516761c5867f0b3931de6328c770135319602f8c6499a700945db460d81fa27f44a989db2b3a18349eb4749a15a3cec7fd8749206d333e0ce81f8999b11f41fd4cc98d6a25a2662c825288a23fa037c06f2af132f608481031d0932b60838cac986b3c4c0888c349973194443e41db83b635122c0c6b10b0132de132903a8f8318ac2f587410f8132d62de85ab1a751c2e004870a9967038c0ee4b87970e002465a4cad9d6e3c4c07f8f3c974f34140048ba68c9319245894ca3a15640e41889066994342bc81e831120d1327e22e84691a090c5e7ca909d062e419264dcfe9089a11f4afa4c99895a4f742434c8f8dca148438c4c8d8832121a644c30120f5321e38a8844990b1c6c11587ba86f363241bc860298f742747a882c920e531d61db8585279d31560128d4e989f20943a04c4587620e949e746ff8dfe139c39398429883497cb7e4c3f912e463a162c2c5347923861628f6c8af323842bc4c37858a56d2365c2c50d95150e2a185788397072c2bc48c9919215e235dc2c50d7510d621a8578984362ec2bc4189831215e220ac4150af1244e4898578893b12742bc4331866215e2019c0330af123164628578981742ec2bc48b5916a15e25f4ccd70af103ae075857897bf32f42bc4847908e15e25e4c2c519112ed61628cb685a70b141694bab858a33222fbc2c50bed2e6616291b8970730fc2bc4b81858a3ad23d2c2c50f492dfe1629638826f0b1409b43a1858a0e825bdc2c528551426162850890b70b1442d43d187a215e23f1c7e30af1245e48b857890f721ec2bc4b79ae1a15e222fc45f0af1096e12d85788f831f042bc45f38be615e248ec91d0af10ad615a857883230b140c84b65858a3d3207bc0f70af12d6e1628ed096a30b147b24b25858a3daa591c2c52b652c7e1629abe96130b14a814af5858a345256ac2c5276d2b4e1628f2295a30b147674acf858a592a566c2c516f12b2e5e485788b470b142d14a41858a290219fc2c5067d2b1e16296f8958b0b148064ac3a55e15e23f2c7e50af12ae6d608578940b0b145024ab1858a633a556c2c51db52a9e1629722937f0b144df4aa5858a4ef2550c2c525a52a7e16293f895330b14a644a97858a66aa54ac2c530212a3616298ee9517603c2bc4a89858a5332540c2c52a6929e6162977494ef620c2bc4a73858a5b62510c2c5144129beb2c857894db0b14b1d4a55858a5922525c2c52b5d28a61629408943f0b14a4b4a0b858a56a2114c2c5045127ee162945493e30b14a9b49c9858a4ed24e2c2c5233d26d61628a2893530b1490249a1858a48da4cec2c5234d265616291848c0b18142bc47af8f5e15e2177c2ef0af10bb617685788437086c2bc422f858a08ba172c2e50af10bae175857881ab03542bc42e785ce15e216fc2df0af10b8e171857885c30b842bc42b9857215e2069c0d30af1086610c857884570b141154227858a089a1a7c2c5069d0d4e162835285770b1415d47a98f5215e21a6c34d0af11eee3dd85788f9b0b143e642c1858a0b0217dc2fb0af10bd617a8578843b08742bc47b58f6a15e2112c2250af10bc61788578856f0adc2bc497d98aa15e23e1c7c30af125a60c0978092bb2f7c0048d46929b23b47d349498b3e268430d8968927b04d45f042c79c4a38bc1638e04920f2e9c1ae8b9891e3189431c86371d45238610c841907712366b438bab05ae3f5487a85f12209233e3c286028cbf25249a6448f891e197a2a1c48f0a85072e24781ca9193123c6f34189891e062220bc48f082d00ce2478032827f123c09f4595891e1652462c48f32c9014e2478052916b123c8a248a9891e56620a7c48f029d03ae24780ea8bc3123c2f048a5891e2a3244fc48f1881218e2478b2490c3123c558485d891e2ab242cc48f1369209e24788f08ccf123c33341bf891e06fa396c48f0e591126247844888bf123c22f4745891e1d1230cc48f0c3105962478164897b123c25e47c1891e1f0215ac48f0569206e247929a8f4f) (q (ReplayFast.packedGroup 6 0x3c640878fc48147011c43e8187336604fc01981f102b6028c2e586af16ea330c09d86d1219637ec7ed8fc5084a0f64088863d27323a7c26f9198827b10a42ce813c827f011c01981f102b61b0c0c385cb0d5e20ec418813f05be0d34214859d0da22e2417093ad126e3d3a09fca89164a164431584df2b961b2a051c6c30c5a061c02399b310fa00cc2e586af040e07c4619815b01462dd4661813b1fb63c64081810f1eee3f1407995cb0d960b7a051c5cb11f2028c0df913b084a04f67e786d10c522e22051c6db0dbe226466186d107b6432a023c18711f21adc47d8047018e2eda023c5cb0146506c32686990066011c10081f10bce061c47c86af040e04f409f80b901e6572cc8686cb03ce07a437487b90f16311c31e9277095a45d44379579075a47f445495a1096e011448b815518521df20aacb6918ae316458c8c0d262104fe2e588f90b261fc4549933d027d04f62e5864d0d32081c5b18877029a055476088a90e4204f42c9413f808e172c0f886990bce061c47c86af040e04fc5a88831152604f40e38219044a109c321940302a230340dccc51166d05460a88f371f26040c84c413f8c9a179c35785931cd6079c31e900501e61ee209ecb511062209417d40a38c9a1a6401980470402172c0f888fb030e23e410386390c6e137c26b84dd014619ec54487890b0e149c8f69411267a10e4125813d0dd25f045b18602827b1adc30b913b084a04fc09e8c93171104fe1a682a903720a8209ec6b70f9e42fcb1f813f018e2da2051c4dd09ae137c31b86390c9a1a6401980470402172c0f885e7030e23e43578207014604f40e3843f0d0207bc3c38643132a11142c597ef0e2635a41a691cb013e333421386a5227633f409f8c6708ee312a09fcc29094504f616188010f0e573c2c840a389ae137c31c8033008e172c0f8869911f619342f386af040e003400e80b927b61784308860b143610fc4128a4b15be2fa2023c5cb0d32081c28f80a92be257cc25d8047027e1e1c32182bd17060b0a023c5cb0a3e57cc103918b28362c9405c80f3321a07a40c44033830e2edc47d81871ab2061c60d8033030e23e46ad81b50a3e172c23d889d19ba67b44a08957064e29845c188dd0fa263da019c187176e34d401981f3008e028c47d818711f219546ad8c1b1852352406581b501d211ecb55869915f267b4199894f18c604f44a199e92eed028e32a81870b9623e410396b324ca065c0ce808d1a92482c48c84b52d9a45840df8849311d011e0c38d35030e23e46ad8187183617bc0239523030e2edc23d80e9036a032ca86898e808f23ec0c38d58806720fc47d80330146011cb5a883517d1011e2e580471052164a023c82909ba135c31586370c72189447d8033014620d45f4800d05f65564025804704b6061c2e588f90d5e081c2c8867b0f1207cc0e9875b0eea34d461484111a52129c6a44411a16a4464184905883a706c41fe86030ece238cbbb887d091621541ad8d5b1836074c4cb8ce883a7074c23d8b93195e3f6467140a38e1e1f32019c5cb01be00cc5448a6d164a137c48c84108067028c05c80f500ce00ca051c0df11f6061c2e588f90d6e081c0dc842f008620a48b080a30c2110be06f85cb082106e63af82970432031c0dc4411986a3bcc61c874683732ebc5d68c35320900ce47d85cb040e02e407a971500d6506cc8681b9293e1d5414a8219006610442f580f500d65ad4b8a87150d5e218c5cf8c6d1e5e06c40f944118caa07ca0dcc5cb017203d4035941b321a5ad4b8a87150d5e081cc8b81b92002233c0e59a450e6219d4195c6c510c506e632987b31a1a47420c3c5cb0d5e081c0c381b9017224e407a97152d6a01ac033941b057e10bc2d7883f10522fa4d2286750656194c3af975d09ee1eccc9591d103e62124d17432b837224e42e580b9030e16bc4149a450cfa19ec33a842f01ea01aca0d82bf2d6a20fc5f48715321a019cc6388fb2e2a0cac47c832101c60024357868f03961d543998a670caa119c60b84110fc91a3e1909001052a08644bd909b09161a3a4bdc585173e589a2d7c1b90172061c49c97152d66172cc6388f90b5e25ec15483fd13451a3e19b868e934700245f891f716c125ee0048c171832641c5e745af8b9606e405c818712725c54b5980f500d6506c15f98c700120d3416f8b7300121df460c85af179d10be0dc80b90b96061c07a806b28360afcc63971500120b8c1738835085d24e619581b90172172c34d851f01ee06449d647e580122c4c24a8a9d07a513c6414983e865706e40c39719017200242e5832b0d36147c054804b318e2dd4c7b8503105210be1528a0d16e50cae0dc8187017247fa0eac00917c106e647d8c43030e06e42e58a890b22075447c83210fa222741959a7883ab23e444641b98372061c0ea842f09ae00242e58b61179e13c45e24747997a3a4a278c33709e106e60c3842f09ae137c31580090b96081ca74869b0a3e2e0c07b80a90f0a07cc1618b75118a03540dc870d0ef65a3c2229481134e2e3a278c0e90b5e3e620eac5cb03aa47b4224c8310b210756418842f0c72189431b86af0c560d343ba832911f6061c2e588f90b2207542788453087223c41fe8449111913c60ea83f907fa223419084498d92002424a89ab01fa4a249f3861f255a2d820eac0090916) (ReplayFast.packedGroup 6 0x466c25b84bb0012318c12e9034897715645db903704ba305a1e6c8fb0ba200cc47c81f103d202a43dd8b9d03c6083419881630cf6672c166834101aa33cc3ee8b830d8a6a444148677118a28b444284bb109e1d4c45a876d2e1221e4272852b100a1adc8cd83cd1942328c381879f144a27842df84f1176e594444644f18012318c0408b368977466c0888c0486830d042979932896f0444137966d18c50d0605487bb0ba223ec01981e303d223e40f8820d173a0cc40b186770d8a079c45e884f273264ca0b1cb830d361e741a088b9117664cc0b14341970611342258f6f057213c2166c0a901ee14842e887bb147a00cc0f8820d170607a40f1869b059a080c1a08653097612dc93b8f6f09e30ddc0b144bb907e246c28a44b781521eec07b852117060b0c17b445b9de630f47434341815200cc0f8820d03d20b3411280f70cea1eec2e8856503c6079c357825b236619340568f2524ee0d0417b94dd1ad10d0607b85d10c9a00cc0f8820d044a080c29086750f7628f434d86af05be4fc448d918f06825f7c44b86028683109c0aa8ec91d720c4477242cd81ee14843dd85d10d364eb401981f1041a2e0c17c820732660b0c93b837706de2b5c0b1825b05471eec17d81f1041a0e2c2958805106205547768e871d4e3bac01a86a682c7174432987b3352102a601981e903c607c434d85d102c6116c50f80a92dd60a8c16683a10682128e10386e50dda1dfc6554341943e26a41d042cd943e51fc3b08521059a096e12d800913a90b3615f82cc854726746428564815300cc22d8a1f03c607a40b180a905461a6c2e886c5107620fc2b285670a462a2407c83a106fe46ca151c45b143e0a8c35d8ab12a750a8e251803308b6287c0f181e902c607c434d85d1054607ac63d844d104a19ec2b184a5068230cc25b84ad976e04e459b434186821ab2151c03303e2116c50f85d102160a4c547805f0946078c0f481630d3628a42678c87095a0a8c7b7812f0cf6158c25284b700120d04a058b9a896f30cc59b8bb7039f03240e791730afd128e019845b143e07a447c85d102160a5c25180b914522b1c6b444a3943e31ec2ac847781922cbc79c445b8066078c0f480a9315d0fd60248043021506460f58b0905e5058e05498af0bce23e434d86af143e058c3408521032211341d08b1f133a15240f595c904f215640648f2b06223cc21d0d53b064320ec17c41918bce1abc57a4163943e174401981f10d3619ec51e8563107612bca20810a815323ec01981f10d36174428f80f301522e340b18a1f275a158c41d84af288e042a0b1c64d001e0fd4a4d9580815300cc07885d10a3e57cc47c869b11f6058c008819116122dec02580a90e5a1ec42f5933110a6212c1e090cb170e0abc83f9073126266ca0c8c51f0d3617449d68563032212cc8d9883b2a75058e28f869b0ba2287ca3f84d70f1d00ce19084770a3e23e434d85d111f607cc01983a10f762e0c07b80d509460cc4a3d82f3097663dc8d986071052116c8c5863709be23140a5920b02c6526c67884892c3e11aca838fa688b7179c32a86af0b161b044318cf3173e1f8490543a18ba200cc23b851f2be61a6c22d93ad0ac620eca9d91b30742342428b87a688b7147c2e884770066116c2e8851f2be61a6c3f68831104a51ec2b382f317021c848d984b7074112ee23b85d10a3e57cc34d87bb1706128ca3d82f331ee1c848d987ed096f342430144b5983234a2251c51f0ba22e0c41898f688ef1744329916509ae13c428a97190f1d116ed3694e8885f147c34d8c76818f0e2c0634321885e23ec1908d58885f23ec621832191f210bc00483210d162fc460e8b6117b22274072442f91f2356c69f8c1b176e22740da91210c3e0e6a207cf8d1f2a20c441d8faf1f5a0b3c7be8279062a3e121eccf8d10760f647d682cf1ef90f663af828f15d614421c2cbd50b4a2efa1a2c071004d0cf610681f3182e2274004834514d22e6c16c826917510b6644e845b211d09a6004836f08fa4cf422380e3055a061c23286cf17b108b68988b08841b08b409e8385041a2c1c5b3840f08522e2419e9095201220fc41d826921a643542ff82d929ce3d0a106c385027a08b42ce8429201208345b9413d845a1a6c2e888fb0f76167421488f907b215949d682fb065210bc5c78009027a2c8465f8cc7095e280465d442f882248ac38e91bb2e51104636890bf02b6049cac043d991f608b421483d9082212bc0ad887d0da22e3c09ec87d02b6002457099b302791046208838591f20e12208c9d5013e10a42ce8ee287b30f6404f84290b3a174435b88f900fe43448678ee3131a13a474543d98f76174434d85610cea10a42ce822d11f614ac35784e511f2194c0dc81f3107e0f648ba88ef274e402484a90cf196e3b8a1ecc4290b3a056c43e86d10ee243648678b8b1f9108b634d85d123920f643dd8b830aca1584a3d8b5d009240a42908845045a23e455443d9a39230dc114856486db64cc67943279e523e0c081904284b70db43e342019c0a397416a8e2e83a7389472e82cf1c0906e6288850d274e18dc5a64155981a34040dc413b8d36174454480a9027602cc09fc04b01ad04ee2e88a890d36159c41d8a890d36159c0c880b91775028e47d86c5030e011ccd9887d0066172c0f8815b027e028c661813b1fb6))) (q (ReplayFast.packedGroup 6 0x2b4c5c084b10d76056454c899d15b205349e68a9a829b1abc0c084190c660ef41f383e50552008407bce251c5e0b2c72e40d181021a6c2e8883f106a1d7c054856731c6295435d40a98a462a240c8408191f600cc0f880a9041a2e0c3dd865301461744357814d107e04a4040933d0302058c068815105d60ff407b41638bce114425781b882a300cc040818101464cf42e886530f762e0c0a6883f025220c419488fb03e202a410686af01a20bac28180f702a205f40dc81630962008c37a887902b20f020bec62b0bd6259c28683c1096221e20b1c18122ca25a40dc84b102c602643198247004e114c9e7812f02fa002460b8495162654044d7417d98c61df464b8d3f02fa15c418a8223184e09b47c8417d8efa325c69f857104463a441368f8882c7574451683c1112221e20a8c18104120f541ed885d19be18ca07bc21f01ee546c1dc84b106e25d5a07bc9672ba260f4ae288f10a2903463dd85d10d5e03dc2b28a3d0cea14848f682f901a2509c1b9889107663a8a040c5d10ca61eec5c1814d107e04a447d803303e202a410680a322ca109c0aa8081002e006426d81b70a1a58c425784b12ba2546c5ae815119ce318c2698d3e82a323e42e888fb001222341938b13067a2b22094c011001e04a2040c0a9006623e40f88427029a20fc418820d1706028c8b286530ba202642888515096218e426c821f0c66009c0f2848706ea188417082df0546304c7108009182e0204589414d91f600cc0f880a9041a2e0c3dd865301461a6c2e886af0662302c0a6887b0ea61d6410d81e502fa4cf4213815502c6054433383770c420b9421a83b910de574404c825d1f263b4c083909882fb1abc47d85d10d3600cc47c81f10146194c3dd8b83015208341988c0b029a21ec3a9821b0eb205ec243817d15722044b7d85210fd505f6357869b03e2194c605821b090e07940be83df07aa091416187870f125b9c251868105ca259c1e0424585e636e46228a2d004d05f6357869b03e2194c605821b090e05ec122817d24422244464887929c2355c1728a9a82fb05ec0be83f7004e05641b98a2d2a3623241728db8848b091c1f783e509b6574431e85eb29c1086e0bd885d229a18cc33c867d145a1584ce5850702b250c412284bf07d62244a70414d80660cc45c188f903e202a410687bb181605ec05186530ba220a40a69411229a18cc4009a9100c62a6a0a6c17b22ca194c0f8869b0d5e07940a6802723e26a44031821b10061e1454d421b8d5e1cdc31e8163267a200454d4163884e05546f0414d802e17b404c917b25fa1452054cb830f76028c8b28653006623e434d85d10d5e0d343af837f066206248ad802702f617b40e1917b10062aac9d740a3806623e434d85d103ce078c05487bb170605341a683310312028c329875f06fe456c01385ed32661fc4a3d9399266212c40df8abe814702a43dd814d069a062401981e903c6079c0f894410436028c20c86c502c620a40eb8916814700cc0f381e303d202a40a681f10f760d340c4944106622e0c16682fb05e6028c1b682a50eaa1d6c36284b6859b00cc47c81f103ce078c0f480a9029a086c21287bb069a06242e8821d178635a436291c5054230fc1a842a18d361abc2b5849d0cea1484555863c84370a8410c821a854300cc0f887bb069a0624a208b8305f60a841e68420843700cc0f887bb069a0624a2083310d36174410e82cd14ee086c89d88b306a215acc99836d2e250d4647c803303e21eec1a6818928820cc434d85d10d5e179c326816322f6471440181bf231d086e10d8350859b08743dd834d03122e0c47d803303e2174422d82cd05ca64cc07b856524ee131c2c2958088b71a6c22684470cf622e445d8543225a2e9424e435188b63b9476982e505fe3b2210dd095022243420c4c0d50435058e2e887bb069a21143ad875506622e0c47d88f9006607c434d86af079a12dc0f582f31b72035410c8bc302c6062400b806b10c25da4ac0995d09c60d4422687eb0975062607c81890a3e163431b83f9097744ec25d87710ab112ee67d8111212d058e3dd8162896f00cc34d85d10d5e0b3407c800b00d612dc2b084c70bce463c31f86810f0e1faa25bc6750a4247b4430860310a249da1e6c75b04fe01a417982cd01f1058e7638163136e0b36023856a82c7058c8978edd060a3b120b1ced71e060c2475e414d81522e0c3dd803303d2078c0f388f903e21744357820d173a0b3406a816305d6140c3628831107e12ec12d84b70bce4fc490484f105d20f3445480f30ef605343dc93cf27ba0ea40aa8c491dc913c664b84f11d563c0427bc2551d7913c618e83191d6512eec1f8b2b0a2912de0b1883f106200cc2e881f101521eec5ce82cd01aa140c175820d03d2078c1ac84b716060d943be44b791f21a6c47d856b2f4e5c24371844706ea22a21e6c033079a169425a43cd91f607c45ed834118b50d9601988fb03e212d42d28bdb1a7e0d0647c8009111a0cf458741638ba200cc05487bb03e22e740b1825b1daa09761b28a6682c71b1401980a90662174447c81f10f762e74166820d03d2078c34d86af02c6097448d850f0a961a041a0836509e236ba1b2c00906c90d062ac8a671c65097601981e303d202a447c81f1041a17443dd8b9d0662058c16680d5068233cc3ee83cd07fa) (q (ReplayFast.packedGroup 6 0x19d433480310ad21f0c1b2c5cf12090d6e6f78e63072e390a1a8c973004a0382018c3410b9a173c29584e5040619dc2f6862b0c5e19a4311804905de23141a8808d0a2600c48bc905d11aa2412018c1f705ca389417582ef0bce17b4a3e82191cba395c382835b144626f425480311b690d6e3b9879f1c5e0d2c4b9802506922da21a8c341068b17340fc43418cea18ac33486230ac2158c287850d14da0bba19ecb3500122c42198c5e730cd0cbe19789f2864f2fc40128d9c86430b6c23c8127217e12e217dc5b30b722ef217ad289093d0bc61e090cb09710b6e1e186d109710b662c7859109ba20c43fd42cfb41a1962166c5bd0b562f5a165c62f0c5617b41a242a395de3eb2150cb152d86010c17c42698e360134115425d89422e2212dc6352139096628d859b08c603bc30681e12b3e1874c4f424791161dda122c52f0bce193cb6683cb1122227c3d99264844712bc96295bb0c0221ac290860284371a1cccc420d8b426134afd420b8d3231820efc20506d9075640686fe839f1b7464741c5869a244a0dcc5ab0b8103961a180e48367192c20440d1809203420d1d74b2e5d063eaed82f2831b097c4c541898f7a068a008c6df002105f628e89c482cb08146794163840e233a0b0c7a907a1054620f816081b7012406d414d83be0bd209fd53b05e104f6104884d0c0504ee35886188253194c3a240e58b6a14f2068c38b17a102a666d8aa081471aa45fc4011802212f204dc0ef0fce0392040d5dd05f5019619082f080c31ccc8fd402d805a00240f88c2e805b23ec621846700c2002444e806515062a1c5c7840d24ce11940168be107a6060493f81b3066e221430f8bd9208a5b345e2406580c200245c798b7173501860048b1300c20204349889d00ca235c004800d08ca026c0f98181014630ec542816d066e0b64bd18c7d16e6215c3e88c1d069a1054681885918d9028e03281f30136020444e800902ca4cf423e92a30dba21dc05c8afd14ce09a204dc081113a0024cb98b9a810323ec364406591f61b24004806108ca01940ea8081182e2c4c20c889d0d1a026c0b680a32a864a84c54834d0432215c3c6847907865fb417d40a3968a294a04dc645113a30ec66b85f3025e1622040c009162611940ea8645121226ac4d7928925ba4f9c30f898680cb00245f088fb0d9211940308009113a2e6ca388a591492550c232800917362c4c445840702d651c45308999079e0d6cc788a5b25ba29643a886450bbe1aac265889d00c229a40c6818f025e01cc12c8bdf16e6215ca4f8f4917890186004800d179d00ce09f8560801b00cc0f880a3001a0184194808100ca02a412d834d01360342054c8fb0d9200cc0f880a3001a0184054883b02520d3409d8fad1d2a3e3414785f705a20b3c78541298152019400480a300c20204006803311f207c42e8809f111a0d0419e8e970b4a2c2a054c06500c2028c040809b8012073a032c06101460204006803303e2174404d80a90252019474b4129a4a234840418b328153026c01981f1001a018405183290152096c083834d01a304ec207409b8ba200cc0f8800d00c220ec04f943301360a3c1a687a502760e82054c0a300c220c441d80a9069a04ec1c78ef91d2a09e418f8eba8153028c0308081001a0d92040c5d10a3e1122032c0ed1a7d0186030808101520034051803303e217445dd82e516d6026c00b8065071650fc094813d02123fe47e0839f07320e4c854909501a2424a09ec38b20263f4c1cf8399072643f486880d1218504a61c58f7d152241847b983991f623e84068d1a91aca16c2032c8f9006607c400680a90ba2028c5b5809b00c610bc032824d010201845dd82e50d5e04a409e8f851bc60c247d7878501a104f60848307209504a603187bb11f214ac40286af1f2a3fe471790a5206a1c1cc0b8963122a0c7c3cf90a70eda03463628aab1699018604087bb001a028c01981f10ba20bcc030821900cb027c12d8a0f1da9018604087bb014600cc0f885d1027a01940308a0f157a3b52030c0810f7600cc0f8813d01522e0c565806105e5019617990a11f5241dc507827d0626412a030c08104321b14019833101522e0c0bd87bb001a23ec47c81f10ba2026c14b8065287e35a41508061173e482a040c0330ba207c4051800d010102a62e8803303e2003405480a3010102a63dd8c0b031204f2040cbbb0bee2daa006c0d10ca61744054883b0102003409440818066028c04080a9069e1744068865306fe1a6c0a6816302a22e0441d916503e21abc06b8523038a1584ce584b12ba605f40e989bf03720f640e7c0ed17b106e647c88fb2a360a6420c949f0c7213643198643090d05f601988f90102028c054834f0ba20344329837f0d3605340b180d71076148c2b084b102a22e040618831065245941058aad0a76527c31c863308a605f460e8fae82fb24ec24989ad12ea30b416d4163906220ec2e888fb1686159451e82f9310a12c42598203155a2bac013949f18ea18dc26c837882a302a441d80d10102194c2e881510a4604a406b4151801202a441d8081006607c434d85d10ac2672c2528ae1166e04e40e7414d90762a242b398e30a0502a605185d1177602a441280a31bfa290a054c0d10102028c8b2803311f623e40f8869b0ba202a46b485670ac2638cce589a10f4a) (ReplayFast.packedGroup 6 0x188c4ce822701ee0d1c06f8e471c8637242a980b31cb2009c40b8ab506fe1d7c13f8cf9078e3862113c031154a0ef44ce80db065201442f3946f0bda18ac31184c90aa20b2471289610eae145404b815881bf00c44ce832900a2179ca378721040617ac2f6862d0c46393c72280f7068e37642a980b3004e2ad41bf875f04fe058c711824313e9036e01880db1c5e179c315862317f6397206dc6770cd21e3446a85e7006251bc390862b0c46036c55280df01522ab428a85cd347d037e018899d0f1a01442f3946f0e42080c2f585ed0c5a188c07b83471b86154c0598e35004e2ad41bf875f04fe058c7098feb1c7d036e33b878d0cf2037c71782df089e036c1de835a81b7179c01880510bda036c0af40df8cee19a446a8d5881b7086433480310bce51bc33a8e2f05d603066108356814b159c01bcc210b9a2412018c2271c5e030406d83b11c8e00c4138826f04ae396c70c8735121a36d2018c0c101be086463184e50062030406d83b101be086417b82ef1c8e00242468e571ca61c141a0822f1b9200dc08780a5069639646f1999b0b9231c21a0c2e522520d0471242f78182036c1d88e47044e38bc06080db0756037c10c83b105ee0d4c12b8e1886a718b431783f71916318a17bc6770182036c06f83b70cd2235410185eb0c0a18ac311873506d90bbe06f82ef06a63892177c2271c5e030406d83ab0c5a18bc1d882ef07ee080c31586231cba0bdc1b6c513033a2a3a17bcb5f17990bbe06f836d1c4a0bdc1778e5c86db037c1a9c2e71cb90bde10180310182036c1d880df0432089c1a982ad05ee18ac31196450a261434b0e88390f890d4e1a98e47191638bc6118c6286a70ab417b8b5f0dad089e06080df044a086406d83ab076200c4272820305d60b7c1768e25044e0d4c1688e5c86a71cd46dc882d06ad0b46316862f07ee395c7238e431b92386438280a70a6e0f1c01b826980123382113c62b0c46143406080df04324642110ce571c8e396c6e48e190a6e097c63940df8182036c1d583b7076218ac31182210152144c4c882210c4618ac06080db07620edc1d580a90a260a3c01880df1cba0b4472b8e471cb6389429b91af18e6097c70c40a98e2a02a206fc0df1b91088606f80db044209a41a38dc8844318b431180c101b6089c315850d0a26037c1648e25009a00c42f682212de209f4267836d068e0d4c4b04347942238ba113c0c101be0b2471280db076e013401886770c5619a43118a6d0e2a143c11583470ebe0dca06fc031346d036e0608227076618bc06d91790c4618aca24850e81b7036c06f89911c5d037e06d82270e3e037c5568e2e81bf036c06082270e3e139410c8e571c5e39741759a9f0e0a372471285370bc61dcc4e08a25172a1e7a06dc0db01be38941bc820313d60d021bcca750181037e060832901bd0d4e284874081b7030419480db01bf037c5d84347906e3ba206dc0c1044e188c315850f0a2600ac19482031b920d1c07b8b5f01b6290a1a3c3b300563724194871f0406086417783972cf60dda113c347044e00c4d1b82ea868f38bc1138a47040618ac31183470a1e39644f581091bc50d1e06f832d1c4a030410185e70c56188c1778219044a0d1c18083971bc627ac28940df8062037a16bc7411b71089e0608bb10c4618ac1bc80c1044e26445d842399cba179c1178a471af5089e0608031044e08642f38a471af608bc6ec802b01ce464471e422f8daa3722113c6770cd223541138a470bce35ec5f187991cb9089e2f38a471af6033c6e440c18bce0d4c0608ba3045e010c11c8a81044e29cc5ad809705ae2364570825c85af33941d082d71b7e0e746ed42398bd6179c11c83cd8e3e21fa11ccba3045e010c2f382392de6025c149833d148e30ca19ec4a1081a391a11cc35301822e8c334822f0086080c33b85e70bda07ac46a8239011a009c15b83ce847318ac311822f32325124286422f8472188c31585130e2a143c5d183530bd6179c317822f140a5a448bc887f067908e6311862b0a261c542f585e710fe2e8c317823922f20cf62f38a47123e0cf211cc6230c56143c2898ba30182179c14a8239079a20dc7178a47068f04d41a38bb2879b188c31585130472143c5d180c106a619dc2f3866903d623541e683cf9cc666cc1adc5ed0bd60e1c1ad43cd8bd61c540e5875308590e866728df7073a3a0216bc78d05ae33946f5839d1c810e5e41587531b710306315862301820de6289850f10820a441ab435b86b61282060c62b0c466464147850d01820de40fc40c180860a3c33b866913222d1c46a83530cf2282c16f862b0c46646428682030cea17b4316808d004e03044f3800111e61b4a1bcc5d306ad0d4e315862306a6598c1758a0b0a250d4ea9580490c56188c1a985130a1e64ac3af87150bce17ac43f86770cd20dce46a842c86a700c406f8e25040627ac71783418602378a018c031068217342e786750c5619a431183730ad21c6c1a9851316fe025c0fc435386f20a441a943798e360b2471289610efe1d5c5b2437380620d042ab837314aa0a445ba80f686ef2b0472e8e2f123e39844058b4a86e70d042ab80490062173c10185ed0c56188c289837701ee02cc1b9802686ef0a3c1a94373ade259321b6cdc31b820c1c6de42c99b920b2471743658b9a0d92018c3410b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c67238e431c3201c41e3826880e32db45d78405172d00ee01b8dc9006e00c448f8669158219d42f3802b236615a472b8537161a0024598403780760bac02482030cf219dc2f6862b0c5e113c01b91af01661b740138aad143e01c2028c4eb0e9e1e546b9403b85d600ec71282af00a101ee13a825f1b6a2c5470c405185d6598c72d85e7005646cc72b8d0b09d6139c6da8e59051e0b1201dc2eb0092080c8d780b3143a27ec36e8aad059500c6018828d05d60124adf8a1f1cba00c4175828d009208ac36e8c37074a00dc4708e25158a5b94b3185e7005646cc5238e631c8637bc72d8de3023e395c434803b030a027c6da403b893600ec25580ab137100de33c867713b2113a018c0370bce17b40289819006101462f585e7079900c61468037006208a41764037851a179c01591b307160ec41d283b300620bb45ff8e25006e00247318e57148e37247218def159a1c2462e80cf023e348c043994c806f1c6c11580290bce00ac8d981ff1cae291c6e48e431bde2b3424d8bbf16de029c08f807b010e0512018c6690bce00ac8d986750ad208e2015c03700560a34060402b806200dc046802b00a22674149829517722ec2028c03100a2179ca3786750bda19a406d8c211c5e0b9471283011bc6059412440db806200ac10c85e728de036c26485531c5e397472c8817156d036e015808d176100ae0188051006e00ac2f3946f0cea18ac3348623154a47245e182931772145461085cd33c502964ae834b03b62eca046c03100a200dc2f385ed0762057a01bc03100a202944c28031006e472406085e706820232052c037006202346078e250bce51bc1018551018218ac311851516be2f92046c0db0062023401b899d014a0b94712820301821c840fb8e2f04921cd46dc882906a1036e01885e7011a00dc4ce80a505ca3894a3780c10e42003471791d3049102360188037133a029417285e728de080c2f688c50e4219e43178bb913d6018c0469165011e07e40f9800d068d02960188037133a00ac45f85e701490306018899d0bce51bc33a86690af60302047c62b0c5a0b5a01bc02b117e00c42f3946f0c56188c01b8291051e0d9428a4037806e00c402885e728de080c33a85ed0cd2037c0ae80f701b60aa4280808f0ace02cc01340db8062057407b80df0bce1c842f595eb0ebe058c06d837682bb037c01b802b117e00c402885e728de1c8410185eb043222040ae82a909fe2f1c19e99b31c823a0473b88170ebe354a0aec6750bda19a4280808f118a159a06fc037005622fc01885e728de1c8410186750bd619a4264855101be086461087af11021bf41548097067a66cc7208e7d1cee20646a940df806200ac45f862b0c5a03dc16491d7189e258206dc031154a391c316862f006e0eac1fb802b0ebe0b2470c80db0f2a2cf467c40db81be38f201bc5e7006251bc315862304fe09f428a85cd0b9e678c015c02b01b600dc0ae81fc806f00c42f395eb006e1c842f589f104dd057601884ff0bce57ac01b946f0e42080c2f582ef0f8608bc43f83b7043259ec6dc875306ed036e0158037006201442f3946f040619d42f6862b0c5a18bc31180db0a2a057412b87c317e62314069837f011a309445281551c8d095e31586230a2a00c42f3946f0e4219d43348aad01ee2dd4468856682bb18ac31180db0a2a00ac01885e728de1c8410186750bd618b4334815d133a2ab413e80f716ea128c2b386030b461d020aec0310bce18ac31180db0a2a51bc10185ed02ba1324462808d282a2fac113c00d03f1057601580310e4217ac2f38881076e036c1178bb081b700ac0188501006e18bc06d83b722f200c42f3834528dd036e01880370bda479c01885e728de1734280862f22f207e201bc5e70bd65762015c5e7006251bc06d802b052a2674113402b8062036c2f3946f0c56188c0158aa5133a107c14983450a2900ae018872101b6179ca3782030cee25f401b8501052647241d2822f0056003443d881b11fd00ae01880db0bce51bc33b897d006e14041178293239205745f581a904ae38e4737802b102e37542648e7884af179c018946f052601442808beb2dd6459411782030cf217b4316862f04ae13241739885004e018c3e081f3068f65840f7425784ae205440c8e7084af38d44098e3c845f179ca3786750c5619a43118bfb05d6159a01bc0310bce51bc33a862b0cd2188c5dc80370a29036e06d86770cd2235436440db84ae036c2f380310c56188c5fd822f154a03dc1b78a20868313245d842c98c56179c311803117f6267407b875712c1095e06d85e7006251bc33b862b0c5e188cc5383ab04ae57ac8bc82c912fa08641a0834717f60bac4b643418bce00c410c862f2bd645e40158341099205546e243418062179ca37821909fe0d021a3ce2b11822c74593840516710d060aa8e4b1c9e07e440b82f7801a2fe2177c2e505ce25b2164c0db314e0eac01885e704ae57ac2f5872104df26743af8757052203dc4b0816306ed03de2f38e2501ee1324164425781b608bc36480310bce51bc02898a70756267431798510bda17ac1c486790cee18ac334862311aa2fec264855105920dfc7128439099e090e0f781f2814b51bc33a86690149036e06d822f8bce00c4a3782278cee25f436440db81b60ca401880510bce51bc10185ed0c5a) (q (ReplayFast.packedGroup 6 0xb04d1b800d159e047c2e28a413449047e0279a37016626549a782bf0dba2dec1788acf0886268456982db0582035c0258b99001a047c1a7884511fe088453c411f809e68dc0598995269e0afc3768b7b05e22b3c22189a115a60b6c160800d0f4a2e0408f884511fe209c31d86372cfe0de420f81ef03e9047e0279a37016626549a78b7b05e22b4c16d82c1001a23fc20080cd883e07e2054c2f105b6214c1648386809f0be4040800f11f620c412b800d1512013c0c39a531851013e47c800d045e033411c82490fce3d6a007c2f91512372c00781fd023e013c52582bb13f62a3405e80a911fe3cccae98b4103ed02a6a6982c4809f003c0fe83ff009e0e9c17c8443024e0204544834f03f207dc418883f108605d40a88b4107f617844db805f054d013e17c81fd07fe110c222800f024e02045448dcb080223fc9a78f3302be20fc4218257009e010428880a900120bec1ca4401acfe5f0a1ffd32d22ba23fc61881f683fb0be40fe82bb08720ffa0fec00f01020d3c17c81fd0802037c8f58ccf107e0a9a200c419083a182a0fec2f9003a07f41ffc0df07b2003a0fec439336e0af2007c08105b60d741a782f105f22a246e581f903ee05d420f841d0972272456898a7088a110ca088681017228a44d48bab0dba003c4e5884304ae2c9431b949511fe40acad5931903f9037e85f80de873f691428f80fa83fb07f41cf8f5c87f7081c2c6861109be133a160c3d508720e2437682c087b733bc62a43d9833e07e20e6c6c101f60734998408d811a3ab41ec908b1d4d0f661368fe2804f00fc057802687a706a421243d18dce1b7c379897c879f189ca4943cd80023ee21ded66f03e50e7e790839f1e2d0ede3e4813e86fb0df434e86af0bce1934abe918f0d9621c444b81ca87671dbc84443b1928a0024012867f1aa211b45d343adab9618ca1b1c3631dfe441c275910a86c70d8c77e84ed22110d8e2748362875721ac4388602874320f42ed439d8756606a1cbcf9d1f2e17c47b843958bae33421c9c813103242921c8d1e1088a157a16ad10520360b54854438d85862004aa2437f86fe438c40490dc86ff204c40390de86f32a245928c10811b3ab4135808c86ef23a4bc94373936e0a921b6d44316e628340d48fde845b00c4116436b86d62ddc682435d85320d3a177c82d19e9088e3278223095e1d4cc5c42b380122e6c6778bf9056605b41ae82ee856733bc5fc82b30b7a0d2c71484b48567071c35b890309022fe44828cef0cae0acc1b6808908ba08d21b6c6a135521304d5b42b388ba0d2c0048495046a26cc04492bf095e0aca119c0ab13120094119436586ca06ec601436597422d52037c06f0c790d6e6778bb685eb0bd44d54355a67a3352044c08917c10d4e14d8422846708cc5c943519a6a00245e742cd859a002465a4347916e24021a2cd0708e2356a0a6c0b9015e05321a0d00510922bda19ec87110d602fc30142ef88aa47ba176c72507f50b9e62f800916e10b5e065869518fe549c25389e885a35e848b999fc859310641c442c588a6638460042af9d523b7c1ca8efa800700bc001960683ff080c10382f283b707fc0ed42a18c76189c5cc8b7b03610a5669f85ab17f10a4e1aa8d3d0b76348204dc47b0135033606480cc84ff195c28885150c6226fa13ac10703520e3a137c07b077212e2134c0bf10fd098663585b318d1095e421883b15c9092669799971a8108e66a1859f1a7108be47c800d001200b45ee859f17a503360668bae8457108c090c321024212e2114d07121ca0c6c7d242218c4e18dc287939e83ff07fc82a82531e0107fe13684f683b7076c80e41fd83fa043477841fd821a14cc77d8e9d0be235ea0edcfe704c23aaa0b2c843202505765829102828b3cac18f8f5a823f43ac579901081cf322c06740df877612e206dc0db08160ffc62640db8802318a067cc5503ed03060fb80ab99ee317a054cc952c6d029e4539952811b097c13a8ea0810f025cc01407b871a5ca2026c04d031d01464ed857c809b1e143bc82f28077390c70283931bdd00de47c87c8804f017c013403180560134018828f32a22d72018c04d05d6598c01d80310bce00ac8d986770cd200dc56089f1346e23542958e5d1c8e395c6da8e5b00f6014201bc04d2cc6259c01b80310bce00ac8d98e571b6a247c72d84eb167501c613c8356809b00ec01b85e7005646cc49e85e70cea19a42b48d7b1086039c6e78dd90a62374a01dc83b006e179c49e4037806e20ec01b87c905d900de2f385ed006e00ec01b85e7005646cc02683ad148d01362f3802b2366291c38f9866807701341d5815e806f397433a86690bce00ac8d980370ad200ec13c91af1b92395c15085371b6a00ac0388735107e1d92038ce5b09d6358a01dc071006e00ec16f85e7005646cc0188e250cea19a42b482d11c3236d472b8315005613ac2748e5b1cb239841488841167d00ee038803b0c5a18bc01883f70cea19a42f3802b236600dc2b48e191c86391c4f883c71b92395c7318db50a6e0e446768cb109d602a472d4071806219d433485e7005646cc01b8569051e01c4536822080e300c414780870bce00ac8d982df1c4a0b44253862d0c5e0fdc03840878bce00ac8d98e56807719d433485e7005646cc01b8569006200ec1478e570c5a18bc1fb8dc90a6e) (ReplayFast.packedGroup 6 0x429472e8e5f04fa018c54796c30cae0c3c7d684cf02e639fa0c3c147214a0c1418f90eb2ff23eb20bec28f069d051e0178147152e0b7a0a3c02f20f6464413c8220823b41ec18c90ea807360fcaac402fa02e061c0178039049a047477b805f028e46440404147849a397472f850b21fe0954135819b209d0476136826504a6085201cc039214a04dc0c3803905e642945c280f68073061c017811d152e00e208ec72b0e4e051a01cc1870072080487f4039830e047417c80b900723bdc01790171cba397c38085e512b2258c4b289f915da1d3440284e509d643d40be85dd0a9e15140d781e30d02125cb378346835f02e472e8e5f12325ec402a904f27760c741e290eb087e12120bec133005d047601c8ef7005e061c80b8a9703fa0b844b1907b13f20c54827921b21fe1c04393811d0e9904ce2cb969e823b13acceb90f4807300bc421818706ae0a0c8278315063a28d483d402f830e405c3e890f9005e3bdc02f811d026605f4a09829917960d747ea90ff228200e4380872727a6258c4fc874b09ca139c04e804521e905f60c3802f1dee047404081af047205f20d7c1a912a104ce80b8133214a099c12790ff0516413a099c24d202e397472f9413179643fc12a904f040a472cb1792310e7e0f741eb83e10faa06bc17c809f136e04ccc86411d830e405c86a811d04c609ac1288215a14a051e87f921b209d0476117811d005e3bdc0c3828b209e0c7451a411d845e405c10a8fd50072061c0178ef721aa044c02f90f90fa243fc8a087010e4e651425c895f12c60f0c49989f90e96139427390f5008a1c742639447099e17bc0c2811d028d08be80b82151faa00e410f8187005e3bdc86a811321f21f4417c803f004e047411790ff22821c0439399450972257c4b183c3126627e43a584e509ce510487a81850e3a131c2f7814684730c248524215842a43fc0178ef70082061c86a811300be08bc14584cf209e12e4020818702920c24b75829d214908be0c3907b05e6486c110c315209d08560c3802f1dee435408990f9202e1c04393880d2ca6405c1088215006a2b547ac411380be405c0898399043e3f540208127099e009c17c41fba1aa405c0fd93d3041e43d487f92bd0732141c110402f830e405c11790a5005e08e4100d21b209e08040c34239a1f21f4487f91410e02130a017c22f214a061c017921b209e0806000831d21d500be11790a5202e00bc87c81870fa243fc8a087010e4e09b4276874b142e256c4dd994507160d3c11c907b05f20c54057904f0502080486a4239a1fe397472f80b9135227ec3e48a890dba1bb40279a45038e1b2c46988810bde17ec25590f4845f0ca40408187026e0c345c890ea830f3eb40c3822d861e4292100c39916f63f520fec5e503f643fc29f90f48337066c86a418783fa3eb40c3820083fb08b477b8fad069e0a0c0fe422d84023eb480b8187069e68dc126852b045e08b455390ff21ea1c0439384eb2c2a637a117cfad020e43e20c3c2e1030d08b614281fc84033eb41008f59045a02040fe8283232108b607f8ef6844310c47ea42019f5a3d6408190f883fb0c7c82741f58e2204f20c3c31b20f505f6143904e826f0c2482740f7861a43aa068c2ff20f500de068803708ed007e432801f30bd00de01b817c81a305f4d1b800d0f921acc45b81f502fa061c32a885b346e1a6c006813501ee034409b8dfd040104de35988b7030e07d40be80d10166035c0258b7b0caa216cd1b869b001a04d407b80091bfa04dc16a96e715e904decd98491067e3f042f8909e81a3195442d9a370d36003409a80f717021e9417982c7026e2c8c2ae855f153e02c43868b9903fa5ddc24880d1097107f619f968681ef2e043d2822d16ea2c240248cf122620e742c280f7148d05f60fb81f5030e22dc35981750902071c61899cf02fa07c40a980c9282202e454a89b514522414018885f1ea100c65699a3707220a842a391fd006107d647b81f503ee68dc35188b7038e219c0a99331148107d647a88f70036120443399cf02fa2fe406489b514521f24197418783f222dc35981f3038e673c3618ceb02a71204317862d152a50420a8ca4516dd02c605980b11c0e0b1c2af411f8f920b1a05acaff04c216e463740a985c204347904031b46e00340fc804f161202c4d1b800d0092287c5ba8b410062013c0248b09016268dc006811f199e02d435a8203154a26742ad872102a6131c3af91ab005609fc26c86730151047e0ba9a37009e012408f8aa5133a156c39098512696131a08fc04f0092287c58480b1168268dc0068b750063138c018934f11fe23b45214031b46e00340278049143e2c240589663069e0a3c14681f902ea02d401891791bd219448d9811e80632d040ba96630d6a06840188511023f2c0425a403180620034024820315d61c841698153098e239c03080a98e3223fa027c11f05e6210c0279a37001a047c0fb81f902ea1ad4179834f03a62b4c0a8804b0ab6035c50f80b1226207bc0c382f1087a02a20c3c04f02a2012cd1b800d023e287c15181f515b9054608f8add009e68dc00681f905e6138c337815100020a8c0c382db03eb333c083838e830f2b7413a81f882a3013cd1b934f023e0bcc1a7800d03ee2b4c5a080af143e2dec0a882f1080223fa08fc04f01662dec1788ad305b6))) (q (ReplayFast.packedGroup 6 0x48414f8289055e284c0348ff8807f0934001838b008600fc80c404b85861a7c965403d806223e4007801d004e201401e87550ebe1d6c47a82f3016607dc02b82c30eda093400183a100960e2c02190fb2032029c004803f0b665a4c5e04057857207d4618404badde46ec61882c28087000c3b782f3016609341c58043007e14ac022d57b2ab22daa021cff9061e3df493d89b7158607e201fc7072c02605a01ec8f9004e00c4007801d03ee0bcc05988f5007a0b0cbbd943d186226dcc9995f50fc607e201ec6e50f0e5bbca2280cd2d79007617980b313422b3cbbd801c8063003c47c834d0062278c0598acf296e007600e81f680630d34013800f049a23e446b8805000620c447a9a3f107e057456e8af10ede1c9c018838f09da264c50a89f70fd215c452082a280630a0c93d82a3063e2b6a013c00f004e61fc06e88f9001e009c01882f30fe602cc01e87f3058647b4c9a85910c6e137c1c6883d054a0aac1ee972480630bcc059987f2ab1009e3f9800f015e00c41a681ff05e600fcbc5816100865c540138c3125960dd434f83d30389010ebc58045069a010c1524045916e579424098c68087058405787f30eb61a7c41e92cb2d6a0e7c06c403f80620d34179800f015e1fcc8f6803f2e32385cd22883d054900fe018834d05e6643437287dd0fe6003c07994450496015c025803f054a01741a687f3049a000c02181110089015e3b687f3069a07fc007824d0d66201400188a917d217b40e1852b2f4e073c2ad85c5171a2114b738321053e015c0218045142601a67f283092031017641e8057a1f6412c18490a0808b266c7fc40439df23aec1848ed48063003c3f9856d049a23e446b8805000600c44fd815d05e61dbc421883f15ba2bc439387e9145628644c984ed15aa0e3a018c0af0fe65e2c00e96b501ad007645b86b3339e30c40e392cb02a600c40fc400f81020be41a68a891062210c00785910b1a27ec05c80853489003e47c8081069a23d400782f9040e007407d9933182202e44d4817f2dce5bbc0a781f8803b23e4040834d11ea20c400782f915121acc02182bd151a0aecb7396ef003a02f42f3868103f207dc2fe841f327e5a02021c08111f220c401ed43d03ed00be02f994f01f10016417955a800701147d68003214a04047ac8005005e0b94644402f80060cb48524005800642940228fad02023d640828ef705e602cc5cc8003214a01147d681011eb20bcc0599017020a3bdcaac8003214a01147d681011eb2041477b803f005e440c0028043105e07fc72e852b0aa6155487a89c303f207dc667803d21aa06140cb81ab1faa6adc1cc826317f20294107903b069617c44af84e5018244144cf85db0116104c2c08633078a17e2022c02f22060014021882f0006160caad85db0a561394022901705e6020407b87a1185628a42a9815700d101160028003214a00bc8818045185628a477b82e514990116002802f2206000c852897101a243aa021c133000b001400190a521f2043c7ac81091f5a044477b81ff004e00fc56995950a56010c1a483930b7643fcb8c81f128822544283829721ea40ec80b404385ee5652002c02f2206000c85290f9021e3d640848fad02223bdc4e390eb03fe009c72e8e5f199e270c56981f903ee43549e7848d06762fe441490ff04e202ac04b91c5014e2aec3f687f110a2180c10e827707d6510a001c02f2206000c77b82ef000a43fa001c05d005e440c02b8fad008601c47ac80031cba397c08690f91066160c00099d53382011449080b90d06304480b86c711d2002ca7c982510c6139429584fd00d340ec87a4045a1d6413c188907a800b015c7d68071005e440c0028c2b13ce0a3c17c400580ae3eb402f8003209e1ca402e802f2206010c0388f5921f2000487580ff202e0be401a93d329ba25644b1842b12ca26044fc8147053243541e48113031a01a400290f506ce011486384cf06ea12e20a3c02f241e440a07fc02f22060a3c907405d805e440c126920e80af010c0388f590006413c01791030206017407f90f91dee20cc02b828f06ad015e017910310663d6480b82f9006a015c1ab829d053243fc86a81fb12b225940c693bb21d60f141e390c70872475209bc02f1062440a038c02f2206278c83d8003209e0c44875800106263eb2034c70109ce16642da874a80af00bc881824d04aa0d5c41690fe800700bc881961b1dee010c034883300e203dc7d680ff1eb200bc881961b1dee20cc03880f71f5a015c80b98bf21fe1c044f3824d026607e40c2800309ca13ac5a785dc81ef1ceca7d897705f101a6021802f2206586c77b873b1cba397c87c810d020e3d647d68b031c2e01a48e5921b03ae572c0c0834d21fe13b407b96b3023b1b143618377313503de87c81f917f2260c2de987700122f02021c02f220620c43e4402f805e03dc08e804304f20d3a08ed04f023a08e2021d0a501ee010c87c802f021e04241fa8f59143e3eb208ec11d1dee03dc02190f9005e04340838f591f5a012450f411d81ee05f401740f7808643e401780f71eb204dc08790a505be000408e4137805e3eb418d907b05be08b207bc02f05d6429417281728087051c852813700863bdc0a390a5020a3eb407b8b91170a07aa021c147214a010c0b9c30320f5010e0218187209d010e0178043028e) (q (ReplayFast.packedGroup 6 0xbcc1ab87ff007201fc022829b0d8e450201cc7c3001a0be4179835701aa034c20c803914dd015e020800d11ee1adc09281271fd2121c4e581f30292067c026c07f008b1ffc051965d04b9010609285ed0f860be406980410d6623d445592990a8e07dc35981230bda005c07c89cb09060f640fc81a12af22fe40a482cd008a012612e84a1004a3302022c3db20dd010609281271fd2048c2f687c305e607dc35a8903069a333c02089cb090e0f640fc81a11d460c840a4814b07de224443f8711011a05da020c6a3024e04942f6933111960f6406f403f94c6056201ec8f710e6234443a856b0ffe035406988cb0d460ed41d7803d043e1f7c01f95d12fda03e46788125090e090a01fc0d302922314270808b047e1b1c0f8839f2d1500f6091815908660654b8f40398072087c392403986ae00e41fb8897043e1f7a01cc205047a1f7a01ac40708c22992018ca450111009e379867311fd008601083a51f7a08940e540219916315200ec8c30012009464f867e801f003c3f9882f003a274c0138bba803b23b43f9800f03d6012400e831703be00d200ec01d11da008418082ff129900867c6830b20e500763f981eb2ade01ac414800f0092077c00e8021055202bcc9980fb11d223d447c8191339e0124101821d043213d42f58861006210740fc40318702109465c881a803b1fcc3f7800f105e23b400e906b0042009cb26919b006a0bf4018403584b640d2013c10b0043017c93d8c1103d500765dd8b6b2c9a243454d400f91f2235c001800f0042009c47a8035007e23e400188d7001e008401388f5006a007402e8f8503ee50f4c9f8a26803b23e40078021004e23d400188d7006a007477c8105214d007600188f9001e008401388f511ae00d401c870701020074402876f00822114139803d2c0e284c4ac852b13ee0c3c02290a309ca1c9c51885d4808323d446b8035107a2daa01ec30f1da900e601c8ff8806b2014bee8831347e0d3c01a8f7d20320c6c0388ff0806b0d3c01a803d1df23a54779831b1d960b840818e88807b0d3c13685e512c627e401e8faf1f5213b44c9403d807a041c87d403d869e17944ac89f70ede1c9c07687e8806b3eac88090f7063641e417081031ead009e47a800f006a018c013961900d100d601e80350042003c47c8fe51f0a010481a8267209a20a41879050808320c4d1f834f20a2412c18d903105c2040c795403d806a008400788f9100a000c01e883111ea68fc1a780271f0a414402b831b05c240c2013c6b32c6258cc44a86db0dce1cfc02697c30cda19dc0138e7f07c259841f480df147621e2013c063008202147528026810b1944d1340418082069404c404d80c60fb41ee83e504de037c72691e910f100f601a8021001e01340348f85007a40d2034d63124625dec0c7403d861e0c2c82890ed2c6248c423f818e806b008401a803d009a017418f8307214d01767d783091f29013647c8021007f00fc026403d8462008400788f9100a000c41888f5347e0d3c02e803d1f5e43ec081814505c20c4c83e403d8ede0c7c7d49a4f1e220b8418a8f8c806b00d4418883f004200f412a805d9efa0c7c80c403d9f560c7c8804035806a20a411880211692093c01ccf7d061e406201ad5cd2146093c80a4021801e008401a823100ba00e404082f3029a00f451f4039804200d402e8231001e01a402f9191107e00e457382f900862464a2281a9084d01a6118883f02ad017611887f300b900d6010800f006a1fcc835805d9062020493d8a3e806b0084007803501020bcc0a6803d147e657c13940358042003c4028003069e464441f803905f202e402180851fca41448258f2b02ae2b9c3b780350a6a5c541b494450716108a01cc83f007202740ab4021801e2014001805d00d20d3c0109191107e024c01c809d1fca4144825904d1d7613b427d409d815e58bc8e597b1160657cc33d94448127000c17c804300ae0216b179445318d015e7f290512096024c795402180ba210c010806900ba235c4028003107e029418a805702ca3aa480a8ff109da0b840424057862a015c76582e10139015e3b7831d2722284c4ac89f700ae167c00090e6814b406487d91010bea3be202bc76f00ad027677c8ef31d12024e3b79a4e80e305940548ea8804301a402e800f11f2000c02f802102ca40642cb8071107e139401c9015010b1e5c1af402180ba210c02f8069001e235c4028003004243ec3b7872b00720be47aa8c11204a15b44ac89f70fd1008602f806900ba003c47c883f00720be4608891900e2084c33a802103f101c604e9433016900860ba8043288a02e4103805f0d66195c29784d70a1a024c01082c30096133c447871d2d1e08aa01cc0af24f600e453e406990620176040805d01f65c2c26f94db25e5017647c800f02ed015e39587e8808722dc3ee403d83fe2ba493d971514fa21142978759009500c6088904a804f0bc41eb82da801f003c47c802700620bcc01e804d007e20a4021403f90ce07da01ec8f9001e00c417980b3004e00f401f804303ee50f4c9f82c30dca1bb4b5e8057019a12e202bc38b084a0e0c4d340459ff2428c27d8ed4808749ec1b9403f91f2009c3af83a100620bcc47c800f003a07fc059875b004e07dc02582b90eda1bb43b49445007a09344028003008a14ac01f84b90706) (ReplayFast.packedGroup 6 0x5d1414c828107be0f541658861279e231426f803c807f240c36281f103ca1ad410f841100f600fc29c87330e22073c09e403f92061b1c0f88bf903ca1a8c208807b119614e4998803d80464502013c017000e1f0c17982f9001a0d344218831107e37e401384b91216232cc64803d00f6611c5738176807b0d3425c890b043e23d42438181001a114c19483fd07aa0f7421493cf15660cf446288db0002270cb4280a7001212545f389b3257e44f41c2402791ea005c243800d000e00f41dc841b03f10066c648019004d00f647a80170f860bcc2439617107e20c400382f904120dc41ea83e507ce231416d88cb10e66324013c7ad011e3fd40134017800e1f0c17982f90a0a005c01f8001007a003447a834d106207dc0e38c99193a3fa48fe80e7163500fe2828875116203543e18f6f088e03ac22686790cfa071c1de803f02325204337403d8a0a005c43980071e9622c43e182f306520be4069803d04120dd41b7843b118a01140fc81f311ee1b1c15a8bf900460d5cc648129027a08fc02a805980122fc45e28b9b1c922c4a02ac613052667341e64045808a673c026c1f11205011600b803d116210ec0fb88f71c5900f600b80070f860bcc1dc8fe90cf219f41de841f06ad009e270863d00da1d02011c83132c1005e01e80231162087c3e182f901aa005c678837b0a0a213435185ed03924cc4226800705e6582c2a386810a966adc01381ad06a6643c43f85110db6329c4758340804f1f0c17c8023039222c4226821f01aa005c678837b004e00f435180070f860be401181c9116217b4b0586810a966adc179844d0002087c06a801719e20dec28299cf03e20124229884d05e60ca443f89030db61c441a68831241a036c022804d046612544d992bf227a0222026d047205e0c6c7c1404595ce0b9a01ec8b100460724226821f0f860be406a801719e20dec282884d0d4617b499880071aca07e40f983bd03d2003447b86c70a962fe43ff913b22ea21fc388837f0451008e282802303e6141401187c305f2087c462800705e600f4022865503ed0116c358357008300340fb403f8d8e07da01ec505004622c401399ea806301ec25c40278036122a011c8b1038e326a003c7c305f2035401180070d6a00c410f815f23f264540138505038e073c7f4833d3271009e00380310f860be41798023007a03540af91f9007e0d34013804118a9009e3288189043e25f41e8822b017e009a020c34d0f86232c47a893100921c2c10f883131920cf42118487219900fe35180310f86131400382f905e6008c01e804901aa057c8fc821f118a645435a803918aa002448188ab002a0acc4be8573174e241c435929f09a223ac8da8281034e0ac201ec1f123f100c600386b500461f0c17c80d501a60bcc018800d11ee2fe410f817b118a00f41da897d0a0a0f4433b81f102b22bec11b864d095e117c2a9848f09c21cf48c78897311e109c9ec824d0532121c01f86130526417c8448311328100fe00489310146415c889901f328244442fa8f02807b231406980d502f607c401f81590a0a0eec1e8823708be05a458b4031800e008c3e182f305f200c401e821f07b2231402280d301aa05ec4be87c3115a20fc9d28505069a037caeb8177009a07bc66783e5011900f643a87c310ae00c4179834d000e04bc01e802502a2001c3e182f901a60354097802310ae21d4020800700621f0c17c8023118a01141d783b505e6210c418883f119663243ef804d199e138400387c305f20354011803f02ea23d404691ab048210c43378fe9090e07ba026cb0324f60232022c51f09be03ccb8d403d97da3152018c007025e00f442b887518aa00c45f64041803229fc0128a4514f500e63e18038807b50044be400783ee008c3e182f901aa0bcc357800d11ee001c282803f030a1954020855323ce10c41c583b5075e13940c9819d1fd2111c33c800100c245940228205009a021c01e404d8de21fe41029229049a04b40268f811d3601647c5404d8dc203a4294404581a62314d4898bf2d0901063e182f901aa008c0038505007e22c435186c70ac219bc2908fe91c1a64e41d7833d02bd00f604682e880730d5c1794007801a1f0c47b8bf900460be417986a306ae122400380fb0ffe00e40f9819f033a00f4262804509720024309965c807b22b401e88cb14dd00f610495d5118a5d2c31b818280731f0c17c80d512fa4844011803f001a23dc17980070d6e067c02687c305f20354011897d007e067c90880d3001a23dc17980070ffe632407d848906ae2474167886d08d600f40948205025a3ed2003c00d06ae09343e188f70912034cc9880d50b86147c97198f703e639a47578185033e067401c897d2532479c2189211042e0e2c272915f08d603d46db8e0900aa001a01cc8af1196196458b80de80471f0c17c80d501a6030c1798017004617b409281271fd2010435788f7039e00e42e1851f20c6232c03480f505b101a647b81f1001a0d5c45692e3094a170c28f8bf9025e0ca436282d901c6015c43284dd0c062d4c0ad8d5707fa1064c1f805d80ba15645db806385ea125202ec00915c201744938a59022e16ec696927919fd0176348800912861d440e8857f03762ca202bceaf0ff61cdc20b403980ae049401185ed00821abc0e7800d0f8623dc35b8bf9024e)))) (q (q (ReplayFast.packedGroup 6 0x245fc90b131ca2c4c1fe924f125a2f8201cc45711ea2fe4a8583392f7900ce3c687d2805311943b580770672183c32d949c801718ac33a8e65001638d2013c64d015a1a649058b63075204f4025869f0e5e082c15340258cba4ee2011c4f32e99003ea228905198a20c4007401f82720b5a00ec3392445006e0f88c3115ae10da00bca3d1235002e000858e800f1b1c00e8007076e23dc003801d0d46002c466801f17f20d0c468960b0a9a157400b8023023e157c898966f17321f247f08ed503c6009400d8134804b07942ac909c80472c8c0f88966803f002c466801d000e00643e4813f004602c43e4813f01f62e645b5401991ee002c46687ab003a582c00385c3003e1f243fd813f058e02c4375873709ba0064b5a832a803f002c46686a3003d007600387b703a60bcc17c800d100a582c351852b117e0074418883f02ba2bc409b86fb0ede1e6c5118a19009e07dc1a788cb004e0934898854b13262e6458040198a3e627200bcec11205002e00382f300162bc441f87c905e5002e00b800d03ee087c00c801705e620c4003804f11966324012815d069e093456e81d305f21a8c29580270a9600cc00580291e3a07545fa82a280670be4351800703a6005c02788cb0d6a44c406b40278d6a44c401940258a3e57cc1d588da802f005c1794019803a1b1c00c4023827e155c179401d8f6e210c17940198032240a00dc107072d006600d8019027e0bcc00382c70d6622ac2af8557016204fc5cc81e316d5006647a80178f92001e3e182f905e6034c06a8007002e006401188f711ea22ac4be81f703f205d4012821f003a638444a8015004e55841ab87fd2d96068c1d69298803b0124c89801d0075009645588f50d4600941ab841f07725a04c2d812b00e9009628e859506ad008e018802312fa19c433b87c3274a006400b800705e60be406a80d306ae003441f82f105b608240fb81f9033206b44e1885d27e205dc0ed8559004a0daa018c02312fa22b444d87c3002e001c179834d17f200c40f987c305f2001c00b801900464e944be889b115a0bcc1a68bf900620ca406a80d3018600e41e183c112060ff414d841905320824905838910ba64cc07192e32d66129402e803d095a30ca01ec2f30652016201cc7c312fa226c456834d17f200c4457821f03f21b1436384b900ae1b4414d914080632de401884a1198e00e40f8804880730d949828bfc80631b44865841d0705008e00b80070f860be406982f30d46232c01c834d0062008c48186c703e20e7cb8a81cd1d5e44fc1984023807a21d4b05838b00621f0c01c824d10ae005c00382f9018600fc6198345004615e41dc83fd166e2edc1688ecd03763362011c2091196006400b87c305f20354069852b117e008a01fc03d2c160e2c01887c305e600e412688cb0032005c003832905f20354069852b117e24c401f821f0772008e022804100464694c0b40238d46399c01181f280831a8c7048040808b1a8c7128041839a008e0f19331039e272c011403f80120ff420c8062807b00c43e182f300720d344658019002e001c17c80d30d46240c35b84b9007a24c401d853923520734c9981c3253100f603f8bb680631f0c17980390032001c17c80d501a600f401f80410062087c1408299084a0bb43928637030618cc0f94041807e00f43e182f300720d3400c800705f2035406988750772240c14d829903e6453436286c7043e217446281b7008100fe01e87c305e600e41a68019002e001c17c8209007e21d41d4890303e60354069914d10ba2314b4086c7290e01068c9866e807f2134c89835503e500f63e182f300720d345fc88cb0032005c00382f901aa1a8c01e8209086600fc29c991323525dcc20e812b120622cc831914b0d8e1ffc8a0403f8d461f0c17c80d511960bcc0038017003200e401e820908660d345fc887507526144a41890325c619543ff81b10d8e0a748a0403d807a107c1dc403d869a0134018841d180212e401dc1711fa100e64658019002e001c3e182f305f203540698039001a210c418883f319200ec01e86b502ea00fc8a681ef29d2008c33c866f04de270c0d68045043e481cd488040808b1ad443a841b29060ec4b809a9103b60ba201fc00d0d46078c48d97a724f667044e58b032356008c137803f2906010420d83b106c612d2020c4b91566029c49881db02ed00fe927833d084500f6020803880472134011403b844e00e2013c6db0dce09a2011c389235221cc1d482ce8033005c00387c305f20bcc351852b117e009c01d838b2c1600f400c88f71156120c4768357049a008c1dc968130b6070c94c86810a8e64cc2a58bf9059a00fc7ba8fb71f1e3dfc8d28a06807f408401f8c15204d00fe1088963122a00fc843831b224500fe48883b30f45008e00c88f70f8600ec1798027019a0d5a00cc03b004e005c3e182f3007e00f43e182f305f2001c00b80270076240c0f280012c16087c1dc83c310e6232c3e18357090e32641f283e7056a231401194870032524414e8182807f32341ab403d802e00f201dc017007600f699581f680771ad40138017000e1f0c17c82f30002079401e88f71156120c476804912fa644c1b08bf900760b342a38ab2807b1f0c179800105f2034c06a821f02f6009c00b800712062fe40f886c70d8a12e401f8429084a) (q (ReplayFast.packedGroup 6 0x1d4467392ed01120504661404f8d825ad42e1869b0a3e00e49d6947f0f5e5fbc2f3869f009e0fec602404fad6a1abcccf88e510c602dc831404d91ae008c47e80c301921f0c9d640338b861a6c60d9165307e5ad4360803f1ab6008c27980c3145e501a00fc007001a087c0f88b370066007c2e1804b22ca60fc022c1e30089012e2e184b5085e020c779401f801a2fe40198d5b0fae2edc0f88b37000e18541a880cb009612d400f8c07011224944978699251228e493c92d727c605b46738d59038e22c464e847d0896060499e891b06fa1132025cbb706a2032c0068bf90066356c3eb8007043e194c2e384d70d8623f4023994303d2078c0f38dd31ebe3da449188b10689011e26b85c70ca6457c8b092390cea14943fd87370e5e218473d852d1e3d00ce003800d0c2a2fe45db821f004e171c02383510d2a032c019915f22c223dc28c87d10d9225bcb4c4033843e1854013804709ae171c329994303d2079c6e98f5f1e7a4e643e4889519ce11a40b68033339e25bc1718f66808f135c2e386530d36147c8b2983f03c6079c07887f513ba17b42f58e35008304a41ab4007801a2fe410f85970b6a16ec14a8351096a1a6c28f80410ca6459426b800703c6079c02289dd0bda17ac45486f709665d1c9714045a2ca03c4329851f0d361abc47e804509662df4bae8b9901a90116078851f115217b434081cf00ad001e0068bf90b6a0d442dd84b500821f4414a91650ca6165c30a8bb7043e306c0f996b50d8200fc6ad88fd15c63bbcc94888519ce0ab40bc800700564e6201fc4d722ca194c34d86af0fee1fd447488e5007e02bc05b93ad20c65d1c2f586f6807f218c3df85eb0962180a006c03f176e306c0da800d06a223e42398d5a807f23e401f804903e2011459b403f809a07c459b804b19ce05ac00683510d6e2edc47c8d5b009e12d40d9801f11f60d64044803f0d92011c06392e11986296c10c92dd00ca1bbc97a404f8096339c47c8d5b009a07c459b8bb7001a0d4406586b70ca623ec36480c725c206f401f8cc314b20d641a689cf0ebe545410c809517d208ec932404d8096339c0f88b37176e00341a880cb0d2a1adc10f85970b3e30a4024865311f623e429786c91ab61b0c06392e1037a330c52c83591286273c936875f2a2a086404a9517069a49940b68be9094a071c3c687b50a8214643c5404b91f207c459b8bb7001a0d4435b80450092172c02584b51852020c36286c311f6031c01f8cc3003e02240238adf00ca6804779404b83e22cdc47c80450092172c0c08bb7001a0d4406586b7043e194c47d84d70a5e091436480c70112330c3228139009619ecd57971b34a6213c0df9943104a20c445e8081176a0892025c21f009605b40dd8b2d14ae215c25294270f661432025c1c708fa4a72022c00d06a2167c076856d176e032c6ad8e21349263fc1998925139a0d64022811522da12d403984a50df101266658bd880832fe42cb82950b76147ca4784b4807f1b243cc89d0804f000c0138bb6807323b44738ca8804f00fc0018d59004e06ec0208003096a1a5c024813500962cdc01c813119cd00e601c8041009204d40258003004e2cdc5fc8697114206ec0c084830cbe29449dc88c730ae34d43c686c7009a12942bf894b13d9013625a92e30aca19bc14980d503de020ca208ef2809707c401c4049807207c402580490006251a025c04117f101260208bf9004e00e4001804931f6275c25a85bb1812170c2178ef28093000c25a8083166d010647c8038807f23dc01cc00318a900de5a081f8806723dc364402782da00e401f800303e21204bfa8c31339e071c45b84b500924b2c47c87d10f0a2edc59b8d53006e020c2dd833b19020adc69f87f70082009c49f892b146656e408d881d1a6a030c019404191f2071c3598181267a1b1c72c811c804f2edc59b84b50106192cac38ce702d653c4020802725e90126240863b339e504405c80e3112a18b431381f12fea30c435984b5121e2edc59b8ce7006e192c041816b05720104022892925ba4bd49ff8027831604bc6618027186501160418bb72aee4fec17b8d3480830d642138155013e4e8a01fc0031a9d00e66698003807222fc00484b500062f9caf38a09262e00fc4b58b9a807f00245f395e714124c5c00788b7007b6a0c0b640038072002425a803d17b223e45fc85bb007e05b4ce780e117f25a843e482e305c2000c3e98793179d00fe47c8bf9001216ec070845703e200245898c791736120cb58403d896a314c0f8800919022c4a01dd0e711da1f6487d4039801200e45f788f717cd00e635b8009096a00e40b6821f17de673c47a8bf92a16282498b803d00222f3c01f866b0cea2a2402d8b9b31ca0d6c645825d043200ea01fc0090d6e087c25a88f5007a00445fc950b140628cc504892f13fa25e401f92cb0c6e5afa01fc3390b6e673c15684810d6e1f4419a835911d2219c00480e306460c94118845d30762e6c589841d2e2d004624081c7116e4a6428f88670c5a17b42f5871711521bdc2c18010807b1adc24088f517f2542c4fe89d70b6e071c45b86b317b2133401e86a3007e1a0428c857516ae15da01fc62f0c5a07bc4418716807b2f6447a8bf9116e1acc5e783a309de3ccc5f0403980122fbc01c84b480771a1c32385ad0d72282498b89ff0ea2) (ReplayFast.packedGroup 6 0x241200bc16d001a2fe45fb800f0092001c004821f005265dc5f889b3004e4afc10d913d06a20224c1f92c50fee1fd41d5400d800e005c0b68457066e2fdc00680890d0a1904a4e4017801a02245fb801f227a4a3c00b401f801e0124003800908ca11745f8978b1735005e9588006801b001c004801d16c20034193846517ee1f6c0038465001e01245308a09002e579cc7687d1003d003610f8007001200745b085e717ee003c02486b1004e1fcc01e84d7305a084c2e4864f1cd6038c1a8866b0cf616ccc76800d288a28244318b9b262e24bc010803a807b3294013403ba6ca0d6200fc4b5307e0d4200ec1d903ed005e46f88dd0c1e54c2007c007001215b4007801717ee00ec5fc801f003900ee23180ef0b4e1f64aaa81e1232a567c30e8663313d007e35980070012005c5fb800f01de23d43648689003e1f4401d816d2ef62e6cc0480fd13fa57a401e84b48077118ca658459038222844d2894e803f001c00780ef08c6005c5fb803b0d12007c25a803d13fa03f40f096d3232900f60038009002e2fdc007825906a2087c89e804f2f3900ee4ef89d712ae27f427c401f8b424a0a00bc6c7000e0024007856d002e007660e8bf10136199400f4017802e23e44768bf90b56001c007846301de07642b680fb1f65005e003800f08c603bc47c8bf90fb20ce42d5910f079a42e2007c56d000e002400b8c1d0fb22fe447c8bf70ada001c0048b61002e307401387d917f2007400783510d0e166c35e8a09262e1f4401e8b9b08ba00ec18784928077001c0048b61002e1f442b68c1d003a2fdc01387d917f2003c1a8859b007600f62419445327e010c602403b97ee1a1c35e8a09125e4c5c013800700122e6c9b2835900424b2c01e40218ebe001cc0983ce803b2fdc0038009002e1f645fc8b610ada307401387d10b2e173c1a8833701da293c048992731da030c4fe8a0913ae24bc9eb856f00e623d4d41816d038e1204ce78c31116e5df496589cb2b0e59fc5cd8839107a210c447889308ba245c0108748802f001c0048b61002e00ec00e805117f1007600380090672201402a8597009a2fdc2b685d901da1a8c03e8a3717e20074455878d11aa215c02c89fd13fe28244eb8751125e4e1408b8519018615a425284af2dfa022202cc007100a0024899913d1626022400a924f0566097202ac0510f062fe2028c04d17ee173c02c83508077005c003800916c201445fc8903120a2fdc02a803a80b303b40ee403b800e05b422b85a700750156455800706722fdc2d3804d0ada071c24099cf00aa0d443519a251236304402f8a37103e07e402bc7432355015624081c71156169c35a856d0a56146c1d18f33011242f44fe89d727090146003800916c2005c0288bf7009a003c1a8859b000e01540b6845721ce23b487d40558b36001c004805508ba2e6c659933c80ab1204873400f8d6a087c007805500f207e2007c8f5000e002422b845d02da2e6c45b800e80ab0224003800911ea1b245fb8055234644f42508a09262e01640b682dd00ae2e6a02cda83000d015604488f50d92001c450816d09020154003800911ea1b24450816d05ba2e6c5fb913d14124c5c02bc96b000d0156004887d0db243ba028c00700122d8400b804d09ca2fdc2b68a83043e0c9c232827b06a201540288a6b314257ecd0b8889110e222c5f7889b114605b45cd87b704464d3c0e38c9d08fa022442b956119220974aa98a451882200c0a18d77205a52fa02ac0070012087c344868517de088c044405194be4afc0038bf7064e09ec1a886b50b52001c004821f217a1ae4027c08900f21922026cbf7000e12d400185a10c8e0c9c232820d2bc61afa00bc00700122d843638017005f001c004802d805a23e45f8401797f21ad42b6800701da16ac01789df13ae01344978a2f002e000c02740178d3616ac07683390ada194c00e881f0372045c3c6874300e6030c28a83cf1686005c31c862b30e900be5fc8007001216ac07683390ada686425a865303e2013c01d845308ae11740b68b9b339e2254bbd802f230d013e003800917f20ce43ff8bf1217211941e6910e809b2fe41a88007001203b40628bef13b629744ef897f11ee2fc42329279048e252460f816d1736226c1568033838e11f4226401f81de026c1f9839b0cc2254c30d8050801b14b4bd54007819e2edc0068bf90c2a001c00f804901da1f643c883510066356c3ff86cd124a28bc0dc811725ce207403980c30e861e3400b84b51902686459b89df03e2255c49a8c1a802f1a6c32985cd0a2a3ee45a1801680672edc0068bf9003e01243c883510fb2001c0198c1b004e173487d8bb7001a2fe400f80490f220d440198c1b004e173432981f1166e1a6c07680070d5e087c474804d0e5e1ce428a850d00e6129425781b90112249c3a8857e809b4e045ac8cab1cb202847d4402f83021cbc39c873b199214541fc8de51c6a0a640174033803e0124076800703b203ec3638fa8803f001c006861517f22edc00f8c1b00660d4406592e508de4b04aa78d5b02da339c49788f72ef628e4b6e86c88067007c60d80e9000e170c7d4801f183603a4003800d17f22edc0f986550b861a6c0268d5b11ee1b24641821f0c2a00cc25a851f036a1b0402780c301a62314aa796ab33c263dc033806b124e11d40b688e9231e))) (q (ReplayFast.packedGroup 5 0x540098bf9000e002419b80050e862794c5f81f116c203a400c8351002e001c0048463000a23dc3648793088220840b68a2f01fa64f45cd847f112a5c5a00cc015000e00240078049000a004c00887c903e22d8423180e90d36147c00c803921cd00661488bf9000a001c0048bf111fa00c43eb89ef079a650200ac0130f9200445fc8005001e012410f85bb0b6a12d41a89165307e260c04b87572eba0a4425981f10d8200fc47e92350061004e0088bf9000e0024002800f0092087c0098743002a1a6c28f81f116c200742dd84b522ca60fc04b87570eba5d74b5a86c1007e39a4391882302c612bc47e80531792006410c887e803b001c0048463066e003c02490ab0072005e5f884f32a090056003833717f20d442da90a0802700445fc800700120cdc002800f0092639c25a85bb216e07c45b080e91f325ad40098351002a129c275808908063b6200ac4b50b763e6407290b52b2e211a009c00700120cdc5b08463215638d45fc8005001e0124358869b0a3e00e45f889a309121f5cba8802307fa10fc85c807301860aa41f181ea80232fe40038009000a19540078049043e0d641ab80130b862abc0f88b6108c600448b2983f2d6a1b0401f8eaf11fa268c8e38c8b24e20db40bc8c650056572c09d401386ae0d645fc800700120cdc0028655001e012435883510b6a07c45b084630022171c71a801324e242dc0d481971cfe426412f9038802700140038009001e012419b835717f20d442da81f116c203a41ac84630022171c7cc96b5215638d426b86550d62004c03991d114e21a643b191c70e66523c29381ec8027003c0248005000e00245fc8359066e0d5c1a885b503e22d8423180110b8e195426b80e91f32650c79e98411c6a135476c8b9b2e2a06a40ce8955079618245454011896a17a4407400d805e00165fb800f0092001c004800d17f2005400e8b61000a086c89e801706a202245f7851f0bce59ba002c00d120a003c024801f096a135c5018a33141224bc00a8007001200745b081c7001a2fe45fb821f0b7a004c229846508ba00dc5f88b9b01c60044a2e97c506a200143e881f900e6015c9934013803e12d4504931713fa4a240038009003a2d8400a800d17f20ce40078049043e12540098b9b06b6322c85892d709422c4c5f881752d1e195c43388e31151004e0038009003a2d8400a81c7001a2fe45fb800f0092087c99e847d2aa607e41bd82351152004c044401f800e002400e8b61001a13940018902802f1a24a894015801a2fe45fb8007001205b400f801716c207040038009067200a40b3915927ca2fc4589868517360054044401f801a) (q (ReplayFast.packedGroup 4 0x44071933d18fa05b2008c00700120ce40008b13006a2e6c3eb846527f624944bc9289064a49e446e82ad02da226c019400d800e00245fc800306a216d419c80011626003425a802701060fc45b0400d800a194c00780490b8e000c1a88bf911ee1b243c98007001216d419c8001162607cc006800b00222e6c24c840713620094519816d27c6208424099cf26921f2c8554011912a06049cc400d800a1b0c00081f300060d445fc88f70d921e4c00380090b6a0ce422b845d02da2e6c02d99cf1c6a1f2c7384003800e00245fc8339000200140078049043e1a6c28f80030022135c3299165307e00340f980f103c6079c3fa845708ba27740b68b9b0bda17ac094801a8023009c0f9400d8a3e1a6c2e1803909ae194c8b2983f03e603c40f181e70fea27742f685eb008238ca001c005001e01242e1800700122fe40008b13043e000c8b2983f008a07ca001c4b50b76012a000c00d00021b1c002400180222fe40038009000a1954007804900261f2400a801731ce00640018b6108c6007487380070012000c5b0846301d20004b5d816d066e003c024800b0d6223b4475847f17360d6c26a84a100e60864153806f0c7202ec2c94001a1b600047d1401d800e00241fe841d2d5e05bc5cd4019800e00245f88bf9000a07c41df8b60802f) (ReplayFast.packedGroup 2 0xe0024002802d000e00245fc833900022c4c002800f0092087c00183510b6a00345f888fd08ca1f5c01a869d173600442e38653001607cc6648181008e078c0f4910f0f02248a008c00700120ce40008b13006a2e6c3eb83510b6a12d40419a1b16c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41578 : (runProg 6 (evenMask 217) (s41578,get4 s41578 0) p41578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h23 h30 h60 h64 h72 h78 h80 h87 h94 h96 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41578 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2838 u87 87),Z7430,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3760,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1415,Z5247,Z1415,Z1415⟩,⟨Z2202,Z6310,Z2202,Z2202⟩⟩,⟨⟨(R u8 Z158 8),Z2997,Z7609,(R u8 Z158 8)⟩,⟨Z1020,(R Z4174 u78 78),Z1020,Z1020⟩,⟨Z1614,(R (R Z5416 u60 60) u124 124),Z1614,Z1614⟩,⟨(R u109 Z2328 109),Z6694,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u8 Z356 8),(R u128 (R Z3314 u96 96) 128),(R (R Z7788 u30 30) u94 94),(R u8 Z356 8)⟩,⟨(R u23 Z1151 23),(R (R Z4728 u60 60) u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1876,(R Z5709 u96 96),Z1876,Z1876⟩,⟨(R u49 Z2526 49),Z6858,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3553,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1301,(R Z5098 u78 78),Z1301,Z1301⟩,⟨Z2028,(R (R Z5832 u60 60) u124 124),Z2028,Z2028⟩,⟨(R u113 Z2718 113),Z7079,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2866 u64 64),Z7468,(R u65 Z30 65)⟩,⟨Z924,Z3811,Z924,Z924⟩,⟨(R Z1460 u96 96),(R (R Z5282 u60 60) u124 124),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u43 Z2225 43),Z6384,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z193 u72 72),(R u45 Z3115 45),(R (R Z7654 u30 30) u94 94),(R Z193 u72 72)⟩,⟨Z1036,(R (R Z4357 u60 60) u124 124),Z1036,Z1036⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5496 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2361 109),Z6779,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z423 1),Z3375,Z7835,(R u1 Z423 1)⟩,⟨(R u23 Z1169 23),(R Z4981 u96 96),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u109 Z1924 109),(R Z5754 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2558 113),(R (R Z6937 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u80 Z604 80),Z3587,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R Z1329 u30 30),(R (R Z5138 u78 78) u96 96),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2054,(R (R Z5870 u60 60) u124 124),Z2054,Z2054⟩,⟨Z2758,(R (R Z7128 u30 30) u94 94),Z2758,Z2758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2885,(R (R Z7522 u30 30) u94 94),(R u65 Z63 65)⟩,⟨Z982,Z3861,Z982,Z982⟩,⟨Z1507,(R (R Z5311 u60 60) u124 124),Z1507,Z1507⟩,⟨(R u43 Z2243 43),Z6486,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z244,(R Z3179 u64 64),(R (R Z7697 u30 30) u94 94),Z244⟩,⟨Z1093,(R (R Z4544 u60 60) u124 124),Z1093,Z1093⟩,⟨Z1778,(R Z5612 u96 96),Z1778,Z1778⟩,⟨(R u80 Z2476 80),Z6801,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z478,Z3451,Z478,Z478⟩,⟨(R u8 Z1215 8),(R (R Z5039 u60 60) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1968,(R Z5772 u96 96),Z1968,Z1968⟩,⟨Z2626,Z6979,Z2626,Z2626⟩⟩,⟨⟨(R u45 Z634 45),Z3639,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1358 u94 94),(R Z5160 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2076,Z6046,Z2076,Z2076⟩,⟨Z2779,(R (R Z7229 u30 30) u94 94),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2965,Z7558,(R u65 Z116 65)⟩,⟨Z999,Z3886,Z999,Z999⟩,⟨Z1579,(R Z5378 u96 96),Z1579,Z1579⟩,⟨(R u45 Z2309 45),(R (R Z6590 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3237,Z7759,(R (R Z299 u72 72) u78 78)⟩,⟨Z1124,(R (R Z4681 u60 60) u124 124),Z1124,Z1124⟩,⟨(R u107 Z1830 107),(R Z5664 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2509 113),Z6835,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3495,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1261,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1261,Z1261⟩,⟨Z1990,Z5792,Z1990,Z1990⟩,⟨(R Z2675 u124 124),Z7011,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z749 u16 16),Z3694,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1394,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1394,Z1394⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6130,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2804,Z7400,Z2804,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2843,(R (R Z7444 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3764,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1421,(R Z5258 u96 96),Z1421,Z1421⟩,⟨Z2206,Z6318,Z2206,Z2206⟩⟩,⟨⟨Z165,(R u43 Z3016 43),Z7620,Z165⟩,⟨Z1024,(R (R (R Z4180 u60 60) u78 78) u124 124),Z1024,Z1024⟩,⟨(R (R Z1622 u87 87) u96 96),Z5460,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u45 Z2332 45),(R (R Z6722 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z363 8),Z3321,Z7798,(R u8 Z363 8)⟩,⟨(R u23 Z1155 23),(R (R Z4911 u78 78) u96 96),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1881,(R Z5716 u96 96),Z1881,Z1881⟩,⟨(R u49 Z2530 49),Z6875,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z586 u16 16),Z3560,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1306,(R (R Z5117 u78 78) u96 96),Z1306,Z1306⟩,⟨Z2038,(R (R Z5840 u60 60) u124 124),Z2038,Z2038⟩,⟨(R u113 Z2726 113),Z7090,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z2871 128),Z7477,Z35⟩,⟨Z931,Z3818,Z931,Z931⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z5289 u60 60) u124 124),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u107 Z2230 107),Z6450,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u1 Z201 1),(R u45 Z3125 45),(R (R Z7658 u30 30) u94 94),(R u1 Z201 1)⟩,⟨Z1040,(R (R Z4457 u60 60) u124 124),Z1040,Z1040⟩,⟨Z1754,(R (R Z5506 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6784 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3394,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1201,(R Z5002 u96 96),Z1201,Z1201⟩,⟨Z1939,(R (R (R Z5758 u60 60) u96 96) u124 124),Z1939,Z1939⟩,⟨(R u49 Z2579 49),Z6949,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 Z608 80),Z3613,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1337,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1337,Z1337⟩,⟨(R u8 Z2058 8),Z5962,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2764,(R (R Z7139 u30 30) u94 94),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2921 113),(R (R Z7531 u30 30) u94 94),(R u65 Z67 65)⟩,⟨Z986,Z3874,Z986,Z986⟩,⟨(R Z1514 u94 94),Z5352,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2249 43),Z6538,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z3184 u30 30) u64 64),(R (R Z7702 u30 30) u94 94),(R u8 Z261 8)⟩,⟨Z1098,(R Z4576 u96 96),Z1098,Z1098⟩,⟨Z1782,(R (R Z5622 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2490 49),Z6808,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z488,Z3456,Z488,Z488⟩,⟨(R u8 Z1220 8),Z5049,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1975,(R (R (R Z5776 u60 60) u96 96) u124 124),Z1975,Z1975⟩,⟨(R Z2650 u60 60),Z6996,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u109 Z663 109),Z3665,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1365,(R Z5164 u78 78),Z1365,Z1365⟩,⟨Z2081,(R (R Z6066 u30 30) u94 94),Z2081,Z2081⟩,⟨Z2783,(R (R Z7248 u30 30) u94 94),Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2971,Z7574,(R u65 Z126 65)⟩,⟨Z1003,(R (R Z4111 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u23 Z1583 23),Z5382,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2314 109),Z6618,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R u128 Z3242 128),(R (R Z7771 u30 30) u94 94),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1131,(R (R Z4697 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1850,(R Z5670 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2513 113),Z6843,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3501,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1276,(R (R Z5078 u78 78) u96 96),Z1276,Z1276⟩,⟨Z1994,(R (R Z5804 u60 60) u124 124),Z1994,Z1994⟩,⟨(R Z2679 u124 124),Z7024,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),Z3712,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1400,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6178,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2808,Z7405,Z2808,Z2808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2850,(R (R Z7453 u30 30) u94 94),(R u65 Z22 65)⟩,⟨Z905,Z3773,Z905,Z905⟩,⟨Z1430,(R Z5268 u96 96),Z1430,Z1430⟩,⟨(R u43 Z2214 43),Z6338,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z181,(R u107 Z3041 107),Z7633,Z181⟩,⟨Z1028,(R (R Z4243 u60 60) u124 124),Z1028,Z1028⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5476,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),Z6734,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z372 8),Z3326,Z7809,(R u8 Z372 8)⟩,⟨(R u23 Z1159 23),(R Z4915 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1886,(R (R Z5740 u60 60) u124 124),Z1886,Z1886⟩,⟨(R u113 Z2550 113),(R (R Z6892 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3572,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1311,(R Z5127 u78 78),Z1311,Z1311⟩,⟨Z2046,(R (R Z5854 u60 60) u124 124),Z2046,Z2046⟩,⟨Z2745,Z7102,Z2745,Z2745⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z2875 128),(R (R Z7492 u30 30) u94 94),(R u1 Z39 1)⟩,⟨Z936,Z3827,Z936,Z936⟩,⟨(R Z1488 u30 30),Z5299,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2235 107),(R (R Z6460 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u65 Z225 65),(R u109 Z3141 109),Z7664,(R u65 Z225 65)⟩,⟨(R u23 Z1056 23),(R (R Z4501 u60 60) u124 124),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1769,Z5590,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6790,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z465,Z3412,Z465,Z465⟩,⟨(R u23 Z1206 23),(R Z5013 u96 96),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1955,(R Z5763 u96 96),Z1955,Z1955⟩,⟨(R u113 Z2603 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z615,Z3617,Z615,Z615⟩,⟨Z1347,(R (R Z5150 u78 78) u96 96),Z1347,Z1347⟩,⟨Z2063,Z5984,Z2063,Z2063⟩,⟨Z2771,(R (R Z7143 u30 30) u94 94),Z2771,Z2771⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2934 113),(R (R Z7536 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z991,Z3878,Z991,Z991⟩,⟨Z1518,(R (R Z5370 u60 60) u124 124),Z1518,Z1518⟩,⟨(R u107 Z2272 107),Z6558,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z272,(R u128 Z3195 128),(R (R Z7735 u30 30) u94 94),Z272⟩,⟨Z1105,(R (R (R Z4580 u60 60) u96 96) u124 124),Z1105,Z1105⟩,⟨(R u43 Z1801 43),(R (R Z5644 u60 60) u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2496 49),Z6816,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z500,Z3463,Z500,Z500⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z5057 u78 78),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨Z1981,(R Z5782 u96 96),Z1981,Z1981⟩,⟨(R Z2654 u60 60),(R (R Z7001 u30 30) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),Z3675,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1384,(R Z5170 u78 78),Z1384,Z1384⟩,⟨Z2089,Z6077,Z2089,Z2089⟩,⟨Z2787,(R (R Z7257 u30 30) u94 94),Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z139,Z2989,Z7593,Z139⟩,⟨Z1007,(R Z4137 u78 78),Z1007,Z1007⟩,⟨(R u23 Z1587 23),Z5393,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2320 109),Z6658,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z341,Z3255,(R (R Z7776 u30 30) u94 94),Z341⟩,⟨(R Z1142 u94 94),(R (R Z4710 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1859,(R (R Z5684 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3522,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1283,(R Z5083 u78 78),Z1283,Z1283⟩,⟨Z2006,Z5812,Z2006,Z2006⟩,⟨(R u49 Z2687 49),Z7041,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u80 Z810 80),Z3719,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1407,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1407,Z1407⟩,⟨Z2175,Z6202,Z2175,Z2175⟩,⟨Z2819,(R (R Z7414 u30 30) u94 94),Z2819,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2859,(R (R Z7458 u30 30) u94 94),(R u65 Z26 65)⟩,⟨Z920,Z3795,Z920,Z920⟩,⟨Z1441,(R Z5273 u96 96),Z1441,Z1441⟩,⟨(R u43 Z2221 43),(R (R Z6366 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨(R Z188 u72 72),(R Z3047 u124 124),Z7646,(R Z188 u72 72)⟩,⟨Z1032,Z4300,Z1032,Z1032⟩,⟨Z1678,Z5489,Z1678,Z1678⟩,⟨(R u109 Z2356 109),Z6743,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3351,Z7820,(R (R u8 Z378 8) u16 16)⟩,⟨(R u23 Z1163 23),(R Z4942 u96 96),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1890,(R (R Z5747 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2554 113),Z6915,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u80 Z597 80),Z3579,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1321,(R Z5133 u78 78),Z1321,Z1321⟩,⟨Z2050,(R (R Z5863 u60 60) u124 124),Z2050,Z2050⟩,⟨Z2754,Z7112,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z2880 128),Z7506,(R u1 Z43 1)⟩,⟨Z960,Z3832,Z960,Z960⟩,⟨Z1503,(R (R Z5304 u60 60) u124 124),Z1503,Z1503⟩,⟨(R u107 Z2239 107),Z6474,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z3150 109),Z7675,(R u65 Z232 65)⟩,⟨Z1077,(R Z4514 u96 96),Z1077,Z1077⟩,⟨Z1774,(R (R Z5605 u60 60) u124 124),Z1774,Z1774⟩,⟨(R Z2457 u16 16),Z6796,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z472,Z3432,Z472,Z472⟩,⟨(R u23 Z1210 23),(R Z5019 u96 96),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1964,(R Z5767 u96 96),Z1964,Z1964⟩,⟨(R u113 Z2613 113),(R (R Z6973 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u45 Z627 45),Z3632,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1354 u94 94),(R (R Z5155 u78 78) u96 96),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u8 Z2067 8),Z6012,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2775,Z7160,Z2775,Z2775⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2952,Z7546,(R u1 Z91 1)⟩,⟨Z995,Z3882,Z995,Z995⟩,⟨Z1575,(R Z5374 u96 96),Z1575,Z1575⟩,⟨(R u45 Z2299 45),(R (R Z6578 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z3232 u64 64),(R (R Z7739 u30 30) u94 94),(R (R Z295 u72 72) u78 78)⟩,⟨Z1114,(R (R Z4638 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u107 Z1818 107),(R Z5653 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2505 49),Z6823,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3488,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z5065 u78 78),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z1986,(R (R (R Z5786 u60 60) u96 96) u124 124),Z1986,Z1986⟩,⟨Z2666,(R (R Z7005 u30 30) u94 94),Z2666,Z2666⟩⟩,⟨⟨Z724,Z3682,Z724,Z724⟩,⟨Z1389,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1389,Z1389⟩,⟨(R Z2099 u72 72),Z6086,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u23 Z2797 23),Z7270,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z2993 u124 124),(R (R Z7600 u30 30) u94 94),(R u8 Z148 8)⟩,⟨Z1016,(R Z4162 u78 78),Z1016,Z1016⟩,⟨Z1591,Z5408,Z1591,Z1591⟩,⟨(R u109 Z2324 109),Z6674,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R u128 Z3298 128),(R (R Z7783 u30 30) u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1146 u94 94),(R (R Z4723 u60 60) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1867,(R (R Z5702 u60 60) u124 124),Z1867,Z1867⟩,⟨Z2522,(R (R Z6853 u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u107 Z548 107),Z3536,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1290,(R Z5094 u78 78),Z1290,Z1290⟩,⟨Z2020,(R (R Z5820 u60 60) u124 124),Z2020,Z2020⟩,⟨(R u113 Z2708 113),Z7068,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96),Z3737,(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96)⟩,⟨Z1411,(R (R Z5219 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2180,Z6222,Z2180,Z2180⟩,⟨Z2834,(R (R Z7425 u30 30) u94 94),Z2834,Z2834⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2839 u87 87),(R (R Z7435 u30 30) u94 94),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3761,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1416,(R Z5248 u96 96),Z1416,Z1416⟩,⟨Z2203,Z6312,Z2203,Z2203⟩⟩,⟨⟨(R u8 Z159 8),(R Z2998 u124 124),Z7610,(R u8 Z159 8)⟩,⟨Z1021,(R (R (R Z4177 u60 60) u78 78) u124 124),Z1021,Z1021⟩,⟨Z1617,(R (R Z5440 u60 60) u124 124),Z1617,Z1617⟩,⟨Z2329,Z6713,Z2329,Z2329⟩⟩,⟨⟨(R u8 Z357 8),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R Z7791 u30 30) u94 94),(R u8 Z357 8)⟩,⟨(R u23 Z1152 23),Z4732,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1877,(R Z5711 u96 96),Z1877,Z1877⟩,⟨(R u49 Z2527 49),Z6860,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3555,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1302,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1302,Z1302⟩,⟨Z2032,Z5833,Z2032,Z2032⟩,⟨(R u113 Z2719 113),Z7085,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2867,Z7474,(R u65 Z31 65)⟩,⟨Z926,Z3813,Z926,Z926⟩,⟨(R (R Z1461 u96 96) u124 124),Z5283,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u107 Z2226 107),Z6386,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z194,(R u45 Z3119 45),(R (R Z7655 u30 30) u94 94),Z194⟩,⟨Z1037,(R (R Z4358 u60 60) u124 124),Z1037,Z1037⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5500 u60 60) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2363 109),Z6781,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3378,Z7837,(R u65 Z434 65)⟩,⟨(R u23 Z1171 23),(R (R Z4988 u60 60) u124 124),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u109 Z1925 109),(R Z5755 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2574,Z6940,Z2574,Z2574⟩⟩,⟨⟨Z605,Z3589,Z605,Z605⟩,⟨(R Z1330 u30 30),(R Z5140 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2055,(R (R Z5872 u60 60) u124 124),Z2055,Z2055⟩,⟨Z2759,Z7131,Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z2886 128),Z7525,(R u65 Z64 65)⟩,⟨(R Z983 u87 87),Z3866,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1509,Z5312,Z1509,Z1509⟩,⟨(R u43 Z2244 43),(R (R Z6498 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z247,(R (R Z3180 u30 30) u64 64),(R (R Z7699 u30 30) u94 94),Z247⟩,⟨(R Z1094 u87 87),(R Z4562 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1779,(R (R (R Z5614 u60 60) u96 96) u124 124),Z1779,Z1779⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6802,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z479,Z3452,Z479,Z479⟩,⟨(R u8 Z1217 8),(R (R Z5044 u60 60) u124 124),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1969,(R Z5773 u96 96),Z1969,Z1969⟩,⟨Z2628,(R (R Z6992 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u109 Z657 109),Z3641,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1359 u94 94),(R Z5161 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2077,Z6054,Z2077,Z2077⟩,⟨Z2780,Z7232,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2966,Z7562,(R u65 Z117 65)⟩,⟨Z1000,(R (R Z3962 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u23 Z1580 23),(R (R (R Z5379 u60 60) u96 96) u124 124),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2310 45),(R (R Z6594 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z300,(R u128 Z3238 128),Z7760,Z300⟩,⟨Z1125,(R (R Z4682 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1833,(R Z5666 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R (R Z6839 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z512,Z3496,Z512,Z512⟩,⟨Z1266,(R Z5071 u78 78),Z1266,Z1266⟩,⟨Z1991,(R (R Z5793 u60 60) u124 124),Z1991,Z1991⟩,⟨(R Z2676 u124 124),Z7013,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u80 Z752 80),Z3707,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1395,(R Z5181 u78 78),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6134 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u23 Z2805 23),Z7401,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2844,Z7447,(R u65 Z19 65)⟩,⟨Z883,Z3765,Z883,Z883⟩,⟨Z1424,(R (R Z5265 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u43 Z2210 43),Z6330,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z175,(R u43 Z3018 43),Z7621,Z175⟩,⟨Z1025,(R Z4186 u78 78),Z1025,Z1025⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R Z5461 u60 60) u124 124),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u45 Z2333 45),Z6725,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z365 8),Z3322,Z7803,(R u8 Z365 8)⟩,⟨(R u23 Z1156 23),(R Z4912 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1882,(R (R Z5722 u60 60) u124 124),Z1882,Z1882⟩,⟨(R u49 Z2531 49),Z6886,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3561,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1307,(R Z5121 u78 78),Z1307,Z1307⟩,⟨Z2041,(R (R Z5844 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2731,Z7092,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2872,Z7480,(R u1 Z36 1)⟩,⟨Z932,Z3821,Z932,Z932⟩,⟨Z1466,Z5290,Z1466,Z1466⟩,⟨(R u107 Z2232 107),Z6454,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z206 1),(R u109 Z3134 109),Z7661,(R u1 Z206 1)⟩,⟨Z1041,(R (R Z4458 u60 60) u124 124),Z1041,Z1041⟩,⟨Z1755,(R (R Z5507 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6785,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z449 65),Z3395,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u23 Z1203 23),(R (R Z5009 u60 60) u124 124),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1943,(R Z5759 u96 96),Z1943,Z1943⟩,⟨(R u49 Z2588 49),(R (R Z6950 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 Z609 80),Z3614,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1341,(R Z5147 u78 78),Z1341,Z1341⟩,⟨(R u8 Z2059 8),Z5972,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2768,(R (R Z7140 u30 30) u94 94),Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2924 113),(R (R Z7533 u30 30) u94 94),(R u65 Z68 65)⟩,⟨(R Z988 u87 87),Z3875,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1515 u94 94),(R Z5353 u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2251 43),Z6546,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u8 Z262 8),(R u128 Z3185 128),(R (R Z7703 u30 30) u94 94),(R u8 Z262 8)⟩,⟨Z1099,(R (R (R Z4577 u60 60) u96 96) u124 124),Z1099,Z1099⟩,⟨Z1784,(R (R Z5629 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u49 Z2491 49),(R (R Z6809 u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z489,Z3458,Z489,Z489⟩,⟨(R u8 Z1221 8),(R (R Z5051 u60 60) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1976,(R Z5777 u96 96),Z1976,Z1976⟩,⟨Z2651,Z6997,Z2651,Z2651⟩⟩,⟨⟨(R u109 Z664 109),Z3670,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1381,(R Z5166 u78 78),Z1381,Z1381⟩,⟨Z2083,(R (R Z6068 u30 30) u94 94),Z2083,Z2083⟩,⟨Z2784,Z7249,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2978,Z7576,(R u65 Z127 65)⟩,⟨Z1004,(R (R Z4112 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1584,Z5385,Z1584,Z1584⟩,⟨(R u109 Z2315 109),Z6630,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z309 8),(R u128 Z3244 128),(R (R Z7772 u30 30) u94 94),(R u8 Z309 8)⟩,⟨Z1133,(R (R Z4698 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1853,(R Z5671 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2514 113),Z6844,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3510,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1278,(R Z5079 u78 78),Z1278,Z1278⟩,⟨Z1995,Z5807,Z1995,Z1995⟩,⟨(R Z2680 u124 124),Z7025,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z764,Z3713,Z764,Z764⟩,⟨Z1401,(R Z5188 u78 78),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6186,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2815,Z7406,Z2815,Z2815⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2852,(R (R Z7455 u30 30) u94 94),(R u65 Z23 65)⟩,⟨Z906,Z3774,Z906,Z906⟩,⟨Z1434,(R Z5269 u96 96),Z1434,Z1434⟩,⟨(R u43 Z2216 43),Z6354,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z182,(R u107 Z3042 107),(R (R Z7634 u30 30) u94 94),Z182⟩,⟨Z1029,(R (R Z4244 u60 60) u124 124),Z1029,Z1029⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5478 u60 60) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),Z6736,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3327,Z7812,(R (R u8 Z374 8) u16 16)⟩,⟨(R u23 Z1160 23),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1887,(R (R Z5744 u60 60) u124 124),Z1887,Z1887⟩,⟨(R u113 Z2551 113),Z6895,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u80 Z592 80),Z3574,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1315,(R (R Z5128 u78 78) u96 96),Z1315,Z1315⟩,⟨Z2047,(R (R Z5857 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2748,Z7108,Z2748,Z2748⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2876,Z7502,(R u1 Z40 1)⟩,⟨(R u23 Z941 23),Z3829,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1489 u30 30),(R (R Z5300 u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2236 107),Z6462,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u65 Z226 65),(R u109 Z3143 109),Z7665,(R u65 Z226 65)⟩,⟨(R u23 Z1057 23),(R (R Z4502 u60 60) u124 124),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1770,(R (R Z5595 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6793,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z466,Z3417,Z466,Z466⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5014 u96 96),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z1956,(R Z5764 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2604 113),Z6967,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z618,Z3618,Z618,Z618⟩,⟨Z1348,(R (R Z5151 u78 78) u96 96),Z1348,Z1348⟩,⟨(R u8 Z2064 8),Z5992,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2772,Z7146,Z2772,Z2772⟩⟩⟩,⟨⟨⟨Z87,(R u113 Z2937 113),Z7540,Z87⟩,⟨Z992,Z3879,Z992,Z992⟩,⟨Z1572,Z5371,Z1572,Z1572⟩,⟨(R u107 Z2273 107),(R (R Z6570 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z283,(R u128 Z3196 128),(R (R Z7736 u30 30) u94 94),Z283⟩,⟨Z1107,(R Z4586 u96 96),Z1107,Z1107⟩,⟨(R u43 Z1802 43),(R (R Z5647 u60 60) u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2499 49),Z6819,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z501,Z3464,Z501,Z501⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5060 u78 78),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z1982,(R (R (R Z5783 u60 60) u96 96) u124 124),Z1982,Z1982⟩,⟨Z2660,(R (R Z7002 u30 30) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z3677,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1385,(R Z5171 u78 78),Z1385,Z1385⟩,⟨Z2092,Z6078,Z2092,Z2092⟩,⟨(R u23 Z2794 23),(R (R Z7259 u30 30) u94 94),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩⟩,⟨⟨⟨Z141,Z2990,(R (R Z7597 u30 30) u94 94),Z141⟩,⟨Z1008,(R Z4138 u78 78),Z1008,Z1008⟩,⟨Z1588,(R (R Z5394 u60 60) u124 124),Z1588,Z1588⟩,⟨(R u109 Z2321 109),Z6662,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z344,Z3263,(R (R Z7777 u30 30) u94 94),Z344⟩,⟨(R Z1143 u94 94),(R (R Z4712 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1862,(R (R Z5690 u60 60) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2518 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3525,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1284,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1284,Z1284⟩,⟨Z2015,(R (R Z5814 u60 60) u124 124),Z2015,Z2015⟩,⟨(R u49 Z2688 49),(R (R Z7044 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96),Z3724,(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96)⟩,⟨Z1408,(R Z5192 u78 78),Z1408,Z1408⟩,⟨Z2176,Z6210,Z2176,Z2176⟩,⟨Z2821,Z7417,Z2821,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2862 u64 64),(R (R Z7459 u30 30) u94 94),(R u65 Z27 65)⟩,⟨Z921,Z3797,Z921,Z921⟩,⟨Z1442,(R (R (R Z5274 u60 60) u96 96) u124 124),Z1442,Z1442⟩,⟨(R u43 Z2222 43),Z6370,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R Z189 u72 72),Z3105,Z7647,(R Z189 u72 72)⟩,⟨Z1033,(R (R Z4301 u60 60) u124 124),Z1033,Z1033⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5491 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2357 109),Z6745,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3352,Z7830,(R (R u8 Z379 8) u16 16)⟩,⟨(R u23 Z1164 23),(R (R Z4949 u60 60) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 Z1892 45),(R (R Z5750 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2555 113),Z6933,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z599,Z3581,Z599,Z599⟩,⟨Z1322,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1322,Z1322⟩,⟨Z2051,(R (R Z5866 u60 60) u124 124),Z2051,Z2051⟩,⟨Z2755,Z7115,Z2755,Z2755⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z2881 128),Z7507,(R u1 Z44 1)⟩,⟨Z970,Z3842,Z970,Z970⟩,⟨Z1504,(R (R Z5307 u60 60) u124 124),Z1504,Z1504⟩,⟨(R u107 Z2240 107),Z6476,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z233 65),(R u109 Z3151 109),Z7676,(R u65 Z233 65)⟩,⟨(R Z1089 u87 87),(R (R Z4541 u60 60) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1775,(R Z5608 u96 96),Z1775,Z1775⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6797 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z475,Z3433,Z475,Z475⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5023,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z1965,(R Z5769 u96 96),Z1965,Z1965⟩,⟨(R u113 Z2614 113),Z6974,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u45 Z628 45),Z3633,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1355 u94 94),(R (R Z5156 u78 78) u96 96),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u8 Z2068 8),Z6018,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2776,(R (R Z7193 u30 30) u94 94),Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2953,Z7550,(R u1 Z92 1)⟩,⟨Z996,Z3883,Z996,Z996⟩,⟨Z1576,(R Z5375 u96 96),Z1576,Z1576⟩,⟨(R u45 Z2300 45),(R (R Z6582 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z296 u72 72),(R Z3234 u64 64),Z7742,(R Z296 u72 72)⟩,⟨(R Z1116 u30 30),(R (R Z4639 u60 60) u124 124),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u107 Z1819 107),(R (R Z5660 u60 60) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2506 113),Z6824,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3489,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1254,(R Z5066 u78 78),Z1254,Z1254⟩,⟨Z1987,(R (R (R Z5787 u60 60) u96 96) u124 124),Z1987,Z1987⟩,⟨Z2667,(R (R Z7006 u30 30) u94 94),Z2667,Z2667⟩⟩,⟨⟨(R Z746 u16 16),Z3684,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1390,(R Z5176 u78 78),Z1390,Z1390⟩,⟨(R Z2100 u72 72),Z6094,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2801,Z7281,Z2801,Z2801⟩⟩⟩,⟨⟨⟨Z151,(R Z2994 u124 124),(R (R Z7601 u30 30) u94 94),Z151⟩,⟨Z1017,(R Z4166 u78 78),Z1017,Z1017⟩,⟨(R u23 Z1592 23),(R (R Z5409 u60 60) u124 124),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2325 109),Z6678,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R u128 Z3304 128),(R (R Z7784 u30 30) u94 94),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1147 u94 94),(R (R Z4724 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1870,(R (R Z5705 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u49 Z2523 49),(R (R Z6854 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3540,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1292,(R Z5095 u78 78),Z1292,Z1292⟩,⟨Z2021,(R (R Z5825 u60 60) u124 124),Z2021,Z2021⟩,⟨(R u113 Z2712 113),Z7069,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3756,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1412,Z5236,Z1412,Z1412⟩,⟨Z2198,Z6226,Z2198,Z2198⟩,⟨(R Z2835 u87 87),Z7426,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2840,Z7438,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3762,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1418,(R (R Z5255 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2204,(R (R Z6314 u30 30) u94 94),Z2204,Z2204⟩⟩,⟨⟨(R u8 Z160 8),Z2999,Z7616,(R u8 Z160 8)⟩,⟨Z1022,(R (R (R Z4178 u60 60) u78 78) u124 124),Z1022,Z1022⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5451 u60 60) u124 124),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u45 Z2330 45),Z6719,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z359 8),(R u128 (R (R Z3316 u96 96) u124 124) 128),(R (R Z7792 u30 30) u94 94),(R u8 Z359 8)⟩,⟨(R u23 Z1153 23),(R Z4905 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1878,(R Z5712 u96 96),Z1878,Z1878⟩,⟨(R u49 Z2528 49),Z6869,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z565,Z3557,Z565,Z565⟩,⟨Z1304,(R Z5115 u78 78),Z1304,Z1304⟩,⟨Z2034,(R (R Z5835 u60 60) u124 124),Z2034,Z2034⟩,⟨(R u113 Z2720 113),(R (R Z7086 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z2868 128),Z7475,(R u65 Z32 65)⟩,⟨Z927,Z3816,Z927,Z927⟩,⟨(R (R Z1462 u96 96) u124 124),Z5284,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u107 Z2228 107),(R (R Z6414 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u1 Z195 1),(R u45 Z3121 45),(R (R Z7656 u30 30) u94 94),(R u1 Z195 1)⟩,⟨Z1038,(R (R Z4360 u60 60) u124 124),Z1038,Z1038⟩,⟨Z1731,(R (R Z5503 u60 60) u124 124),Z1731,Z1731⟩,⟨(R Z2381 u78 78),Z6782,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z437 65),Z3392,Z7840,(R u65 Z437 65)⟩,⟨(R u23 Z1172 23),(R (R Z4999 u60 60) u124 124),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u109 Z1930 109),(R Z5756 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2575,Z6942,Z2575,Z2575⟩⟩,⟨⟨Z606,Z3591,Z606,Z606⟩,⟨Z1335,(R Z5142 u78 78),Z1335,Z1335⟩,⟨(R u8 Z2056 8),Z5953,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2760,Z7133,Z2760,Z2760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2889,Z7526,(R u65 Z65 65)⟩,⟨(R Z984 u87 87),Z3868,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1510,(R (R Z5324 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u43 Z2246 43),Z6518,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z3181 u30 30) u64 64),(R (R Z7700 u30 30) u94 94),(R u8 Z249 8)⟩,⟨Z1095,(R Z4570 u96 96),Z1095,Z1095⟩,⟨Z1780,(R Z5615 u96 96),Z1780,Z1780⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6803,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z481,Z3454,Z481,Z481⟩,⟨(R u8 Z1218 8),Z5045,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1970,(R Z5774 u96 96),Z1970,Z1970⟩,⟨Z2640,Z6993,Z2640,Z2640⟩⟩,⟨⟨(R u109 Z659 109),Z3654,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1360,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1360,Z1360⟩,⟨Z2078,Z6062,Z2078,Z2078⟩,⟨Z2781,Z7236,Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z2968 u60 60),(R (R Z7569 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z1001,(R (R Z4109 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u23 Z1581 23),(R Z5380 u96 96),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2311 45),Z6606,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u8 Z304 8),(R u128 Z3239 128),Z7763,(R u8 Z304 8)⟩,⟨Z1127,(R (R Z4683 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1837,(R Z5667 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2511 113),Z6840,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3498,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1267,(R Z5072 u78 78),Z1267,Z1267⟩,⟨Z1992,Z5798,Z1992,Z1992⟩,⟨Z2677,Z7016,Z2677,Z2677⟩⟩,⟨⟨(R u80 Z753 80),Z3708,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1397,(R Z5182 u78 78),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6146,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u23 Z2806 23),(R (R Z7402 u30 30) u94 94),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2846,Z7448,(R u65 Z20 65)⟩,⟨Z894,Z3767,Z894,Z894⟩,⟨Z1425,Z5266,Z1425,Z1425⟩,⟨(R u43 Z2212 43),Z6332,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z176,(R u43 Z3019 43),Z7628,Z176⟩,⟨Z1026,(R (R Z4241 u60 60) u124 124),Z1026,Z1026⟩,⟨Z1630,(R (R (R Z5470 u60 60) u96 96) u124 124),Z1630,Z1630⟩,⟨(R u45 Z2334 45),Z6729,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3324,Z7804,(R u8 Z366 8)⟩,⟨(R u23 Z1157 23),(R Z4913 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1884,(R (R Z5729 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u49 Z2532 49),Z6889,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z588 u16 16),Z3564,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1309,(R Z5122 u78 78),Z1309,Z1309⟩,⟨Z2043,(R (R Z5850 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2734,(R (R Z7098 u30 30) u94 94),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2873,Z7483,(R u1 Z37 1)⟩,⟨Z933,Z3823,Z933,Z933⟩,⟨Z1477,Z5291,Z1477,Z1477⟩,⟨(R u107 Z2233 107),Z6456,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u1 Z213 1),(R u109 Z3137 109),Z7662,(R u1 Z213 1)⟩,⟨Z1042,(R (R Z4459 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1756,Z5587,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6788,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z455,Z3397,Z455,Z455⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5010,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨Z1946,(R Z5760 u96 96),Z1946,Z1946⟩,⟨(R u49 Z2591 49),Z6957,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u80 Z610 80),Z3615,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1342,(R (R Z5148 u78 78) u96 96),Z1342,Z1342⟩,⟨Z2060,Z5976,Z2060,Z2060⟩,⟨Z2769,(R (R Z7141 u30 30) u94 94),Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2928 113),(R (R Z7534 u30 30) u94 94),(R u65 Z69 65)⟩,⟨Z989,Z3876,Z989,Z989⟩,⟨(R Z1516 u94 94),(R (R Z5360 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2269 107),Z6552,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u8 Z263 8),(R u128 Z3186 128),(R (R Z7733 u30 30) u94 94),(R u8 Z263 8)⟩,⟨Z1101,(R (R (R Z4578 u60 60) u96 96) u124 124),Z1101,Z1101⟩,⟨(R u43 Z1789 43),(R (R Z5635 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2492 49),Z6810,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z495,Z3460,Z495,Z495⟩,⟨Z1240,(R (R Z5054 u60 60) u124 124),Z1240,Z1240⟩,⟨Z1979,(R Z5779 u96 96),Z1979,Z1979⟩,⟨(R Z2652 u60 60),Z6998,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z665 u78 78),Z3671,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1382,(R Z5168 u78 78),Z1382,Z1382⟩,⟨Z2086,Z6073,Z2086,Z2086⟩,⟨Z2785,Z7251,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2979,(R (R Z7588 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z1005,(R Z4122 u78 78),Z1005,Z1005⟩,⟨Z1585,Z5391,Z1585,Z1585⟩,⟨(R u109 Z2316 109),Z6638,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R u128 Z3246 128),(R (R Z7773 u30 30) u94 94),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1134,(R (R Z4699 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1856,Z5672,Z1856,Z1856⟩,⟨(R u113 Z2515 113),Z6845,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3517,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1279,(R Z5080 u78 78),Z1279,Z1279⟩,⟨Z1996,(R (R Z5808 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2681,Z7029,Z2681,Z2681⟩⟩,⟨⟨Z767,Z3715,Z767,Z767⟩,⟨Z1403,(R Z5189 u78 78),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6194,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2816,Z7408,Z2816,Z2816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2853,(R (R Z7456 u30 30) u94 94),(R u65 Z24 65)⟩,⟨Z907,Z3793,Z907,Z907⟩,⟨(R Z1436 u60 60),(R Z5270 u96 96),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2217 43),Z6356,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z183,(R u107 Z3044 107),(R (R Z7643 u30 30) u94 94),Z183⟩,⟨Z1030,(R Z4274 u96 96),Z1030,Z1030⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5485 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2338 45),(R (R Z6739 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3328,Z7815,(R (R u8 Z375 8) u16 16)⟩,⟨(R u23 Z1161 23),Z4926,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1888,Z5745,Z1888,Z1888⟩,⟨(R u113 Z2552 113),Z6898,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z593,Z3575,Z593,Z593⟩,⟨Z1316,(R Z5129 u78 78),Z1316,Z1316⟩,⟨Z2048,(R (R Z5860 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2749,(R (R Z7109 u30 30) u94 94),Z2749,Z2749⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z2877 128),(R (R Z7503 u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R u23 Z953 23),Z3830,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z1490 u30 30),Z5301,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2237 107),Z6470,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u65 Z227 65),(R u109 Z3145 109),Z7667,(R u65 Z227 65)⟩,⟨Z1067,(R (R Z4503 u60 60) u124 124),Z1067,Z1067⟩,⟨Z1771,(R Z5598 u96 96),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6794,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z470,Z3418,Z470,Z470⟩,⟨(R u23 Z1208 23),(R Z5015 u96 96),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z1959,(R (R (R Z5765 u60 60) u96 96) u124 124),Z1959,Z1959⟩,⟨(R u113 Z2605 113),Z6969,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3619,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1349,(R (R Z5153 u78 78) u96 96),Z1349,Z1349⟩,⟨(R u8 Z2065 8),(R (R Z5994 u30 30) u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2773,Z7149,Z2773,Z2773⟩⟩⟩,⟨⟨⟨Z88,Z2942,Z7541,Z88⟩,⟨Z993,Z3880,Z993,Z993⟩,⟨Z1573,Z5372,Z1573,Z1573⟩,⟨(R u107 Z2275 107),(R (R Z6572 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z292,(R Z3209 u94 94),(R (R Z7737 u30 30) u94 94),Z292⟩,⟨Z1108,(R (R Z4612 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u43 Z1804 43),(R (R Z5650 u60 60) u124 124),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2500 49),(R (R Z6820 u30 30) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z505,Z3465,Z505,Z505⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R Z5063 u78 78) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z1984,(R Z5784 u96 96),Z1984,Z1984⟩,⟨Z2661,(R (R Z7003 u30 30) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z3679,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1387,(R Z5172 u78 78),Z1387,Z1387⟩,⟨(R Z2097 u72 72),Z6082,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2795,(R (R Z7261 u30 30) u94 94),Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z2991,(R (R Z7598 u30 30) u94 94),(R u8 Z146 8)⟩,⟨Z1009,(R Z4139 u78 78),Z1009,Z1009⟩,⟨(R u23 Z1589 23),(R (R Z5400 u60 60) u124 124),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2322 109),Z6664,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R u128 Z3292 128),(R (R Z7778 u30 30) u94 94),(R (R Z347 u72 72) u87 87)⟩,⟨Z1144,(R (R Z4721 u60 60) u124 124),Z1144,Z1144⟩,⟨Z1863,(R (R Z5695 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2519 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3528,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1286,(R Z5086 u78 78),Z1286,Z1286⟩,⟨Z2017,(R (R Z5815 u60 60) u124 124),Z2017,Z2017⟩,⟨(R u49 Z2693 49),Z7047,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u96 96),Z3733,(R (R u80 (R Z826 u78 78) 80) u96 96),(R (R u80 (R Z826 u78 78) 80) u96 96)⟩,⟨Z1409,(R (R Z5205 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2177,Z6214,Z2177,Z2177⟩,⟨Z2827,Z7419,Z2827,Z2827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z2864 u64 64),Z7463,(R u65 Z28 65)⟩,⟨Z922,Z3800,Z922,Z922⟩,⟨Z1447,(R Z5275 u96 96),Z1447,Z1447⟩,⟨(R u43 Z2223 43),Z6380,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R Z190 u72 72),(R u45 Z3108 45),(R (R Z7652 u30 30) u94 94),(R Z190 u72 72)⟩,⟨Z1034,(R (R Z4303 u60 60) u124 124),Z1034,Z1034⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5493,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2358 109),(R (R Z6755 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z406,Z3353,Z7833,Z406⟩,⟨(R u23 Z1166 23),Z4950,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1913,(R (R Z5751 u60 60) u124 124),Z1913,Z1913⟩,⟨(R u113 Z2556 113),Z6934,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u80 Z602 80),Z3582,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1323,(R Z5136 u78 78),Z1323,Z1323⟩,⟨Z2052,(R (R Z5867 u60 60) u124 124),Z2052,Z2052⟩,⟨Z2756,Z7116,Z2756,Z2756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z2883 128),Z7508,(R u1 Z45 1)⟩,⟨Z971,Z3848,Z971,Z971⟩,⟨Z1505,Z5308,Z1505,Z1505⟩,⟨(R u107 Z2241 107),Z6478,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3153,Z7685,(R u65 Z237 65)⟩,⟨(R Z1090 u87 87),(R (R Z4542 u60 60) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1776,(R Z5609 u96 96),Z1776,Z1776⟩,⟨(R (R Z2459 u16 16) u64 64),Z6798,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z476,Z3434,Z476,Z476⟩,⟨Z1212,(R (R Z5026 u60 60) u124 124),Z1212,Z1212⟩,⟨Z1966,(R Z5770 u96 96),Z1966,Z1966⟩,⟨(R u113 Z2616 113),Z6976,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3635,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1356 u94 94),(R Z5157 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u8 Z2069 8),Z6030,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2777,(R (R Z7206 u30 30) u94 94),Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2963,Z7552,(R u1 Z100 1)⟩,⟨Z997,Z3884,Z997,Z997⟩,⟨(R u23 Z1577 23),(R Z5376 u96 96),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2301 45),(R (R Z6586 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z3235 u64 64),Z7754,(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1119 u30 30),(R (R Z4640 u60 60) u124 124),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u107 Z1827 107),Z5662,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2507 113),Z6826,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z509,Z3491,Z509,Z509⟩,⟨Z1255,(R Z5067 u78 78),Z1255,Z1255⟩,⟨Z1988,Z5789,Z1988,Z1988⟩,⟨Z2670,(R (R Z7007 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z747 u16 16),Z3686,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1391,(R Z5177 u78 78),Z1391,Z1391⟩,⟨(R Z2101 u72 72),Z6102,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u23 Z2802 23),Z7398,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z2995 u124 124),(R (R Z7602 u30 30) u94 94),(R u8 Z152 8)⟩,⟨Z1018,(R Z4168 u78 78),Z1018,Z1018⟩,⟨Z1610,(R (R Z5412 u60 60) u124 124),Z1610,Z1610⟩,⟨(R u109 Z2326 109),Z6682,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R u128 (R (R Z3312 u96 96) u124 124) 128),(R (R Z7785 u30 30) u94 94),(R (R Z351 u72 72) u87 87)⟩,⟨(R u23 Z1149 23),(R (R Z4725 u60 60) u124 124),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1874,(R (R Z5706 u60 60) u124 124),Z1874,Z1874⟩,⟨(R u49 Z2524 49),Z6856,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3542,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1293,(R Z5096 u78 78),Z1293,Z1293⟩,⟨Z2022,Z5828,Z2022,Z2022⟩,⟨(R u113 Z2713 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3758,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1413,(R Z5237 u96 96),Z1413,Z1413⟩,⟨Z2200,Z6296,Z2200,Z2200⟩,⟨(R Z2836 u87 87),Z7428,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z2841,Z7440,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3763,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1419,Z5257,Z1419,Z1419⟩,⟨Z2205,(R (R Z6316 u30 30) u94 94),Z2205,Z2205⟩⟩,⟨⟨Z161,(R u43 Z3011 43),Z7619,Z161⟩,⟨Z1023,(R (R (R Z4179 u60 60) u78 78) u124 124),Z1023,Z1023⟩,⟨(R (R Z1620 u87 87) u96 96),Z5453,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u45 Z2331 45),Z6721,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z360 8),Z3317,Z7797,(R u8 Z360 8)⟩,⟨(R u23 Z1154 23),(R Z4908 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1879,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1879,Z1879⟩,⟨(R u49 Z2529 49),Z6871,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z579,Z3559,Z579,Z579⟩,⟨Z1305,(R Z5116 u78 78),Z1305,Z1305⟩,⟨Z2035,(R (R Z5836 u60 60) u124 124),Z2035,Z2035⟩,⟨(R u113 Z2725 113),Z7089,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2869,Z7476,(R u65 Z34 65)⟩,⟨Z930,Z3817,Z930,Z930⟩,⟨(R (R Z1464 u96 96) u124 124),Z5288,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u107 Z2229 107),(R (R Z6416 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u1 Z200 1),(R u45 Z3124 45),(R (R Z7657 u30 30) u94 94),(R u1 Z200 1)⟩,⟨Z1039,(R Z4430 u96 96),Z1039,Z1039⟩,⟨Z1742,Z5505,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6783,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3393,Z7849,(R u65 Z440 65)⟩,⟨(R u23 Z1173 23),Z5000,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 Z1931 109),(R Z5757 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2576 49),Z6947,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z607,Z3595,Z607,Z607⟩,⟨Z1336,(R Z5143 u78 78),Z1336,Z1336⟩,⟨Z2057,Z5958,Z2057,Z2057⟩,⟨Z2763,(R (R Z7137 u30 30) u94 94),Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2902 49),Z7528,(R u65 Z66 65)⟩,⟨(R Z985 u87 87),Z3873,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1513 u94 94),(R (R Z5349 u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2247 43),(R (R Z6534 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z3182 u30 30) u64 64),(R (R Z7701 u30 30) u94 94),(R u8 Z258 8)⟩,⟨Z1096,(R Z4574 u96 96),Z1096,Z1096⟩,⟨Z1781,(R Z5616 u96 96),Z1781,Z1781⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6806,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z483,Z3455,Z483,Z483⟩,⟨Z1219,(R (R Z5048 u60 60) u124 124),Z1219,Z1219⟩,⟨Z1973,(R Z5775 u96 96),Z1973,Z1973⟩,⟨Z2647,Z6995,Z2647,Z2647⟩⟩,⟨⟨(R u109 Z660 109),Z3661,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1362,(R Z5163 u78 78),Z1362,Z1362⟩,⟨Z2080,(R (R Z6065 u30 30) u94 94),Z2080,Z2080⟩,⟨Z2782,(R (R Z7239 u30 30) u94 94),Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2970 u60 60),Z7572,(R u65 Z125 65)⟩,⟨Z1002,(R (R Z4110 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1582,(R Z5381 u96 96),Z1582,Z1582⟩,⟨(R u45 Z2312 45),Z6614,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u8 Z307 8),(R u128 Z3241 128),(R (R Z7770 u30 30) u94 94),(R u8 Z307 8)⟩,⟨Z1128,(R (R Z4684 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1849,(R (R (R Z5669 u60 60) u96 96) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z6842,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3500,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1275,(R Z5075 u78 78),Z1275,Z1275⟩,⟨Z1993,(R (R Z5799 u60 60) u124 124),Z1993,Z1993⟩,⟨(R Z2678 u124 124),Z7023,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),Z3710,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1399,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6174,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u23 Z2807 23),Z7403,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2847,Z7449,(R u65 Z21 65)⟩,⟨Z904,Z3769,Z904,Z904⟩,⟨Z1427,Z5267,Z1427,Z1427⟩,⟨(R u43 Z2213 43),Z6334,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z177,(R u107 Z3037 107),Z7630,Z177⟩,⟨Z1027,(R (R Z4242 u60 60) u124 124),Z1027,Z1027⟩,⟨(R (R Z1646 u16 16) u30 30),Z5474,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2335 45),Z6733,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z369 8),Z3325,Z7805,(R u8 Z369 8)⟩,⟨(R u23 Z1158 23),(R Z4914 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1885,(R (R Z5735 u60 60) u124 124),Z1885,Z1885⟩,⟨(R u113 Z2549 113),Z6891,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3566,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1310,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1310,Z1310⟩,⟨Z2044,(R (R Z5851 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2736,Z7101,Z2736,Z2736⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z2874 128),Z7491,(R u1 Z38 1)⟩,⟨Z934,Z3826,Z934,Z934⟩,⟨(R Z1487 u30 30),(R (R Z5295 u60 60) u124 124),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2234 107),(R (R Z6458 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z221 65),(R u109 Z3139 109),Z7663,(R u65 Z221 65)⟩,⟨(R u23 Z1044 23),(R (R Z4460 u60 60) u124 124),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1768,(R Z5588 u96 96),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6789,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z459,Z3399,Z459,Z459⟩,⟨(R u23 Z1205 23),(R Z5012 u96 96),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z1953,(R Z5761 u96 96),Z1953,Z1953⟩,⟨(R u113 Z2602 113),Z6959,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z611,Z3616,Z611,Z611⟩,⟨Z1343,(R (R Z5149 u78 78) u96 96),Z1343,Z1343⟩,⟨(R u8 Z2062 8),Z5982,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2770,(R (R Z7142 u30 30) u94 94),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2930 113),(R (R Z7535 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z990,Z3877,Z990,Z990⟩,⟨(R Z1517 u94 94),Z5362,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2270 107),Z6554,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z267,Z3189,(R (R Z7734 u30 30) u94 94),Z267⟩,⟨Z1102,(R (R (R Z4579 u60 60) u96 96) u124 124),Z1102,Z1102⟩,⟨(R u43 Z1792 43),(R (R Z5640 u60 60) u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2495 49),Z6815,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z499,Z3462,Z499,Z499⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R Z5055 u60 60) u124 124),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨Z1980,(R (R (R Z5780 u60 60) u96 96) u124 124),Z1980,Z1980⟩,⟨(R Z2653 u60 60),Z6999,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z3672,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1383,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1383,Z1383⟩,⟨Z2087,Z6074,Z2087,Z2087⟩,⟨Z2786,Z7255,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2982,Z7591,(R u65 Z130 65)⟩,⟨Z1006,(R Z4126 u78 78),Z1006,Z1006⟩,⟨(R u23 Z1586 23),Z5392,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2317 109),Z6654,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3252,(R (R Z7774 u30 30) u94 94),(R u23 Z320 23)⟩,⟨Z1140,(R (R Z4700 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1858,(R (R Z5677 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R (R Z6848 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3521,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1281,(R Z5082 u78 78),Z1281,Z1281⟩,⟨Z2002,(R (R Z5811 u60 60) u124 124),Z2002,Z2002⟩,⟨(R u49 Z2682 49),Z7034,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z776,Z3716,Z776,Z776⟩,⟨Z1404,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1404,Z1404⟩,⟨Z2155,(R (R Z6198 u30 30) u94 94),Z2155,Z2155⟩,⟨Z2818,Z7411,Z2818,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2856,(R (R Z7457 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z908,Z3794,Z908,Z908⟩,⟨(R Z1437 u60 60),(R Z5271 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2218 43),Z6364,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z187,(R u107 Z3045 107),Z7644,Z187⟩,⟨Z1031,(R Z4276 u96 96),Z1031,Z1031⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5487,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2339 45),Z6742,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3337,Z7819,(R (R u8 Z377 8) u16 16)⟩,⟨(R u23 Z1162 23),(R (R Z4934 u60 60) u124 124),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1889,Z5746,Z1889,Z1889⟩,⟨(R u113 Z2553 113),(R (R Z6908 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u80 Z596 80),Z3578,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1317,(R Z5130 u78 78),Z1317,Z1317⟩,⟨Z2049,(R (R Z5861 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2750,Z7111,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2878,Z7504,(R u1 Z42 1)⟩,⟨(R u23 Z954 23),Z3831,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R Z1491 u30 30),Z5302,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2238 107),Z6472,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z231 65),(R u109 Z3147 109),Z7673,(R u65 Z231 65)⟩,⟨Z1076,(R (R Z4504 u60 60) u124 124),Z1076,Z1076⟩,⟨Z1772,Z5604,Z1772,Z1772⟩,⟨Z2435,Z6795,Z2435,Z2435⟩⟩,⟨⟨Z471,Z3420,Z471,Z471⟩,⟨(R u23 (R u8 Z1209 8) 23),(R (R (R Z5018 u60 60) u96 96) u124 124),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z1962,(R Z5766 u96 96),Z1962,Z1962⟩,⟨(R u113 Z2612 113),Z6972,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u45 Z625 45),Z3620,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1353,(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124),Z1353,Z1353⟩,⟨Z2066,Z5998,Z2066,Z2066⟩,⟨Z2774,Z7159,Z2774,Z2774⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2946,Z7543,(R u1 Z89 1)⟩,⟨Z994,Z3881,Z994,Z994⟩,⟨(R u23 Z1574 23),(R Z5373 u96 96),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u107 Z2277 107),(R (R Z6574 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3211,(R (R Z7738 u30 30) u94 94),(R (R Z294 u72 72) u78 78)⟩,⟨Z1111,(R (R Z4637 u60 60) u124 124),Z1111,Z1111⟩,⟨(R u107 Z1815 107),(R (R Z5651 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2502 49),Z6821,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3467,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R Z5064 u78 78),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z1985,(R Z5785 u96 96),Z1985,Z1985⟩,⟨Z2664,(R (R Z7004 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z3680,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1388,(R Z5173 u78 78),Z1388,Z1388⟩,⟨(R Z2098 u72 72),Z6085,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u23 Z2796 23),(R (R Z7263 u30 30) u94 94),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z2992,(R (R Z7599 u30 30) u94 94),(R u8 Z147 8)⟩,⟨Z1010,(R (R Z4150 u78 78) u96 96),Z1010,Z1010⟩,⟨(R u23 Z1590 23),(R (R Z5405 u60 60) u124 124),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2323 109),Z6666,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z348 u72 72),(R u128 Z3293 128),(R (R Z7782 u30 30) u94 94),(R Z348 u72 72)⟩,⟨(R Z1145 u94 94),(R (R Z4722 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1866,(R (R Z5699 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2521 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3531,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1287,(R Z5093 u78 78),Z1287,Z1287⟩,⟨Z2018,Z5819,Z2018,Z2018⟩,⟨(R u49 Z2694 49),Z7051,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z3735,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1410,Z5206,Z1410,Z1410⟩,⟨Z2178,Z6218,Z2178,Z2178⟩,⟨Z2830,Z7424,Z2830,Z2830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z2865 u64 64),Z7465,(R u65 Z29 65)⟩,⟨Z923,Z3810,Z923,Z923⟩,⟨Z1453,(R Z5276 u96 96),Z1453,Z1453⟩,⟨(R u43 Z2224 43),Z6382,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R Z192 u72 72),(R u45 Z3113 45),(R (R Z7653 u30 30) u94 94),(R Z192 u72 72)⟩,⟨Z1035,Z4312,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5495,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),Z6762,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3357,Z7834,(R u1 Z414 1)⟩,⟨(R u23 Z1167 23),(R (R Z4963 u60 60) u124 124),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 Z1918 109),(R Z5753 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2557 113),Z6936,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u80 Z603 80),Z3585,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1327,(R Z5137 u78 78),Z1327,Z1327⟩,⟨(R u8 Z2053 8),(R (R Z5869 u60 60) u124 124),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2757,(R (R Z7119 u30 30) u94 94),Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z2884 128),(R (R Z7513 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z972,Z3854,Z972,Z972⟩,⟨Z1506,(R (R Z5310 u60 60) u124 124),Z1506,Z1506⟩,⟨Z2242,Z6482,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z239 65),Z3158,(R (R Z7688 u30 30) u94 94),(R u65 Z239 65)⟩,⟨(R Z1091 u87 87),(R (R Z4543 u60 60) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1777,(R Z5610 u96 96),Z1777,Z1777⟩,⟨(R (R Z2460 u16 16) u64 64),Z6800,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z477,Z3436,Z477,Z477⟩,⟨(R u8 Z1213 8),(R (R Z5033 u60 60) u124 124),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1967,(R (R (R Z5771 u60 60) u96 96) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2617 113),Z6978,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u45 Z633 45),Z3637,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1357,(R Z5159 u78 78),Z1357,Z1357⟩,⟨Z2070,Z6034,Z2070,Z2070⟩,⟨Z2778,(R (R Z7218 u30 30) u94 94),Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2964,Z7554,(R u65 Z115 65)⟩,⟨Z998,Z3885,Z998,Z998⟩,⟨Z1578,(R Z5377 u96 96),Z1578,Z1578⟩,⟨(R u45 Z2307 45),(R (R Z6588 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3236 u64 64),Z7756,(R Z298 u78 78)⟩,⟨Z1122,(R (R Z4664 u60 60) u124 124),Z1122,Z1122⟩,⟨(R u107 Z1828 107),(R Z5663 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2508 113),(R (R Z6830 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3493,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1260,(R Z5069 u78 78),Z1260,Z1260⟩,⟨Z1989,Z5791,Z1989,Z1989⟩,⟨Z2673,Z7010,Z2673,Z2673⟩⟩,⟨⟨(R Z748 u16 16),Z3688,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1393,(R Z5179 u78 78),Z1393,Z1393⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6110,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u23 Z2803 23),Z7399,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z2996 u124 124),(R (R Z7603 u30 30) u94 94),(R u8 Z154 8)⟩,⟨Z1019,(R Z4170 u78 78),Z1019,Z1019⟩,⟨Z1611,(R (R Z5415 u60 60) u124 124),Z1611,Z1611⟩,⟨(R u109 Z2327 109),Z6690,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u8 Z354 8),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R (R Z7787 u30 30) u94 94),(R u8 Z354 8)⟩,⟨(R u23 Z1150 23),(R (R Z4726 u60 60) u124 124),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1875,(R Z5708 u96 96),Z1875,Z1875⟩,⟨(R u49 Z2525 49),Z6857,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3543,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1299,(R Z5097 u78 78),Z1299,Z1299⟩,⟨Z2026,(R (R Z5829 u60 60) u124 124),Z2026,Z2026⟩,⟨(R u113 Z2714 113),Z7076,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3759,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1414,(R (R Z5244 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2201,Z6304,Z2201,Z2201⟩,⟨(R Z2837 u87 87),Z7429,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41578 ok41578)
