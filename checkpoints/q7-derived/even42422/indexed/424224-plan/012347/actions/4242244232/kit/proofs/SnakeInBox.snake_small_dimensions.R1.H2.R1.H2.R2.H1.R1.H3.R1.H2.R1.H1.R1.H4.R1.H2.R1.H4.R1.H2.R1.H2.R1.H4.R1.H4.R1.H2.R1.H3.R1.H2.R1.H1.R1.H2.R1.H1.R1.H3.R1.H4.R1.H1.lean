import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29870 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213321) (lf 3589) (lf 3589)) (node (lf 30241272465) (lf 7895063669542936) (lf 30241272465) (lf 30241272465)) (node (lf 8740170285) (lf 34145369166) (lf 8740170285) (lf 8740170285)) (node (lf 52803) (lf 12941583743014) (lf 52803) (lf 52803))) (node (node (lf 4757210232804084740) (lf 13420736819216) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14376785419) (lf 11566095290398) (lf 14376785419) (lf 14376785419)) (node (lf 60661447) (lf 29979918396) (lf 60661447) (lf 60661447)) (node (lf 65919723) (lf 8597928898754602) (lf 65919723) (lf 65919723))) (node (node (lf 41755279) (lf 26220199990) (lf 41755279) (lf 41755279)) (node (lf 6588486161) (lf 7895065817026600) (lf 6588486161) (lf 6588486161)) (node (lf 28105872017) (lf 16247776925758) (lf 28105872017) (lf 28105872017)) (lf 17075373451444)) (node (node (lf 14592728181380) (lf 12388853114896) (lf 14592728181380) (lf 14592728181380)) (node (lf 31223347) (lf 34139077686) (lf 31223347) (lf 31223347)) (node (lf 56994505) (lf 8315212942824460) (lf 56994505) (lf 56994505)) (lf 215313))) (node (node (node (lf 99975) (lf 212309) (lf 99975) (lf 99975)) (node (lf 5263726381306497570) (lf 12529507520540) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 17062723127) (lf 14522662278152) (lf 17062723127) (lf 17062723127)) (node (lf 8530729332999330) (lf 7329778860313636) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 7048438653193348) (lf 21917374488) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14642600491) (lf 25005945886) (lf 14642600491) (lf 14642600491)) (node (lf 52791945) (lf 15352403632164) (lf 52791945) (lf 52791945)) (node (lf 122479) (lf 16799258171440) (lf 122479) (lf 122479))) (node (node (lf 10876099081) (lf 30115938368) (lf 10876099081) (lf 10876099081)) (node (lf 25146780339) (lf 24204306476) (lf 25146780339) (lf 25146780339)) (node (lf 108179) (lf 7328538151626760) (lf 108179) (lf 108179)) (lf 65400565)) (node (node (lf 3361483273) (lf 17061789079568) (lf 3361483273) (lf 3361483273)) (node (lf 31747637) (lf 30113579066) (lf 31747637) (lf 31747637)) (node (lf 114397) (lf 7331837223405580) (lf 114397) (lf 114397)) (lf 215327))) (node (node (node (lf 18098693) (lf 220075) (lf 18098693) (lf 18098693)) (node (lf 8034429470852228) (lf 12806265531420) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 17480431529118) (lf 15349712975884) (lf 17480431529118) (lf 17480431529118)) (node (lf 64342693) (lf 6909078220601380) (lf 64342693) (lf 64342693))) (node (node (lf 53288587) (lf 28496930844) (lf 53288587) (lf 53288587)) (node (lf 14645746189) (lf 27690310686) (lf 14645746189) (lf 14645746189)) (node (lf 14649952781) (lf 14525087119402) (lf 14649952781) (lf 14649952781)) (node (lf 66969323) (lf 7331843934292030) (lf 66969323) (lf 66969323))) (node (node (lf 28093784713) (lf 55617571) (lf 28093784713) (lf 28093784713)) (node (lf 13919765) (lf 14592710311988) (lf 13919765) (lf 13919765)) (node (lf 45639) (lf 12937530990600) (lf 45639) (lf 45639)) (lf 34290392767)) (node (node (lf 8141339) (lf 21246262296) (lf 8141339) (lf 8141339)) (node (lf 31740441) (lf 17070110579776) (lf 31740441) (lf 31740441)) (node (lf 25475669) (lf 11289871009812) (lf 25475669) (lf 25475669)) (lf 203051))) (node (node (node (lf 10231303) (lf 209263) (lf 10231303) (lf 10231303)) (node (lf 6587436581) (lf 32796) (lf 6587436581) (lf 6587436581)) (node (lf 11428729413) (lf 14522665423892) (lf 11428729413) (lf 11428729413)) (node (lf 65392297) (lf 6626916315456550) (lf 65392297) (lf 65392297))) (node (node (lf 19364385924) (lf 51199006) (lf 19364385924) (lf 19364385924)) (node (lf 16243074877580) (lf 7893828866436136) (lf 16243074877580) (lf 16243074877580)) (node (lf 8389164252630158) (lf 28371355696) (lf 8389164252630158) (lf 8389164252630158)) (lf 13096848487663668)) (node (node (lf 4973805503337735172) (lf 11564209944592) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32932981427) (lf 24447582262) (lf 32932981427) (lf 32932981427)) (node (lf 114327) (lf 6624438924614668) (lf 114327) (lf 114327)) (lf 205711)) (node (node (lf 81439) (lf 24199063576) (lf 81439) (lf 81439)) (node (lf 33738290867) (lf 28506630216) (lf 33738290867) (lf 33738290867)) (node (lf 115297) (lf 6626913899537428) (lf 115297) (lf 115297)) (lf 205113)))) (node (node (node (node (lf 9735) (lf 212301) (lf 9735) (lf 9735)) (node (lf 15414813339792) (lf 39884824) (lf 15414813339792) (lf 15414813339792)) (node (lf 5694805928496355356) (lf 8953901428043860) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 120549) (lf 31717382192) (lf 120549) (lf 120549))) (node (node (lf 4758337233298133508) (lf 12388846814736) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 5372024290913567754) (lf 24200636446) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 9816541705) (lf 32002359406) (lf 9816541705) (lf 9816541705)) (node (lf 62772939) (lf 13081949796400) (lf 62772939) (lf 62772939))) (node (node (lf 41754247) (lf 15417633194038) (lf 41754247) (lf 41754247)) (node (lf 20899323729960) (lf 17477328738344) (lf 20899323729960) (lf 20899323729960)) (node (lf 59089609) (lf 16797534316612) (lf 59089609) (lf 59089609)) (lf 33353271)) (node (node (lf 14430743) (lf 8949356815739920) (lf 14430743) (lf 14430743)) (node (lf 25683650215) (lf 17067426218042) (lf 25683650215) (lf 25683650215)) (node (lf 65389273) (lf 14312462639116) (lf 65389273) (lf 65389273)) (lf 202005))) (node (node (node (lf 83603) (lf 210263) (lf 83603) (lf 83603)) (node (lf 24338846373) (lf 22568521756) (lf 24338846373) (lf 24338846373)) (node (lf 17062196767) (lf 14527762571272) (lf 17062196767) (lf 17062196767)) (node (lf 28625445) (lf 8315216164049956) (lf 28625445) (lf 28625445))) (node (node (lf 71179) (lf 15419375140888) (lf 71179) (lf 71179)) (node (lf 8199099917) (lf 14589757521950) (lf 8199099917) (lf 8199099917)) (node (lf 7614145052117128) (lf 16797525927972) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 25166254492750) (lf 6909218880781372) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 9575653213215756) (lf 26894702664) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32664021683) (lf 26888671276) (lf 32664021683) (lf 32664021683)) (node (lf 6128983214411523140) (lf 14315161690120) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33355323)) (node (node (lf 21649239701) (lf 28491950096) (lf 21649239701) (lf 21649239701)) (node (lf 14438937) (lf 14183076237376) (lf 14438937) (lf 14438937)) (node (lf 113307) (lf 12940773718030) (lf 113307) (lf 113307)) (lf 198949))) (node (node (node (lf 43324037) (lf 204131) (lf 43324037) (lf 43324037)) (node (lf 10351222039006754) (lf 47737884) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 17071665) (lf 15350786721804) (lf 17071665) (lf 17071665)) (node (lf 122599) (lf 8597928093448228) (lf 122599) (lf 122599))) (node (node (lf 6047408653) (lf 99868) (lf 6047408653) (lf 6047408653)) (node (lf 25412589197) (lf 33327476766) (lf 25412589197) (lf 25412589197)) (node (lf 5984586550283113484) (lf 14526160865322) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 122577)) (node (node (lf 14315164081288) (lf 58803808) (lf 14315164081288) (lf 14315164081288)) (node (lf 16017957) (lf 47224884) (lf 16017957) (lf 16017957)) (node (lf 36375) (lf 16236078456840) (lf 36375) (lf 36375)) (lf 17556546632894)) (node (node (lf 41760395) (lf 11565293129752) (lf 41760395) (lf 41760395)) (node (lf 95803) (lf 17070915889216) (lf 95803) (lf 95803)) (node (lf 24422941) (lf 6907426805663764) (lf 24422941) (lf 24422941)) (lf 198961))) (node (node (node (lf 39657095) (lf 202101) (lf 39657095) (lf 39657095)) (node (lf 6587436553) (lf 30089975836) (lf 6587436553) (lf 6587436553)) (node (lf 5840189336398889988) (lf 14526155098132) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 65391305) (lf 8316453383075878) (lf 65391305) (lf 65391305))) (node (node (lf 23123270276) (lf 15415754145832) (lf 23123270276) (lf 23123270276)) (node (lf 50157199) (lf 12804388058152) (lf 50157199) (lf 50157199)) (node (lf 13040393805) (lf 32002333744) (lf 13040393805) (lf 13040393805)) (lf 33484564181)) (node (node (lf 24333593235) (lf 37763088) (lf 24333593235) (lf 24333593235)) (node (lf 25414683285) (lf 17066889347126) (lf 25414683285) (lf 25414683285)) (node (lf 8670640303869078) (lf 6906326220285964) (lf 8670640303869078) (lf 8670640303869078)) (lf 198921)) (node (node (lf 10069198377856014) (lf 24467500056) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 6697975103968410) (lf 17070110579788) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 15491736383696) (lf 6697969839011860) (lf 15491736383696) (lf 15491736383696)) (lf 199997)))) (node (node (node (node (lf 69253) (lf 221517) (lf 69253) (lf 69253)) (node (lf 22051) (lf 33325903896) (lf 22051) (lf 22051)) (node (lf 49640628) (lf 34150087776) (lf 49640628) (lf 49640628)) (node (lf 120551) (lf 13494292351036) (lf 120551) (lf 120551))) (node (node (lf 20573393541) (lf 51191824) (lf 20573393541) (lf 20573393541)) (node (lf 25144153739) (lf 8949358694788126) (lf 25144153739) (lf 25144153739)) (node (lf 5911824443228325896) (lf 28362956836) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 121453) (lf 16380497262640) (lf 121453) (lf 121453))) (node (node (lf 74257) (lf 17480967322678) (lf 74257) (lf 74257)) (node (lf 10700453749739536) (lf 7895890450753576) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 15421268398224) (lf 6624300948789256) (lf 15421268398224) (lf 15421268398224)) (lf 65400503)) (node (node (lf 40185479) (lf 8949631693648912) (lf 40185479) (lf 40185479)) (node (lf 16930540709030) (lf 8950599403475002) (lf 16930540709030) (lf 16930540709030)) (node (lf 65385113) (lf 6697968765270028) (lf 65385113) (lf 65385113)) (lf 211229))) (node (node (node (lf 3412485) (lf 210267) (lf 3412485) (lf 3412485)) (node (lf 30783394469) (lf 17477328719900) (lf 30783394469) (lf 30783394469)) (node (lf 34275686071) (lf 15344344246284) (lf 34275686071) (lf 34275686071)) (node (lf 121573) (lf 13491046998052) (lf 121573) (lf 121573))) (node (node (lf 19667467) (lf 22591328284) (lf 19667467) (lf 19667467)) (node (lf 6588484109) (lf 17475986554910) (lf 6588484109) (lf 6588484109)) (node (lf 54367883) (lf 15349719791654) (lf 54367883) (lf 54367883)) (node (lf 62772943) (lf 7331843665856572) (lf 62772943) (lf 62772943))) (node (node (lf 21647138445) (lf 27700010060) (lf 21647138445) (lf 21647138445)) (node (lf 6556824359486610) (lf 30109909036) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 32941386437) (lf 7329637663262728) (lf 32941386437) (lf 32941386437)) (lf 65922747)) (node (node (lf 29167530645) (lf 34129116176) (lf 29167530645) (lf 29167530645)) (node (lf 17066521) (lf 52465728) (lf 17066521) (lf 17066521)) (node (lf 108235) (lf 6697969033705486) (lf 108235) (lf 108235)) (lf 207141))) (node (node (node (lf 51714693) (lf 203117) (lf 51714693) (lf 51714693)) (node (lf 44387975) (lf 48788508) (lf 44387975) (lf 44387975)) (node (lf 33341) (lf 15346492262414) (lf 33341) (lf 33341)) (node (lf 62770887) (lf 8317827504185380) (lf 62770887) (lf 62770887))) (node (node (lf 4829408839209325572) (lf 26213908510) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31859235493) (lf 23129511976) (lf 31859235493) (lf 31859235493)) (node (lf 6020685853485732934) (lf 16247771682858) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 30729779)) (node (node (lf 47000211) (lf 65073219) (lf 47000211) (lf 47000211)) (node (lf 30698021) (lf 30112006196) (lf 30698021) (lf 30698021)) (node (lf 114393) (lf 7331286930716680) (lf 114393) (lf 114393)) (lf 33342017)) (node (node (lf 12803069781130) (lf 22588444696) (lf 12803069781130) (lf 12803069781130)) (node (lf 8471209515) (lf 17484844941376) (lf 8471209515) (lf 8471209515)) (node (lf 49759) (lf 6907564244618260) (lf 49759) (lf 49759)) (lf 207153))) (node (node (node (lf 52252295) (lf 199555) (lf 52252295) (lf 52252295)) (node (lf 10766857) (lf 54041628) (lf 10766857) (lf 10766857)) (node (lf 14595424355460) (lf 29973626916) (lf 14595424355460) (lf 14595424355460)) (node (lf 103081) (lf 13491852304426) (lf 103081) (lf 103081))) (node (node (lf 10611335695) (lf 14591657289772) (lf 10611335695) (lf 10611335695)) (node (lf 62750375) (lf 13766462832680) (lf 62750375) (lf 62750375)) (node (lf 13040393745) (lf 16795918985266) (lf 13040393745) (lf 13040393745)) (lf 33484556981)) (node (node (lf 28628560517) (lf 8947707548285968) (lf 28628560517) (lf 28628560517)) (node (lf 12943601780884) (lf 8950598866604086) (lf 12943601780884) (lf 12943601780884)) (node (lf 23374361) (lf 11288797267980) (lf 23374361) (lf 23374361)) (lf 208137)) (node (node (lf 7821947101064334) (lf 13764315349016) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8809037429298330) (lf 58769484) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 15491735330976) (lf 8597925945964564) (lf 15491735330976) (lf 15491735330976)) (lf 222127)))) (node (node (node (node (lf 99973) (lf 216399) (lf 99973) (lf 99973)) (node (lf 87715) (lf 15414394371100) (lf 87715) (lf 87715)) (node (lf 8740697655) (lf 15343537888264) (lf 8740697655) (lf 8740697655)) (node (lf 120515) (lf 14319999819844) (lf 120515) (lf 120515))) (node (node (lf 22722978441) (lf 13424765463576) (lf 22722978441) (lf 22722978441)) (node (lf 88621) (lf 7260783699850270) (lf 88621) (lf 88621)) (node (lf 28104298121) (lf 14525085546532) (lf 28104298121) (lf 28104298121)) (node (lf 25028545517612) (lf 14319978842160) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 6581132809) (lf 51213370) (lf 6581132809) (lf 6581132809)) (node (lf 5514450355327091730) (lf 33330098216) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 42515) (lf 7328125834763272) (lf 42515) (lf 42515)) (lf 66973367)) (node (node (lf 41758343) (lf 17061789073424) (lf 41758343) (lf 41758343)) (node (lf 8668436843023510) (lf 8739905486232634) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42523) (lf 8386818638116876) (lf 42523) (lf 42523)) (lf 218397))) (node (node (node (lf 5511685) (lf 211297) (lf 5511685) (lf 5511685)) (node (lf 6345029317903492) (lf 45111324) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 50163359) (lf 14522663326732) (lf 50163359) (lf 50163359)) (node (lf 64346853) (lf 6697284791723044) (lf 64346853) (lf 64346853))) (node (node (lf 44898955) (lf 26220194844) (lf 44898955) (lf 44898955)) (node (lf 14642600461) (lf 17063668127774) (lf 14642600461) (lf 14642600461)) (node (lf 10891859469) (lf 16797526452262) (lf 10891859469) (lf 10891859469)) (node (lf 122599) (lf 8388199470112828) (lf 122599) (lf 122599))) (node (node (lf 28093784719) (lf 99916) (lf 28093784719) (lf 28093784719)) (node (lf 8527424342803602) (lf 8738255413472308) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 7755433910044820) (lf 7329775102217224) (lf 7755433910044820) (lf 7755433910044820)) (lf 33355375)) (node (node (lf 14864921996436) (lf 14588952197144) (lf 14864921996436) (lf 14864921996436)) (node (lf 31746585) (lf 38976) (lf 31746585) (lf 31746585)) (node (lf 104091) (lf 8386818906552334) (lf 104091) (lf 104091)) (lf 202023))) (node (node (node (lf 6907426824589445) (lf 197999) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 60640903) (lf 27669331996) (lf 60640903) (lf 60640903)) (node (lf 101059) (lf 16247764342798) (lf 101059) (lf 101059)) (node (lf 127719) (lf 6626366559638566) (lf 127719) (lf 127719))) (node (node (lf 4830535840239196676) (lf 15419376713758) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 16243074880676) (lf 7471478959269928) (lf 16243074880676) (lf 16243074880676)) (node (lf 32132402831) (lf 29977240624) (lf 32132402831) (lf 32132402831)) (lf 65922739)) (node (node (lf 7121154581) (lf 10464704606224) (lf 7121154581) (lf 7121154581)) (node (lf 15719492117) (lf 12806267106358) (lf 15719492117) (lf 15719492117)) (node (lf 126675) (lf 7331836686534664) (lf 126675) (lf 126675)) (lf 199939)) (node (node (lf 9998691925767188) (lf 6415945641256984) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25685227179) (lf 17069305272392) (lf 25685227179) (lf 25685227179)) (node (lf 115423) (lf 12251944214548) (lf 115423) (lf 115423)) (lf 205107))) (node (node (node (lf 5509489161) (lf 211867) (lf 5509489161) (lf 5509489161)) (node (lf 44387977) (lf 65073180) (lf 44387977) (lf 44387977)) (node (lf 101959) (lf 58540080) (lf 101959) (lf 101959)) (node (lf 28628523) (lf 6909079025907754) (lf 28628523) (lf 28628523))) (node (node (lf 9505144613903878) (lf 17068649934900) (lf 9505144613903878) (lf 9505144613903878)) (node (lf 31993713830) (lf 15415736565800) (lf 31993713830) (lf 31993713830)) (node (lf 13040390673) (lf 16247776401468) (lf 13040390673) (lf 13040390673)) (lf 17075377129652)) (node (node (lf 14588969297028) (lf 8948394743058448) (lf 14588969297028) (lf 14588969297028)) (node (lf 16792832788628) (lf 8951011183467574) (lf 16792832788628) (lf 16792832788628)) (node (lf 31765065) (lf 6626088192068620) (lf 31765065) (lf 31765065)) (lf 197903)) (node (node (lf 7824008685366414) (lf 17062862815256) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740173357) (lf 28508203086) (lf 8740173357) (lf 8740173357)) (node (lf 51779) (lf 12254120535076) (lf 51779) (lf 51779)) (lf 204101))))) (node (node (node (node (node (lf 5637) (lf 214345) (lf 5637) (lf 5637)) (node (lf 21650550928) (lf 8739488605966360) (lf 21650550928) (lf 21650550928)) (node (lf 8740170269) (lf 30120394836) (lf 8740170269) (lf 8740170269)) (node (lf 58987) (lf 22858981418) (lf 58987) (lf 58987))) (node (node (lf 4758337232222555140) (lf 26210220048) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 10488934528992266) (lf 22590017566) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 54365831) (lf 29980442686) (lf 54365831) (lf 54365831)) (node (lf 62248651) (lf 7331841249937450) (lf 62248651) (lf 62248651))) (node (node (lf 27824824975) (lf 13770115551286) (lf 27824824975) (lf 27824824975)) (node (lf 8737020433) (lf 26887622696) (lf 8737020433) (lf 8737020433)) (node (lf 59089615) (lf 16797532743742) (lf 59089615) (lf 59089615)) (lf 33354359)) (node (node (lf 77335) (lf 24196966416) (lf 77335) (lf 77335)) (node (lf 16543271) (lf 24984453178) (lf 16543271) (lf 16543271)) (node (lf 65385173) (lf 8596687921632268) (lf 65385173) (lf 65385173)) (lf 216337))) (node (node (node (lf 75403) (lf 214357) (lf 75403) (lf 75403)) (node (lf 5263725831013024772) (lf 12804386476060) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062723103) (lf 29966229512) (lf 17062723103) (lf 17062723103)) (node (lf 117349) (lf 11704335356964) (lf 117349) (lf 117349))) (node (node (lf 7048439726935172) (lf 26212341784) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8199099941) (lf 8949633572697118) (lf 8199099941) (lf 8199099941)) (node (lf 56992457) (lf 16247770109988) (lf 56992457) (lf 56992457)) (node (lf 17074804303) (lf 6697973865543730) (lf 17074804303) (lf 17074804303))) (node (node (lf 10884489741) (lf 83520) (lf 10884489741) (lf 10884489741)) (node (lf 24609384083) (lf 24472742956) (lf 24609384083) (lf 24609384083)) (node (lf 109141) (lf 11291504691208) (lf 109141) (lf 109141)) (lf 65399513)) (node (node (lf 6565385) (lf 37787664) (lf 6565385) (lf 6565385)) (node (lf 17067561) (lf 33334816826) (lf 17067561) (lf 17067561)) (node (lf 113363) (lf 8316999649232908) (lf 113363) (lf 113363)) (lf 217375))) (node (node (node (lf 18106885) (lf 221537) (lf 18106885) (lf 18106885)) (node (lf 85543) (lf 24444431388) (lf 85543) (lf 85543)) (node (lf 17071677) (lf 13075512851468) (lf 17071677) (lf 17071677)) (node (lf 60132005) (lf 7331290688813092) (lf 60132005) (lf 60132005))) (node (node (lf 7118946179815563) (lf 17948) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25412589221) (lf 8951007962242078) (lf 25412589221) (lf 25412589221)) (node (lf 5984586550283113540) (lf 15349720840234) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 66969295) (lf 8598481338927166) (lf 66969295) (lf 66969295))) (node (node (lf 11014615144584) (lf 55658068) (lf 11014615144584) (lf 11014615144584)) (node (lf 30698035) (lf 17066620911668) (lf 30698035) (lf 30698035)) (node (lf 45591) (lf 13074970468360) (lf 45591) (lf 45591)) (lf 17557085609182)) (node (node (lf 15481371) (lf 6344752262828056) (lf 15481371) (lf 15481371)) (node (lf 10981929399635992) (lf 54041664) (lf 10981929399635992) (lf 10981929399635992)) (node (lf 25475661) (lf 6274108103346196) (lf 25475661) (lf 25475661)) (lf 204075))) (node (node (node (lf 37556871) (lf 218023) (lf 37556871) (lf 37556871)) (node (lf 10767909) (lf 34124365852) (lf 10767909) (lf 10767909)) (node (lf 13576213061) (lf 15347299144724) (lf 13576213061) (lf 13576213061)) (node (lf 127717) (lf 6697972254930982) (lf 127717) (lf 127717))) (node (node (lf 11839114384516) (lf 26216529960) (lf 11839114384516) (lf 11839114384516)) (node (lf 50157223) (lf 8738253802859560) (lf 50157223) (lf 50157223)) (node (lf 8389164117101710) (lf 29981968432) (lf 8389164117101710) (lf 8389164117101710)) (lf 6705586425683814452)) (node (node (lf 4974933052512019460) (lf 13763241588752) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 24340417173) (lf 14180660314166) (lf 24340417173) (lf 24340417173)) (node (lf 126663) (lf 5991532539160588) (lf 126663) (lf 126663)) (lf 206083)) (node (node (lf 10069194215795726) (lf 12527362665496) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25684698795) (lf 30117249096) (lf 25684698795) (lf 25684698795)) (node (lf 12391577405141072) (lf 6697282644239380) (lf 12391577405141072) (lf 12391577405141072)) (lf 210235)))) (node (node (node (node (lf 34311) (lf 215373) (lf 34311) (lf 34311)) (node (lf 30107054224) (lf 27688737816) (lf 30107054224) (lf 30107054224)) (node (lf 11122667829094444) (lf 34146942036) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 124645) (lf 12943194355762) (lf 124645) (lf 124645))) (node (node (lf 20573393543) (lf 13424763366416) (lf 20573393543) (lf 20573393543)) (node (lf 49109675) (lf 6556821374921758) (lf 49109675) (lf 49109675)) (node (lf 10890807817) (lf 15346766466084) (lf 10890807817) (lf 10890807817)) (node (lf 62772907) (lf 13494268229680) (lf 62772907) (lf 62772907))) (node (node (lf 54337159) (lf 15419383005238) (lf 54337159) (lf 54337159)) (node (lf 20897309151248) (lf 7895478133890088) (lf 20897309151248) (lf 20897309151248)) (node (lf 30253879953) (lf 16797537462352) (lf 30253879953) (lf 30253879953)) (lf 65400563)) (node (node (lf 14433815) (lf 7894100523119632) (lf 14433815) (lf 14433815)) (node (lf 25683644055) (lf 48791610) (lf 25683644055) (lf 25683644055)) (node (lf 59093657) (lf 16236615327756) (lf 59093657) (lf 59093657)) (lf 205077))) (node (node (node (lf 99987) (lf 214359) (lf 99987) (lf 99987)) (node (lf 23264053893) (lf 15415736553500) (lf 23264053893) (lf 23264053893)) (node (lf 17062194719) (lf 15352396292104) (lf 17062194719) (lf 17062194719)) (node (lf 30722629) (lf 12254091698212) (lf 30722629) (lf 30722629))) (node (node (lf 3938827) (lf 42807320) (lf 3938827) (lf 3938827)) (node (lf 14645746219) (lf 15414394388510) (lf 14645746219) (lf 14645746219)) (node (lf 104011) (lf 14522670142502) (lf 104011) (lf 104011)) (node (lf 25168269071438) (lf 7331431348993084) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 9575653213215752) (lf 14183106911304) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 25146779283) (lf 45127724) (lf 25146779283) (lf 25146779283)) (node (lf 6128138514200037396) (lf 5992631513925640) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 66975475)) (node (node (lf 20574972553) (lf 30102568976) (lf 20574972553) (lf 20574972553)) (node (lf 31747625) (lf 14595394670656) (lf 31747625) (lf 31747625)) (node (lf 114379) (lf 6625951021549582) (lf 114379) (lf 114379)) (lf 199973))) (node (node (node (lf 51712645) (lf 207203) (lf 51712645) (lf 51712645)) (node (lf 10351220159693830) (lf 17479207775260) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 33343) (lf 16385202773004) (lf 33343) (lf 33343)) (node (lf 126695) (lf 8598065532402724) (lf 126695) (lf 126695))) (node (node (lf 10342375949) (lf 11566791020574) (lf 10342375949) (lf 10342375949)) (node (lf 31859235499) (lf 8953894180286494) (lf 31859235499) (lf 31859235499)) (node (lf 5984586550283110412) (lf 15350794586154) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 121553)) (node (node (lf 75283) (lf 58820192) (lf 75283) (lf 75283)) (node (lf 16017941) (lf 17478939351092) (lf 16017941) (lf 16017941)) (node (lf 60951) (lf 7330599735944200) (lf 60951) (lf 60951)) (lf 8989227831901374)) (node (node (lf 49102491) (lf 7470652178059288) (lf 49102491) (lf 49102491)) (node (lf 8471737907) (lf 55617600) (lf 8471737907) (lf 8471737907)) (node (lf 24418845) (lf 7329639273875476) (lf 24418845) (lf 24418845)) (lf 201009))) (node (node (node (lf 43851399) (lf 205173) (lf 43851399) (lf 43851399)) (node (lf 10767881) (lf 33317492764) (lf 10767881) (lf 10767881)) (node (lf 5840189336935760900) (lf 15350788818964) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65391273) (lf 8386822127777830) (lf 65391273) (lf 65391273))) (node (node (lf 73231) (lf 15419379335208) (lf 73231) (lf 73231)) (node (lf 62750379) (lf 7894103744345128) (lf 62750379) (lf 62750379)) (node (lf 10892384785) (lf 32807643184) (lf 10892384785) (lf 10892384785)) (lf 33484564149)) (node (node (lf 28628560531) (lf 17474107488272) (lf 28628560531) (lf 28628560531)) (node (lf 32932981413) (lf 47743030) (lf 32932981413) (lf 32932981413)) (node (lf 25473621) (lf 8313701114325004) (lf 25473621) (lf 25473621)) (lf 200969)) (node (node (lf 5155429569463331854) (lf 12802240574488) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8809175004832938) (lf 54041676) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 7931769028452512) (lf 6909076073117716) (lf 7931769028452512) (lf 7931769028452512)) (lf 203069)))) (node (node (node (node (lf 71301) (lf 210255) (lf 71301) (lf 71301)) (node (lf 26147) (lf 34131213336) (lf 26147) (lf 26147)) (node (lf 49640620) (lf 34156379256) (lf 49640620) (lf 49640620)) (node (lf 124647) (lf 14318926078012) (lf 124647) (lf 124647))) (node (node (lf 22720877189) (lf 21917349912) (lf 22720877189) (lf 22720877189)) (node (lf 31590275755) (lf 12803045880862) (lf 31590275755) (lf 31590275755)) (node (lf 11546532115680264) (lf 29973569572) (lf 11546532115680264) (lf 11546532115680264)) (node (lf 25028547102764) (lf 16792815695920) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 2285640201) (lf 26221248570) (lf 2285640201) (lf 2285640201)) (node (lf 91699) (lf 28498241576) (lf 91699) (lf 91699)) (node (lf 108115) (lf 6905775927597064) (lf 108115) (lf 108115)) (lf 66973427)) (node (node (lf 48050839) (lf 13763241607184) (lf 48050839) (lf 48050839)) (node (lf 16930540709014) (lf 17067426224186) (lf 16930540709014) (lf 16930540709014)) (node (lf 47691) (lf 6909074999375884) (lf 47691) (lf 47691)) (lf 212253))) (node (node (node (lf 5509637) (lf 212315) (lf 5509637) (lf 5509637)) (node (lf 24338844293) (lf 13766999693340) (lf 24338844293) (lf 24338844293)) (node (lf 50165407) (lf 21511579148) (lf 50165407) (lf 50165407)) (node (lf 125669) (lf 14315683864612) (lf 125669) (lf 125669))) (node (node (lf 11279883) (lf 23128201244) (lf 11279883) (lf 11279883)) (node (lf 14642600485) (lf 8739489411272734) (lf 14642600485) (lf 14642600485)) (node (lf 61707915) (lf 15349988228134) (lf 61707915) (lf 61707915)) (node (lf 122603) (lf 8317006091683900) (lf 122603) (lf 122603))) (node (node (lf 28089589389) (lf 28496930892) (lf 28089589389) (lf 28089589389)) (node (lf 8527424343074466) (lf 33331146796) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 32941386389) (lf 8314800089090056) (lf 32941386389) (lf 32941386389)) (lf 65918651)) (node (node (lf 29167530633) (lf 11565283686424) (lf 29167530633) (lf 29167530633)) (node (lf 31752757) (lf 27669338176) (lf 31752757) (lf 31752757)) (node (lf 128723) (lf 6909075267811342) (lf 128723) (lf 128723)) (lf 208165))) (node (node (node (lf 43330181) (lf 204141) (lf 43330181) (lf 43330181)) (node (lf 60641959) (lf 17479744648220) (lf 60641959) (lf 60641959)) (node (lf 17070641) (lf 14522663851022) (lf 17070641) (lf 17070641)) (node (lf 62770855) (lf 8599302482993188) (lf 62770855) (lf 62770855))) (node (node (lf 4830535838627795972) (lf 13770109259806) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31855037069) (lf 6415947788740648) (lf 31855037069) (lf 31855037069)) (node (lf 6020121941324106766) (lf 16383600024618) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 65923827)) (node (node (lf 7400970914441363) (lf 65111672) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 30698005) (lf 8952247865622580) (lf 30698005) (lf 30698005)) (node (lf 111303) (lf 8316449356544008) (lf 111303) (lf 111303)) (lf 31769153)) (node (node (lf 8194894349) (lf 8948395816800280) (lf 8194894349) (lf 8194894349)) (node (lf 5660817894048293914) (lf 65073216) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 48719) (lf 11702187873300) (lf 48719) (lf 48719)) (lf 197939))) (node (node (node (lf 70153) (lf 201607) (lf 70153) (lf 70153)) (node (lf 12866057) (lf 17070915889180) (lf 12866057) (lf 12866057)) (node (lf 15694935983236) (lf 29974151206) (lf 15694935983236) (lf 15694935983236)) (node (lf 17073360179368) (lf 14316489170986) (lf 17073360179368) (lf 17073360179368))) (node (node (lf 9501844199707654) (lf 14594746656812) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 62738063) (lf 22568534056) (lf 62738063) (lf 62738063)) (node (lf 13040392777) (lf 15349993995324) (lf 13040392777) (lf 13040392777)) (lf 33484548789)) (node (node (lf 28635902613) (lf 11564216242192) (lf 28635902613) (lf 28635902613)) (node (lf 16792832795812) (lf 47749174) (lf 16792832795812) (lf 16792832795812)) (node (lf 25473609) (lf 6625950753114124) (lf 25473609) (lf 25473609)) (lf 198925)) (node (node (lf 7824008820896918) (lf 20421050392) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8809174868251802) (lf 65073228) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 52837) (lf 8599300335509524) (lf 52837) (lf 52837)) (lf 198981)))) (node (node (node (node (lf 71303) (lf 221519) (lf 71303) (lf 71303)) (node (lf 91811) (lf 41434140) (lf 91811) (lf 91811)) (node (lf 8740697631) (lf 14519709476872) (lf 8740697631) (lf 8740697631)) (node (lf 120483) (lf 16795511613520) (lf 120483) (lf 120483))) (node (node (lf 27017945737) (lf 26212335640) (lf 27017945737) (lf 27017945737)) (node (lf 6588487205) (lf 7471889933956126) (lf 6588487205) (lf 6588487205)) (node (lf 52792969) (lf 15349719267364) (lf 52792969) (lf 52792969)) (node (lf 62248621) (lf 16244131530800) (lf 62248621) (lf 62248621))) (node (node (lf 10876100105) (lf 26894700608) (lf 10876100105) (lf 10876100105)) (node (lf 5516420955310679586) (lf 34135407656) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 109267) (lf 11015016163336) (lf 109267) (lf 109267)) (lf 64868023)) (node (node (lf 48053911) (lf 37781520) (lf 48053911) (lf 48053911)) (node (lf 17067573) (lf 27697650746) (lf 17067573) (lf 17067573)) (node (lf 63051) (lf 8597924872222732) (lf 63051) (lf 63051)) (lf 220445))) (node (node (node (lf 9705989) (lf 213345) (lf 9705989) (lf 9705989)) (node (lf 8034429471640226) (lf 17477865592860) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 66944695) (lf 15347297047564) (lf 66944695) (lf 66944695)) (node (lf 62245573) (lf 7330603494040612) (lf 62245573) (lf 62245573))) (node (node (lf 53287563) (lf 51150876) (lf 53287563) (lf 53287563)) (node (lf 8199096845) (lf 41457694) (lf 8199096845) (lf 8199096845)) (node (lf 14651005509) (lf 28364529706) (lf 14651005509) (lf 14651005509)) (node (lf 66969295) (lf 8599305704218684) (lf 66969295) (lf 66969295))) (node (node (lf 21647137417) (lf 34142485580) (lf 21647137417) (lf 21647137417)) (node (lf 92725) (lf 24474840116) (lf 92725) (lf 92725)) (node (lf 8600134121530516) (lf 11700577260552) (lf 8600134121530516) (lf 8600134121530516)) (lf 33353279)) (node (node (lf 14863981684872) (lf 39860248) (lf 14863981684872) (lf 14863981684872)) (node (lf 17060377) (lf 34124372032) (lf 17060377) (lf 17060377)) (node (lf 128667) (lf 8599299530203150) (lf 128667) (lf 128667)) (lf 208167))) (node (node (node (lf 69127) (lf 201071) (lf 69127) (lf 69127)) (node (lf 31052353159) (lf 28476211228) (lf 31052353159) (lf 31052353159)) (node (lf 102083) (lf 29972572180) (lf 102083) (lf 102083)) (node (lf 118473) (lf 12941557522470) (lf 118473) (lf 118473))) (node (node (lf 23257750155) (lf 17063668106782) (lf 23257750155) (lf 23257750155)) (node (lf 16241060825228) (lf 24203257896) (lf 16241060825228) (lf 16241060825228)) (node (lf 8389164252632262) (lf 28369254448) (lf 8389164252632262) (lf 8389164252632262)) (lf 8813030826419378)) (node (node (lf 11416121877) (lf 10464707751952) (lf 11416121877) (lf 11416121877)) (node (lf 15717386773) (lf 25012237366) (lf 15717386773) (lf 15717386773)) (node (lf 108183) (lf 8317823746088968) (lf 108183) (lf 108183)) (lf 201607)) (node (node (lf 9998691925767180) (lf 12389923711000) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 25685227163) (lf 52467784) (lf 25685227163) (lf 25685227163)) (node (lf 114383) (lf 12939141603348) (lf 114383) (lf 114383)) (lf 207155))) (node (node (node (lf 9804456457) (lf 219519) (lf 9804456457) (lf 9804456457)) (node (lf 44386953) (lf 66649116) (lf 44386953) (lf 44386953)) (node (lf 20746823) (lf 29977296946) (lf 20746823) (lf 20746823)) (node (lf 29152811) (lf 7331291494119466) (lf 29152811) (lf 29152811))) (node (node (lf 21378702987) (lf 47269428) (lf 21378702987) (lf 21378702987)) (node (lf 31988468878) (lf 17065010298920) (lf 31988468878) (lf 31988468878)) (node (lf 11828556983210000) (lf 16385215355964) (lf 11828556983210000) (lf 11828556983210000)) (lf 17075377121460)) (node (node (lf 14592728181394) (lf 6345026066995216) (lf 14592728181394) (lf 14592728181394)) (node (lf 93751) (lf 28501911606) (lf 93751) (lf 93751)) (node (lf 23368217) (lf 11701114131468) (lf 23368217) (lf 23368217)) (lf 206095)) (node (node (lf 21650813585) (lf 39878680) (lf 21650813585) (lf 21650813585)) (node (lf 8740173341) (lf 30118821966) (lf 8740173341) (lf 8740173341)) (node (lf 51747) (lf 12941315307556) (lf 51747) (lf 51747)) (lf 206149))))) (node (node (node (node (node (lf 9733) (lf 216393) (lf 9733) (lf 9733)) (node (lf 30107057304) (lf 26883428376) (lf 30107057304) (lf 30107057304)) (node (lf 8740166173) (lf 8952252160589908) (lf 8740166173) (lf 8740166173)) (node (lf 6381115388755739682) (lf 12942120613930) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 4758337233296296964) (lf 13421542128656) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 10492234943190562) (lf 8948396622106654) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 8106588688450694) (lf 29982015556) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62248619) (lf 12943168136240) (lf 62248619) (lf 62248619))) (node (node (lf 54338191) (lf 26220206134) (lf 54338191) (lf 54338191)) (node (lf 8737018385) (lf 15415736571944) (lf 8737018385) (lf 8737018385)) (node (lf 30253883025) (lf 15352412020804) (lf 30253883025) (lf 30253883025)) (lf 31780407)) (node (node (lf 6565395) (lf 12526288923664) (lf 6565395) (lf 6565395)) (node (lf 8470160935) (lf 14593515618362) (lf 8470160935) (lf 8470160935)) (node (lf 56994457) (lf 12938067861516) (lf 56994457) (lf 56994457)) (lf 220433))) (node (node (node (lf 83595) (lf 217429) (lf 83595) (lf 83595)) (node (lf 5263726380768838660) (lf 22565376028) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8471211551) (lf 13074975980552) (lf 8471211551) (lf 8471211551)) (node (lf 30726757) (lf 6626366291203108) (lf 30726757) (lf 30726757))) (node (node (lf 7048439728771718) (lf 14178129583128) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 6051088909) (lf 21226356766) (lf 6051088909) (lf 6051088909)) (node (lf 54891145) (lf 16385209064484) (lf 54891145) (lf 54891145)) (node (lf 17074802255) (lf 8316454993688626) (lf 17074802255) (lf 17074802255))) (node (node (lf 10884489737) (lf 99904) (lf 10884489737) (lf 10884489737)) (node (lf 32662973107) (lf 25009615916) (lf 32662973107) (lf 32662973107)) (node (lf 15727897157) (lf 21510512648) (lf 15727897157) (lf 15727897157)) (lf 33484826840)) (node (node (lf 6564361) (lf 8739899849088016) (lf 6564361) (lf 6564361)) (node (lf 17067545) (lf 34140126266) (lf 17067545) (lf 17067545)) (node (lf 113355) (lf 8317824282959884) (lf 113355) (lf 113355)) (lf 218399))) (node (node (node (lf 37032581) (lf 197987) (lf 37032581) (lf 37032581)) (node (lf 13838863879) (lf 15417615608860) (lf 13838863879) (lf 13838863879)) (node (lf 8740698673) (lf 14525347691532) (lf 8740698673) (lf 8740698673)) (node (lf 29150791) (lf 8316453114640420) (lf 29150791) (lf 29150791))) (node (node (lf 72205) (lf 83484) (lf 72205) (lf 72205)) (node (lf 23264578189) (lf 28495620126) (lf 23264578189) (lf 23264578189)) (node (lf 5984022775292528652) (lf 14525355555882) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 122605) (lf 8599305972654142) (lf 122605) (lf 122605))) (node (node (lf 14313150027912) (lf 55617603) (lf 14313150027912) (lf 14313150027912)) (node (lf 7126927893) (lf 47218740) (lf 7126927893) (lf 7126927893)) (node (lf 42567) (lf 13487288901640) (lf 42567) (lf 42567)) (lf 17557085600958)) (node (node (lf 15482395) (lf 6415121007530008) (lf 15482395) (lf 15482395)) (node (lf 10985779033040936) (lf 17482429013056) (lf 10985779033040936) (lf 10985779033040936)) (node (lf 25475613) (lf 6625951826855956) (lf 25475613) (lf 25475613)) (lf 207147))) (node (node (node (lf 43848327) (lf 199029) (lf 43848327) (lf 43848327)) (node (lf 5513169417) (lf 26863505436) (lf 5513169417) (lf 5513169417)) (node (lf 10353936901) (lf 29969375252) (lf 10353936901) (lf 10353936901)) (node (lf 117449) (lf 6909078489036838) (lf 117449) (lf 117449))) (node (node (lf 23123270282) (lf 13766486691880) (lf 23123270282) (lf 23123270282)) (node (lf 44912271) (lf 24471694376) (lf 44912271) (lf 44912271)) (node (lf 107089) (lf 29985120304) (lf 107089) (lf 107089)) (lf 13096641922902068)) (node (node (lf 4974933053048890372) (lf 19347290128) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 32930883237) (lf 14592978747446) (lf 32930883237) (lf 32930883237)) (node (lf 102039) (lf 10189285632012) (lf 102039) (lf 102039)) (lf 207763)) (node (node (lf 10069198377858070) (lf 7893826718952472) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25145726619) (lf 33338486856) (lf 25145726619) (lf 25145726619)) (node (lf 30257033889) (lf 7330601346556948) (lf 30257033889) (lf 30257033889)) (lf 219451)))) (node (node (node (node (lf 9739) (lf 216397) (lf 9739) (lf 9739)) (node (lf 18979) (lf 28494047256) (lf 18979) (lf 18979)) (node (lf 11122667827517468) (lf 33344778336) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 117443) (lf 14317583900722) (lf 117443) (lf 117443))) (node (node (lf 22720877191) (lf 26210238480) (lf 22720877191) (lf 22720877191)) (node (lf 45438603) (lf 12528167971870) (lf 45438603) (lf 45438603)) (node (lf 11964549641) (lf 14522669618212) (lf 11964549641) (lf 11964549641)) (node (lf 61707947) (lf 14318905096240) (lf 61707947) (lf 61707947))) (node (node (lf 54345359) (lf 47793718) (lf 54345359) (lf 54345359)) (node (lf 20899323729936) (lf 8739903070313512) (lf 20899323729936) (lf 20899323729936)) (node (lf 54891153) (lf 16386969361516) (lf 54891153) (lf 54891153)) (lf 66974455)) (node (node (lf 40185491) (lf 8738525459543056) (lf 40185491) (lf 40185491)) (node (lf 33201942183) (lf 17479744651322) (lf 33201942183) (lf 33201942183)) (node (lf 65385161) (lf 16786373238796) (lf 65385161) (lf 65385161)) (lf 213273))) (node (node (node (lf 6836920372497540) (lf 217431) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 30781297317) (lf 17065010286620) (lf 30781297317) (lf 30781297317)) (node (lf 50165431) (lf 16247762769928) (lf 50165431) (lf 50165431)) (node (lf 30722597) (lf 12941289087012) (lf 30722597) (lf 30722597))) (node (node (lf 7084555) (lf 51195928) (lf 7084555) (lf 7084555)) (node (lf 14641550861) (lf 17063668121630) (lf 14641550861) (lf 14641550861)) (node (lf 20748875) (lf 29974093862) (lf 20748875) (lf 20748875)) (node (lf 25168269069390) (lf 8316593774820412) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 9575653213214728) (lf 52512328) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 32664022707) (lf 27693980716) (lf 32664022707) (lf 32664022707)) (node (lf 6128983214411523092) (lf 11288260397064) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 66975467)) (node (node (lf 21649239689) (lf 33323806736) (lf 21649239689) (lf 21649239689)) (node (lf 31747609) (lf 15420031537216) (lf 31747609) (lf 31747609)) (node (lf 128735) (lf 6626088460504078) (lf 128735) (lf 128735)) (lf 202021))) (node (node (node (lf 39131781) (lf 199021) (lf 39131781) (lf 39131781)) (node (lf 5299825683971458054) (lf 24981304348) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17071665) (lf 16797519636492) (lf 17071665) (lf 17071665)) (node (lf 118471) (lf 7331840444631076) (lf 118471) (lf 118471))) (node (node (lf 10346570253) (lf 12528863702046) (lf 10346570253) (lf 10346570253)) (node (lf 31855040141) (lf 34132786206) (lf 31855040141) (lf 31855040141)) (node (lf 106063) (lf 14527771484202) (lf 106063) (lf 106063)) (lf 62511312)) (node (node (lf 13380115) (lf 65073187) (lf 13380115) (lf 13380115)) (node (lf 30702133) (lf 27696077876) (lf 30702133) (lf 30702133)) (node (lf 6165082517612825622) (lf 6697968228399112) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33354337)) (node (node (lf 49100435) (lf 7892864646271000) (lf 49100435) (lf 49100435)) (node (lf 8471737899) (lf 17483234322496) (lf 8471737899) (lf 8471737899)) (node (lf 59095765) (lf 8596276678510612) (lf 59095765) (lf 59095765)) (lf 203057))) (node (node (node (lf 52240007) (lf 203659) (lf 52240007) (lf 52240007)) (node (lf 12866085) (lf 38940) (lf 12866085) (lf 12866085)) (node (lf 28641168005) (lf 15352399437844) (lf 28641168005) (lf 28641168005)) (node (lf 127689) (lf 8597928361883686) (lf 127689) (lf 127689))) (node (node (lf 10607664651) (lf 44123688) (lf 10607664651) (lf 10607664651)) (node (lf 62740111) (lf 25008567336) (lf 62740111) (lf 62740111)) (node (lf 13040393801) (lf 15350796683314) (lf 13040393801) (lf 13040393801)) (lf 32947153589)) (node (node (lf 28635900563) (lf 8736601314180112) (lf 28635900563) (lf 28635900563)) (node (lf 32932981397) (lf 17479207780406) (lf 32932981397) (lf 32932981397)) (node (lf 23374409) (lf 13490529011724) (lf 23374409) (lf 23374409)) (lf 201993)) (node (node (lf 21650812559) (lf 7894101596861464) (lf 21650812559) (lf 21650812559)) (node (lf 8809175004832922) (lf 55617612) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 15491736383648) (lf 7331288541329428) (lf 15491736383648) (lf 15491736383648)) (lf 205117)))) (node (node (node (node (lf 75397) (lf 213327) (lf 75397) (lf 75397)) (node (lf 84643) (lf 21223193628) (lf 84643) (lf 84643)) (node (lf 49637548) (lf 28364553770) (lf 49637548) (lf 49637548)) (node (lf 118467) (lf 16243071440956) (lf 118467) (lf 118467))) (node (node (lf 22722974341) (lf 26212317208) (lf 22722974341) (lf 22722974341)) (node (lf 61699755) (lf 7049677465744414) (lf 61699755) (lf 61699755)) (node (lf 11546532115679240) (lf 14523743364132) (lf 11546532115679240) (lf 11546532115679240)) (node (lf 12814616116631596) (lf 13494536666160) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 6581132813) (lf 26221254714) (lf 6581132813) (lf 6581132813)) (node (lf 7933291059) (lf 30108860456) (lf 7933291059) (lf 7933291059)) (node (lf 43603) (lf 7327988395808776) (lf 43603) (lf 43603)) (lf 64874167)) (node (node (lf 41758355) (lf 19347308560) (lf 41758355) (lf 41758355)) (node (lf 16929599868054) (lf 48797754) (lf 16929599868054) (lf 16929599868054)) (node (lf 47643) (lf 7331287467587596) (lf 47643) (lf 47643)) (lf 215325))) (node (node (node (lf 9703941) (lf 221531) (lf 9703941) (lf 9703941)) (node (lf 30783396517) (lf 23105394716) (lf 30783396517) (lf 30783396517)) (node (lf 66944699) (lf 29972568076) (lf 66944699) (lf 66944699)) (node (lf 117445) (lf 16239836553252) (lf 117445) (lf 117445))) (node (node (lf 37558923) (lf 26217568284) (lf 37558923) (lf 37558923)) (node (lf 8200149517) (lf 26885001246) (lf 8200149517) (lf 8200149517)) (node (lf 16108059722890) (lf 15350793537574) (lf 16108059722890) (lf 16108059722890)) (node (lf 66969319) (lf 8387374836385852) (lf 66969319) (lf 66969319))) (node (node (lf 21647138441) (lf 28505319500) (lf 21647138441) (lf 21647138441)) (node (lf 8527149196461202) (lf 34136456236) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32939281045) (lf 6626087655197704) (lf 32939281045) (lf 32939281045)) (lf 17488499299514)) (node (node (lf 11015690987656) (lf 20417886232) (lf 11015690987656) (lf 11015690987656)) (node (lf 13914649) (lf 30089975872) (lf 13914649) (lf 13914649)) (node (lf 108187) (lf 7331287736023054) (lf 108187) (lf 108187)) (lf 197927))) (node (node (node (lf 51718789) (lf 207213) (lf 51718789) (lf 51718789)) (node (lf 48057991) (lf 26862452764) (lf 48057991) (lf 48057991)) (node (lf 33329) (lf 29967802382) (lf 33329) (lf 33329)) (node (lf 64868007) (lf 8601226628356132) (lf 64868007) (lf 64868007))) (node (node (lf 4830535840239196682) (lf 26213914654) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 31859235469) (lf 6556685278144552) (lf 31859235469) (lf 31859235469)) (node (lf 6020685853485732878) (lf 16795916888106) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 64349875)) (node (node (lf 76309) (lf 66668158) (lf 76309) (lf 76309)) (node (lf 8201194005) (lf 33333243956) (lf 8201194005) (lf 8201194005)) (node (lf 126681) (lf 8386818101245960) (lf 126681) (lf 126681)) (lf 51571114048)) (node (node (lf 9996488740972556) (lf 6415395885439000) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 5660817894048289818) (lf 17488066179136) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 65119) (lf 6626364143719444) (lf 65119) (lf 65119)) (lf 199987))) (node (node (node (lf 9802355207) (lf 213919) (lf 9802355207) (lf 9802355207)) (node (lf 22726658697) (lf 55617564) (lf 22726658697) (lf 22726658697)) (node (lf 8036632260609156) (lf 28364587050) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120427) (lf 16240641859626) (lf 120427) (lf 120427))) (node (node (lf 9505142734590982) (lf 45172268) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62750351) (lf 14178781265960) (lf 62750351) (lf 62750351)) (node (lf 10891858449) (lf 15352409923644) (lf 10891858449) (lf 10891858449)) (lf 32943483573)) (node (node (lf 28635900549) (lf 7892863572529168) (lf 28635900549) (lf 28635900549)) (node (lf 16792832795796) (lf 17479207786550) (lf 16792832795796) (lf 16792832795796)) (node (lf 31769177) (lf 7329638200133644) (lf 31769177) (lf 31769177)) (lf 199949)) (node (node (lf 7824008820896910) (lf 14176633782296) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 96829) (lf 17488066179148) (lf 96829) (lf 96829)) (node (lf 54885) (lf 11704364717092) (lf 54885) (lf 54885)) (lf 200005)))) (node (node (node (node (lf 75399) (lf 209233) (lf 75399) (lf 75399)) (node (lf 84517) (lf 17475986537500) (lf 84517) (lf 84517)) (node (lf 17062723131) (lf 29972566024) (lf 17062723131) (lf 17062723131)) (node (lf 124611) (lf 6626091413294116) (lf 124611) (lf 124611))) (node (node (lf 5921439234722948) (lf 13765812719640) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8200149547) (lf 7894102402167838) (lf 8200149547) (lf 8200149547)) (node (lf 54891205) (lf 15349987703844) (lf 54891205) (lf 54891205)) (node (lf 62245549) (lf 16245742149680) (lf 62245549) (lf 62245549))) (node (node (lf 10884489743) (lf 51157056) (lf 10884489743) (lf 10884489743)) (node (lf 5516420680164066322) (lf 12392608065580) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 108227) (lf 6624850704607240) (lf 108227) (lf 108227)) (lf 127609)) (node (node (lf 48049799) (lf 17474107506704) (lf 48049799) (lf 48049799)) (node (lf 14445097) (lf 8951011720338490) (lf 14445097) (lf 14445097)) (node (lf 38427) (lf 7331424906542092) (lf 38427) (lf 38427)) (lf 210207))) (node (node (node (lf 18094597) (lf 215393) (lf 18094597) (lf 18094597)) (node (lf 8033879178167428) (lf 24175994908) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 34275683999) (lf 29967278092) (lf 34275683999) (lf 34275683999)) (node (lf 62245541) (lf 8597240898675748) (lf 62245541) (lf 62245541))) (node (node (lf 40705675) (lf 26886311964) (lf 40705675) (lf 40705675)) (node (lf 14645746213) (lf 17475986561054) (lf 14645746213) (lf 14645746213)) (node (lf 10891856397) (lf 29975142442) (lf 10891856397) (lf 10891856397)) (node (lf 130799) (lf 8390123615475772) (lf 130799) (lf 130799))) (node (node (lf 28089588361) (lf 54101582) (lf 28089588361) (lf 28089588361)) (node (lf 16017971) (lf 12806001816628) (lf 16017971) (lf 16017971)) (node (lf 8599858840176788) (lf 6626362533106696) (lf 8599858840176788) (lf 8599858840176788)) (lf 33349183)) (node (node (lf 14864921996424) (lf 6414433812757528) (lf 14864921996424) (lf 14864921996424)) (node (lf 31752745) (lf 14596199980096) (lf 31752745) (lf 31752745)) (node (lf 8811378329097370) (lf 11291507836948) (lf 8811378329097370) (lf 8811378329097370)) (lf 197931))) (node (node (node (lf 3936775) (lf 203119) (lf 3936775) (lf 3936775)) (node (lf 8104935117636742) (lf 30089969692) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 104131) (lf 15346493835284) (lf 104131) (lf 104131)) (node (lf 118441) (lf 13078997000230) (lf 118441) (lf 118441))) (node (node (lf 23257750149) (lf 17063668123166) (lf 23257750149) (lf 23257750149)) (node (lf 16243074880652) (lf 6556822717099048) (lf 16243074880652) (lf 16243074880652)) (node (lf 7825252091006094) (lf 29979867184) (lf 7825252091006094) (lf 7825252091006094)) (lf 125557)) (node (node (lf 11422413333) (lf 8736188997316624) (lf 11422413333) (lf 11422413333)) (node (lf 25414690469) (lf 8949636793922614) (lf 25414690469) (lf 25414690469)) (node (lf 114375) (lf 8388192490790920) (lf 114375) (lf 114375)) (lf 201987)) (node (node (lf 5119330265992800268) (lf 7471476811786264) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25416263339) (lf 7895482428857416) (lf 25416263339) (lf 25416263339)) (node (lf 130783) (lf 13488899514388) (lf 130783) (lf 130783)) (lf 219447))) (node (node (node (lf 9808650761) (lf 199041) (lf 9808650761) (lf 9808650761)) (node (lf 22726396040) (lf 6415121812836382) (lf 22726396040) (lf 22726396040)) (node (lf 54366919) (lf 25274918460) (lf 54366919) (lf 54366919)) (node (lf 28087851) (lf 8316453919946794) (lf 28087851) (lf 28087851))) (node (node (lf 38084235) (lf 51210292) (lf 38084235) (lf 38084235)) (node (lf 31993713806) (lf 44073000) (lf 31993713806) (lf 31993713806)) (node (lf 30253883081) (lf 16795921606716) (lf 30253883081) (lf 30253883081)) (lf 8742593090398388)) (node (node (lf 7471476828873860) (lf 11839097296912) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16543283) (lf 30112530486) (lf 16543283) (lf 16543283)) (node (lf 31765017) (lf 6626363069977612) (lf 31765017) (lf 31765017)) (lf 211217)) (node (node (lf 30241275545) (lf 17475181248536) (lf 30241275545) (lf 30241275545)) (node (lf 8202775069) (lf 33340059726) (lf 8202775069) (lf 8202775069)) (node (lf 54887) (lf 14315704852516) (lf 54887) (lf 54887)) (lf 209221))))) (node (node (node (node (node (lf 5639) (lf 211277) (lf 5639) (lf 5639)) (node (lf 30107057296) (lf 17062862821400) (lf 30107057296) (lf 30107057296)) (node (lf 8201198109) (lf 33341632596) (lf 8201198109) (lf 8201198109)) (node (lf 118501) (lf 25274906672) (lf 118501) (lf 118501))) (node (node (lf 4758337233298133510) (lf 11566787350544) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 10492233063875594) (lf 23126890526) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 102985) (lf 31733923948) (lf 102985) (lf 102985)) (node (lf 65920747) (lf 14317562913840) (lf 65920747) (lf 65920747))) (node (node (lf 41754251) (lf 14594749278262) (lf 41754251) (lf 41754251)) (node (lf 10700453749739536) (lf 44079144) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 54894225) (lf 16247778498628) (lf 54894225) (lf 54894225)) (lf 33353319)) (node (node (lf 8139287) (lf 24465402896) (lf 8139287) (lf 8139287)) (node (lf 5588619561848556566) (lf 15418152484922) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 59093705) (lf 13487825772556) (lf 59093705) (lf 59093705)) (lf 198933))) (node (node (node (lf 99979) (lf 221525) (lf 99979) (lf 99979)) (node (lf 5263726381305709572) (lf 13766462820380) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17062196791) (lf 15349980363784) (lf 17062196791) (lf 17062196791)) (node (lf 28625477) (lf 7330053738222628) (lf 28625477) (lf 28625477))) (node (node (lf 7048439728771716) (lf 14594741413912) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14641550885) (lf 14177439088670) (lf 14641550885) (lf 14641550885)) (node (lf 56988297) (lf 16795915315236) (lf 56988297) (lf 56988297)) (node (lf 25168269071462) (lf 8597929972496434) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 9575649051678728) (lf 34142485568) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 25146254995) (lf 45121580) (lf 25146254995) (lf 25146254995)) (node (lf 15725791765) (lf 12940772145160) (lf 15725791765) (lf 15725791765)) (lf 128635)) (node (node (lf 9857674860046344) (lf 27686640656) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 31752759) (lf 26863505472) (lf 31752759) (lf 31752759)) (node (lf 128733) (lf 8601223407130636) (lf 128733) (lf 128733)) (lf 220447))) (node (node (node (lf 39129733) (lf 202083) (lf 39129733) (lf 39129733)) (node (lf 10347921624810502) (lf 17066889341980) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 17071677) (lf 15349981412364) (lf 17071677) (lf 17071677)) (node (lf 29150759) (lf 8386821859342372) (lf 29150759) (lf 29150759))) (node (node (lf 10339228165) (lf 34332) (lf 10339228165) (lf 10339228165)) (node (lf 31855040165) (lf 30106239006) (lf 31855040165) (lf 31855040165)) (node (lf 5984585725245949964) (lf 15349989276714) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 62773969)) (node (node (lf 14315164081292) (lf 55674452) (lf 14315164081292) (lf 14315164081292)) (node (lf 15717393957) (lf 26890768436) (lf 15717393957) (lf 15717393957)) (node (lf 42519) (lf 14311925768200) (lf 42519) (lf 42519)) (lf 17557083503806)) (node (node (lf 41760403) (lf 11565289984024) (lf 41760403) (lf 41760403)) (node (lf 10985777690333208) (lf 15421642156096) (lf 10985777690333208) (lf 10985777690333208)) (node (lf 24422989) (lf 6696320571557908) (lf 24422989) (lf 24422989)) (lf 208171))) (node (node (node (lf 52236935) (lf 200053) (lf 52236935) (lf 52236935)) (node (lf 12866087) (lf 52465692) (lf 12866087) (lf 12866087)) (node (lf 5840188786643076100) (lf 15349983509524) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117417) (lf 7331290957248550) (lf 117417) (lf 117417))) (node (node (lf 23122482308) (lf 13770111881256) (lf 23122482308) (lf 23122482308)) (node (lf 62740135) (lf 8949360036965416) (lf 62740135) (lf 62740135)) (node (lf 10892384841) (lf 31733897264) (lf 10892384841) (lf 10892384841)) (lf 13096848483985460)) (node (node (lf 4974933053049678340) (lf 15412515321872) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 32930883221) (lf 15417615614006) (lf 32930883221) (lf 32930883221)) (node (lf 126615) (lf 6624851241478156) (lf 126615) (lf 126615)) (lf 209815)) (node (node (lf 10069198377858062) (lf 8738251655375896) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 33737762475) (lf 34143796296) (lf 33737762475) (lf 33737762475)) (node (lf 30255981217) (lf 8597238751192084) (lf 30255981217) (lf 30255981217)) (lf 198973)))) (node (node (node (node (lf 4650039322884967428) (lf 218445) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 20003) (lf 30104666136) (lf 20003) (lf 20003)) (node (lf 25416264365) (lf 8953903038656608) (lf 25416264365) (lf 25416264365)) (node (lf 117411) (lf 13081975487548) (lf 117411) (lf 117411))) (node (node (lf 27017941639) (lf 42803216) (lf 27017941639) (lf 27017941639)) (node (lf 61692587) (lf 24469072926) (lf 61692587) (lf 61692587)) (node (lf 11546532115680324) (lf 15347303339044) (lf 11546532115680324) (lf 11546532115680324)) (node (lf 8812479994762410) (lf 16243057784880) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7258857692533894) (lf 51211318) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 20899323727888) (lf 27692932136) (lf 20899323727888) (lf 20899323727888)) (node (lf 59089553) (lf 16799286225004) (lf 59089553) (lf 59089553)) (lf 65400551)) (node (node (lf 41759383) (lf 25002275856) (lf 41759383) (lf 41759383)) (node (lf 13081309170838) (lf 26892341306) (lf 13081309170838) (lf 13081309170838)) (node (lf 56988313) (lf 6626912825795596) (lf 56988313) (lf 56988313)) (lf 214297))) (node (node (node (lf 68101) (lf 221527) (lf 68101) (lf 68101)) (node (lf 24337795717) (lf 44060700) (lf 24337795717) (lf 24337795717)) (node (lf 25684700831) (lf 15343538936844) (lf 25684700831) (lf 25684700831)) (node (lf 26511909) (lf 13078728564772) (lf 26511909) (lf 26511909))) (node (node (lf 11278859) (lf 26213891100) (lf 11278859) (lf 11278859)) (node (lf 8200149541) (lf 41451550) (lf 8200149541) (lf 8200149541)) (node (lf 61710027) (lf 14525086070822) (lf 61710027) (lf 61710027)) (node (lf 66969323) (lf 8386962519522364) (lf 66969323) (lf 66969323))) (node (node (lf 19499129481) (lf 52528712) (lf 19499129481) (lf 19499129481)) (node (lf 32664020627) (lf 28499290156) (lf 32664020627) (lf 32664020627)) (node (lf 32940337861) (lf 6625950216243208) (lf 32940337861) (lf 32940337861)) (lf 66975419)) (node (node (lf 21649238665) (lf 8953892301238288) (lf 21649238665) (lf 21649238665)) (node (lf 17066537) (lf 17069305270336) (lf 17066537) (lf 17066537)) (node (lf 114331) (lf 12938336296974) (lf 114331) (lf 114331)) (lf 204069))) (node (node (node (lf 43326085) (lf 200045) (lf 43326085) (lf 43326085)) (node (lf 48059047) (lf 15418152481820) (lf 48059047) (lf 48059047)) (node (lf 17070641) (lf 29972569102) (lf 17070641) (lf 17070641)) (node (lf 118439) (lf 8317002870458404) (lf 118439) (lf 118439))) (node (node (lf 10346576397) (lf 13424767036446) (lf 10346576397) (lf 10346576397)) (node (lf 25412586125) (lf 11842315376680) (lf 25412586125) (lf 25412586125)) (node (lf 14919441935) (lf 16246161070122) (lf 14919441935) (lf 14919441935)) (lf 124531)) (node (node (lf 40708755) (lf 65095288) (lf 40708755) (lf 40708755)) (node (lf 13912597) (lf 28501387316) (lf 13912597) (lf 13912597)) (node (lf 111315) (lf 6909074462504968) (lf 111315) (lf 111315)) (lf 33354305)) (node (node (lf 49100427) (lf 8737289582694424) (lf 49100427) (lf 49100427)) (node (lf 8202774059) (lf 58769472) (lf 8202774059) (lf 8202774059)) (node (lf 58833620) (lf 6626089265810452) (lf 58833620) (lf 58833620)) (lf 204081))) (node (node (node (lf 43855495) (lf 215971) (lf 43855495) (lf 43855495)) (node (lf 6587435529) (lf 34124371996) (lf 6587435529) (lf 6587435529)) (node (lf 15696547384002) (lf 16247765915668) (lf 15696547384002) (lf 15696547384002)) (node (lf 127657) (lf 12942094393386) (lf 127657) (lf 127657))) (node (node (lf 10607664647) (lf 51204136) (lf 10607664647) (lf 10607664647)) (node (lf 50155151) (lf 8949634914874408) (lf 50155151) (lf 50155151)) (node (lf 10892382737) (lf 16247773780018) (lf 10892382737) (lf 10892382737)) (lf 33484557013)) (node (node (lf 24333593221) (lf 21244165136) (lf 24333593221) (lf 24333593221)) (node (lf 32930876053) (lf 26891292726) (lf 32930876053) (lf 32930876053)) (node (lf 31765077) (lf 5992632050796556) (lf 31765077) (lf 31765077)) (lf 206089)) (node (node (lf 25677872783) (lf 25004373016) (lf 25677872783) (lf 25677872783)) (node (lf 8809175004828826) (lf 17483234322508) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 15491736379552) (lf 8316450967156756) (lf 15491736379552) (lf 15491736379552)) (lf 209815)))) (node (node (node (node (lf 83589) (lf 215375) (lf 83589) (lf 83589)) (node (lf 85667) (lf 14589757504540) (lf 85667) (lf 85667)) (node (lf 97855) (lf 15343269451784) (lf 97855) (lf 97855)) (node (lf 124651) (lf 14319194513470) (lf 124651) (lf 124651))) (node (node (lf 27017941637) (lf 13421544225816) (lf 27017941637) (lf 27017941637)) (node (lf 8245948021818506) (lf 12803049026590) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 54891207) (lf 15348377084964) (lf 54891207) (lf 54891207)) (node (lf 25028547090476) (lf 16793084132400) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 10876100109) (lf 48842298) (lf 10876100109) (lf 10876100109)) (node (lf 7932765715) (lf 8952246255009832) (lf 7932765715) (lf 7932765715)) (node (lf 58963) (lf 6624438387743752) (lf 58963) (lf 58963)) (lf 66973415)) (node (node (lf 48049811) (lf 15412515340304) (lf 48049811) (lf 48049811)) (node (lf 16930540702870) (lf 17479744657466) (lf 16930540702870) (lf 16930540702870)) (node (lf 42571) (lf 8316449893414924) (lf 42571) (lf 42571)) (lf 217373))) (node (node (node (lf 18092549) (lf 207763) (lf 18092549) (lf 18092549)) (node (lf 30783392389) (lf 14179318126620) (lf 30783392389) (lf 30783392389)) (node (lf 34275686047) (lf 15346491738124) (lf 34275686047) (lf 34275686047)) (node (lf 117413) (lf 6626916047021092) (lf 117413) (lf 117413))) (node (node (lf 40704651) (lf 24470383644) (lf 40704651) (lf 40704651)) (node (lf 14645748269) (lf 8950595645378590) (lf 14645748269) (lf 14645748269)) (node (lf 10891859525) (lf 16247770634278) (lf 10891859525) (lf 10891859525)) (node (lf 62770895) (lf 8317830725410876) (lf 62770895) (lf 62770895))) (node (node (lf 28089589385) (lf 83532) (lf 28089589385) (lf 28089589385)) (node (lf 8527424074368146) (lf 12531120761908) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8600134121530564) (lf 6696456399899656) (lf 8600134121530564) (lf 8600134121530564)) (lf 130687)) (node (node (lf 7610840062175368) (lf 13764315330584) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 31746601) (lf 33317492800) (lf 31746601) (lf 31746601)) (node (lf 128715) (lf 8316450161850382) (lf 128715) (lf 128715)) (lf 200999))) (node (node (node (lf 51726981) (lf 209261) (lf 51726981) (lf 51726981)) (node (lf 60649127) (lf 19955740) (lf 60649127) (lf 60649127)) (node (lf 35395) (lf 15349713500174) (lf 35395) (lf 35395)) (node (lf 60657319) (lf 11704603792422) (lf 60657319) (lf 60657319))) (node (node (lf 4830535840238408708) (lf 14594742986782) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 12942525941900) (lf 12392071194664) (lf 12942525941900) (lf 12942525941900)) (node (lf 6020685853485730830) (lf 16797527500842) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 64874163)) (node (node (lf 11415071251) (lf 66684542) (lf 11415071251) (lf 11415071251)) (node (lf 15719492133) (lf 34138553396) (lf 15719492133) (lf 15719492133)) (node (lf 111255) (lf 7331424369671176) (lf 111255) (lf 111255)) (lf 199555)) (node (node (lf 9998687764228108) (lf 23125317656) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25685227187) (lf 66649152) (lf 25685227187) (lf 25685227187)) (node (lf 48671) (lf 6907839122527252) (lf 48671) (lf 48671)) (lf 202035))) (node (node (node (lf 9808646663) (lf 210303) (lf 9808646663) (lf 9808646663)) (node (lf 44388005) (lf 58769436) (lf 44388005) (lf 44388005)) (node (lf 15696546595972) (lf 29975199786) (lf 15696546595972) (lf 15696546595972)) (node (lf 29153899) (lf 16790399770666) (lf 29153899) (lf 29153899))) (node (node (lf 9505144613903882) (lf 51206188) (lf 9505144613903882) (lf 9505144613903882)) (node (lf 25546017934) (lf 14591099699240) (lf 25546017934) (lf 25546017934)) (node (lf 13040392721) (lf 16246165788732) (lf 13040392721) (lf 13040392721)) (lf 17075377129684)) (node (node (lf 12389946041476) (lf 22586347536) (lf 12389946041476) (lf 12389946041476)) (node (lf 16791892478100) (lf 27696602166) (lf 16791892478100) (lf 16791892478100)) (node (lf 25473561) (lf 8314800625960972) (lf 25473561) (lf 25473561)) (lf 206093)) (node (node (lf 7824008820894862) (lf 14588952215576) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8740173365) (lf 66649164) (lf 8740173365) (lf 8740173365)) (node (lf 58981) (lf 22053675044) (lf 58981) (lf 58981)) (lf 202053)))) (node (node (node (node (lf 83591) (lf 211285) (lf 83591) (lf 83591)) (node (lf 5262036981152760836) (lf 12392068042780) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8740695583) (lf 15346490689544) (lf 8740695583) (lf 8740695583)) (node (lf 124579) (lf 6696460157996068) (lf 124579) (lf 124579))) (node (node (lf 7047339141565572) (lf 13770107686936) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6588487181) (lf 8738527338591262) (lf 6588487181) (lf 6588487181)) (node (lf 28104297097) (lf 15350793013284) (lf 28104297097) (lf 28104297097)) (node (lf 31871060140) (lf 16795500060720) (lf 31871060140) (lf 31871060140))) (node (node (lf 6581131785) (lf 28505319488) (lf 6581131785) (lf 6581131785)) (node (lf 5516420955041973266) (lf 12392611211308) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 124627) (lf 6906325683415048) (lf 124627) (lf 124627)) (lf 62069)) (node (node (lf 78361) (lf 26881331216) (lf 78361) (lf 78361)) (node (lf 14445081) (lf 28502960186) (lf 14445081) (lf 14445081)) (node (lf 6237280849675981850) (lf 8598062311177228) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 213279))) (node (node (node (lf 9710085) (lf 217441) (lf 9710085) (lf 9710085)) (node (lf 8034428933981316) (lf 47212572) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 66944671) (lf 15348370793484) (lf 66944671) (lf 66944671)) (node (lf 64342725) (lf 6697971986495524) (lf 64342725) (lf 64342725))) (node (node (lf 44899979) (lf 27691621404) (lf 44899979) (lf 44899979)) (node (lf 14641547789) (lf 8739901728136222) (lf 14641547789) (lf 14641547789)) (node (lf 14651005453) (lf 14523744937002) (lf 14651005453) (lf 14651005453)) (node (lf 122575) (lf 8601229849581628) (lf 122575) (lf 122575))) (node (node (lf 28093784717) (lf 17070935568468) (lf 28093784717) (lf 28093784717)) (node (lf 13919781) (lf 25011713076) (lf 13919781) (lf 13919781)) (node (lf 8600133718083732) (lf 7330049980126216) (lf 8600133718083732) (lf 8600133718083732)) (lf 6885977045520137278)) (node (node (lf 14864921995400) (lf 10878095211544) (lf 14864921995400) (lf 14864921995400)) (node (lf 31752729) (lf 15420836846656) (lf 31752729) (lf 31752729)) (node (lf 113245) (lf 12253580518420) (lf 113245) (lf 113245)) (lf 199979))) (node (node (node (lf 10228231) (lf 205711) (lf 10228231) (lf 10228231)) (node (lf 86569) (lf 33317486620) (lf 86569) (lf 86569)) (node (lf 100933) (lf 15346762271764) (lf 100933) (lf 100933)) (node (lf 65392329) (lf 14315952300070) (lf 65392329) (lf 65392329))) (node (node (lf 11839114384516) (lf 42810398) (lf 11839114384516) (lf 11839114384516)) (node (lf 8316454338906252) (lf 12529510149160) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 8389164252632206) (lf 29980392496) (lf 8389164252632206) (lf 8389164252632206)) (lf 16271059509)) (node (node (lf 11422415381) (lf 20438855696) (lf 11422415381) (lf 11422415381)) (node (lf 25414690453) (lf 13768341880886) (lf 25414690453) (lf 25414690453)) (node (lf 126687) (lf 8599298724896776) (lf 126687) (lf 126687)) (lf 203659)) (node (node (lf 9998691925764108) (lf 8738114216421400) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 25416263323) (lf 8739907365280840) (lf 25416263323) (lf 25416263323)) (node (lf 114335) (lf 16237689069588) (lf 114335) (lf 114335)) (lf 198969))) (node (node (node (lf 9808654857) (lf 205185) (lf 9808654857) (lf 9808654857)) (node (lf 87595) (lf 6555859302240286) (lf 87595) (lf 87595)) (node (lf 52792967) (lf 28369305660) (lf 52792967) (lf 52792967)) (node (lf 62773995) (lf 8386822664648746) (lf 62773995) (lf 62773995))) (node (node (lf 38084231) (lf 13425310200886) (lf 38084231) (lf 38084231)) (node (lf 31993711758) (lf 17477328732200) (lf 31993711758) (lf 31993711758)) (node (lf 54894281) (lf 15350799829054) (lf 54894281) (lf 54894281)) (lf 16868812368052)) (node (node (lf 14592727393412) (lf 23123220496) (lf 14592727393412) (lf 14592727393412)) (node (lf 14444071) (lf 33333768246) (lf 14444071) (lf 14444071)) (node (lf 59093717) (lf 6907838048785420) (lf 59093717) (lf 59093717)) (lf 213265)) (node (node (lf 30241275537) (lf 7472851201331224) (lf 30241275537) (lf 30241275537)) (node (lf 8202770973) (lf 8953900622737486) (lf 8202770973) (lf 8202770973)) (node (lf 58983) (lf 16239850215460) (lf 58983) (lf 58983)) (lf 211273))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29845769088a679641af10a867611684561e485221f38532144847e00a8ee66af81ae788858e1689a9669f879e6a84ee719d852210a851211f80a6690809e68a805e1f385324be9ab222b845a31586b26a885861689a7e6ad8eee05789821439e423b945131f38c826af851268a859e7ac45131f385321488c7a1449a7e6ad8eee31186764be9ab21168ecf0578982328cd2a4268eae3de850d1f3c52219d9a8e10a847611c8c7a0279ab67b090a9148c45a115879219d842a1488ca26a58ece6af86a61f34ecf10a9e051f3da4202982a21208c1619b452342b9a9611684561e4867610a85226ad85a26a886961a69a426af82a278845231f39a7e14c90ae6a585226a8859e68a815e33c845a3b350af11685321f3845669f879e6a8859e68a815e1689ab669f8cf23b3de7e14347cf1619aa214898566a547cb3b390ad148c5220a89ea9148c45a115879219d842a61444b74388f69116c67610a84221099a7e6a59e8a782845a1619aa21a5869a6909abe0a89e2236a852214987c61f387ca12d5e0b1099a961089a7e19d842a7829a4202982a21208c16320866e7ad9abd7a2c42269f867610a9e8a1448c7a16384757a2c4266a5842269f842a14c9e8a11c451306b90aa1449abd115c6766a3842a1159e8e14c847611c8c7a0279ab67b0c57268a5e8f19d845610a9e8e31e847611f85a20299aa27aac6966905e8f11581ae6af90aa1449a7e6ad8c4a769909a3ab8f7a7a052fb10a80ae321847d42ac1ae6af867610a847202986a66904eef06b9abe6ad86766a3842a33b8cf26ae9a7e1449e1e11c9ab20279a2a1768ecb26092f9144c5867ac41af6ad867610a8c8211d847e017809e02b80a668a9ab269081ae33c851106bdab6313898222b8d2a42890aa3af8eca3fb8eee23582be06b815e144de8e69f44576a384be1449a9619e86821a198563289aa26909abe69f8532115859e1689e8268a9ab63de8f7e33c8eae3ad8f924268f6e7aa861234a87362f984927afc4ee69c4f733af8f717aec09e1204ca319d842a1a086866908ca26af5eab2609e0f3449ab1615c67610a867a1a086866a89a426af8586328c0a6320848126cc8b603689b23288909144c6766a3842a1449a4202982a261584823058c7a320866e6ad9abe7aa9eba150856e7839a7d7aec4be1848f923ab8f7a7ab9a7e7adc7ba7acc69a6a85eaf33c85097aac512690842a19d80a661584823058c826af82a219b9a8e1a69aa21eb88926ab5ea73ab9ea33e486117a7cd023418b79615d85669f9e823de8eae3e49e9e14c84be6a39ea26a887ae7a65ea314c84be79d9a8d7a0c5327a09a8d7a7c51269082a219d842a7889abe1a688226a85e9b79b9aad615c51269082a219d842a1619aa261598537889851615c5866a8845a1f187ce1f28522149985636a98517a5c6127a4cf6a4388f91615daa219d84b6614c69a6af44b710a9d960a880a6614985612d88ba2de8a660bf44b7310805a12d8c420168e360ce872d144c51269f9e0a7a3c5861a59aa1782c42a19d9e097a2c09e68a80266a3842a15a85726a89ab6792c7ba7925e8736a8df179dc8a618445131449e757a0de7a1429a2a33c85a66ad451314c86966a8859e1689a2a6ad815e33c851279fcf7a3ab8f9212f9a8e22a861179dc6961a99aa279d9abd79ec15e14f850579dc4be19d9a8e10a8c82120802a0279e2268a87ae057853e6ab850679ccf7a3ab8f9279bc8921845e6b3db9e674398f7d798c79a1e89a961ae9aa1797c29a18c4fb33b08fb1796c3a605785522048506795de423f35e5322c80ae32188e5793c8b202b8c8623a5e4b342852d791cb0629e5e434388f7978fcf6e78ed0e63ea5e37109801202d863a1bd84b978cc01218e5e2f2ab872d78ad06e3bb5e274368fed788cdaa19b5e1f10a80ae3218479786d0a2785d0da3d65e13314807e1135e0f1ee9aa1782c6961a086a66a89a966af87ba781cc8236a866e00a84813b9cee63f981ae0af88d54beda2a68c828a08a92f9780cb9a2bf8bd577fc422030849577ecefa77dd0f23ce53c72a68f4243790554e2c77a1d3877e4e247571d587824f15df336a8c6637b4bcf2ec8bce3a18b6e26d500b431900977bcbb228d8afe2b45deb2ec8b122f659c367199c22b4588b622988e2b45de71f89de33998e623105ddf76883f2776c3920164d1322c8a6a31f88ed343cd123438b79775cb1e0de5dd343a9041773c3920615dcb2e48a560eb9dc741190de3ca5dc32e283ae2f19dbf3c990ea41d5dbb256898976ccb0e2ec89fa76c8b4a2f45db723e89c176cc8fa2ec89fa26e5daf3978e8d76acb220de4d1b3d2908243d47d70e187fa1e9437f3468b790dac37e2ab83691f4c7d62dd87d1769ccf23495da30ca838e0fc5d9f2eb83824f356730e583e54f3c83e05d53bf4ef96725b4873e5a153bf4fc93ce1cd93bd59cc7621d2967105dc3160f2416f05b81762de5d9b108879a1425d970a88669764c41a1115d8f02681c1) (ReplayFast.packedGroup 6 0x120809e4bd85d25679aad4bdda2a2fd81ae6a39a320a2822a4bd559f0b084ee69c8bf612f9a8e224959d58fc41e1bf8635444da8e1619aa22278bf60b084be44485ca1749a726ab959f1849e9242b51136a385866a8889e1629a2a0b084522fd84be06b9a320a2822a444860e3e48eae3da9ebe4c0d0ae0309aae4338495435c41e12484961c280c26ab85d268c4bf731b8bf5433cc8e1759ab942bc41e1c184921238c8e0309aba1769a3142ac09e0734ee71719a712fdc5326a38ee62fd4ff343690a13b9c5323b99a2a3fc809e073817205a9a7e68c8d3e33f9aba6a382c212f84ee69c8c8e22a9dfe429de921874ff314c8ee668a822202781d13f9c8ae3158a4e2354eef10a80a61b484813b9c5326a3853e3289a7d3b2c53234f42c36a3842a0b085323b2847a0279a2a14f857269f8ca26ad4ecb0b085326a38c7a2fddab615c854268a9a7e027817207348134388fa50b3c88a1e688110b2cfae4368f810b0c2ca6a882c26af9a8e2278eca68a82ce3b98bea2fd8c566ac9e1e4be858e69f815e1438f7a3ab8fce3c49a421b18eed3c4da2a6a881ae0e988193c3c0da2b44ee70b38c7a3b29a2a6a382ca6a8889e0b09abe06b842a3bb8f0e115847e16386c669f9a42108815e0e9881a3f38fd63ab8ebe3de90d21438c06372cee63724f0f3b29a2a6a382ca6a8889e0b09abe06b80ae0299ab269083a6293881a3f58ebe4348e3e3734eef0b38c7a0b282c210a9a963bb845611d80a61ba4eef10982ce6a382ca6a8889e06b858e3bb9a7d3b0c0e22b442cf3c392fa02b88b26a382ca6a8889e0b09abe6ad8c6e3128eca68a81ae3b088ee29182ce1b19a963688dca43390d23ad8ebe3e58fd6206819618642cf2919abe3129a420e98072206945e3f58ebe3c490d20b387823734ec33c392fa6a382ca6a8889e0b09abe6ad8c4a3b29a2a06b8fe66a586c669083a62068ec23f64fe70b09abe6ad8c4a06b8da23f990a23af90d23f44fe70b09abe6ad8c4a34c4f0f0b09abe6ad8c4a3b29a2a6ac89823c38ec33b090a634c4f0f6ac8eca68a9ab60b09abe3129a8e0b29aa22278c6e06b8f0e690842a029847e1b19a9636890d63f4ce3e3704f0f260807a22b8c4a0e98a4e20688d67898fd53b2da8e0b29aa222781ae10a809e115858a69f842231b847e3b29a421b19a963bbc79e7a09e562054ecb02782c26af8c6e3b28ee72918a4e6ac8ecf22c88ed3b2da8e0b29aa2227809e11585a60b09abe6ad8c4a1629a7e33c842206b8eca349909a4288eae3af8f7a3c490d21438dce001801a1e082c53b2c2c26af9ab63128cf26a38dc7349861211cc512427445710a84550b2c42a0b2809e167845731b84790b2c4561ae9a961b49a420b09abe06b9a2a01c84727879ab222b8c5629387ce23582ca2609ab631e8ca33428d3d0b2da2a11c9e1e6ac82c26af8c5611586d2690807222b8a4e06b86ba6a587ce235829a3689a8e69f8ca23ab8f0e3e490ca0b182ca37181961e0877e1834ca305784561b49a421ae9a960a682c26af8da210981ae6a38f7a3e99e7a143863a7988cf61bf9aae6ae85e269c47cf0a68da21098fe63fc8eae3b08fa63c590d61f3863911cc4561b49a4201c86ba6a5829a0b09abe368842606b8586168846611a9a7e6ad8cf20578c4a1438f7a3e08eae3af8f0e42690ca3eb863a11c89826ac88b223b8a461f3cdc61d682c511ccd2a6ad44570b09abe06b92fa6ac8c561158c7a6ad847268a898258f85861169a7d11cc42a027859e11c445b33c84223b344570b09abe4be9ab231588ae10a847611f858616785a201780a669f9a2a6ad9a42108815e33c8982293850e2358f7a4388fe50b0c42a32084560b09aa21b5858611d42c3115845a163858a68a87ce0b0851632842c306b9a8e1b786ca6909a960e9807222784260a688123f38fd23f58eae3ad8ebe3e98f963c49e5e18487520b04ca368a9ab606b92fa6ac898259e47cf115845a1629a2a1639ab632081ae6a3842a1e487ce4be847e6ac802a2609e226a587966ab85d268c828a08a93011f3da2a6a386ca6a5889e1e59aae17485c668c828a69c822a13392e5148ceea144d0e63e5445b1158c8206b9a8e10a9e1e11d847a1b786ca009805e0279a426a59a2a0e9889e1169a2a6ac9a8e10a87921e5852e6ab8d0a1748eca6ad445b109829a2048fce3f58eae3af8fa63c49e5e0b08752567445732081ae6a3842a69f8422115847611e86de1b286d60279a426a59aa268a889e1e79e59115da7e1088c8206b9a8e10a84561449aa216e845a0279e8211f8f7a3e086de1b28eae3af9a426a58f923eb889e1869e5e08886f61bf9a7232781c200d84b9144da7e1159ab633c84221b5859e4be9a2a6ac815e2608c4e328445b69f8c8210a87ea1e785ba6a5809e1b2847d115da7e320842a1689aa211587921e79a961b29e2200a847d115c5a668a85a26a89a7e10881ae6a3845a1b78455116c5a668a85a26a89a7e1088c8206b9a8e10a847e)) (q (ReplayFast.packedGroup 6 0x3258c4123fc8fe0164dcb33d9d99301cf5614486112fdc4360059a6214c856214d856668a9a7e6ad817279248ef0059a62017808601f9ab26908a6a0a882fd206cc720059a62017808601f9ab269088b229a88ed1abc41a31686ae110478b33b8d25140cf7a3da850a1418bfa0038495122c016698853214d852e69f44631369a8d0e7cd3631042cf005867e69840e303884b90b0c0aa34440170b084ee00541af0e7839a01640171189a7269f84222fd82c212f81ae31b848a0059a961bf84923db8eb63df8faa0b39aa21e7963e30185090b3c2ce1189a7e1088bf606b842a3bb9a420a6863a3018da21439abe05786d67ae9a290b3c46269f84227a0908e1e7815e6a8859e68a40170b084be69c80166ab87066a388921189a7e108848a1248f6a3ab8bf67a8401731b9a8e10a85021e280162279aa21ae848217a809e4bd4017140848a005846269c9a7e2fd82c212f81ae6a38dca6a8963a11786c66908eea6ad8cf23b98eae3e48fce18382ce2064eeb362878b6ae9a8e11882c21e28bf612f9a7e69c848a33d9ea63b9c4223da8f7a1258ebf003850d372c6ba58e478b22a9a8d140c48a1189a7269f84222fd82c212f9a8e1409aba33d878a124849677f86f60039a321438f7a3df8eae3ad8f9242d91122279aa269487ae0f7888239b8d4d1e2c46269f9aba33d84222fd82c212f9a8e3da8f6e3ab8eb63e48f7e143815e68a859e1e245031189a7e108959e7a08dca1408ee5372c46269f84225678bf61438cf23629ab5300d0e63ba478b79d9aa1122c46269c9a7e1089a8e2fe8c023239aba1e28dca1bd86fe12287066a59aae3b98f7a3e08eae3af8f923ae91122279aa2167966e68a82960a8815e00780726904ee71189a7e1088bf63c44dcb0b0878a69c846269f84222fd84be6a38dca003815e1239a2a3da859e3ab9e066a84dcb0b09a723239aba2fe846269f84222fd84be6a3850e3de8f7e3ab8eb63e48f6e12380c2614478b69c8c8e6ae8bfa0b0846269f84222fd84be6a3878a027845e68a92f605785ea1439e726ab478b2ff82c231b846269c9a7e10884be06b842a1208dca1e29aa21ae8eee6a59a42615829a0038ee51e2cdca0b09a722fe846269f84222fd84be6a3889e1e2850e0039e96123478b6a3889e372842a0b08c6e1209a721189a7e10884be06b8f7a3df8eae3ad8fbe3db878a123800e6159a961b28e3e6af4dcb1188bfa69c8c8e6ae87066ab9a7e1088bf63728eae3de8f1314381667824dcb6a3842a0b08c6e1209a721bf9a961ae9aa222790ce69080162fd84be3e48fce1838f120b3c2220e981be68a401759e9a96005802669c8bf60b084be6a3842a31b84821b186ba6909aa22279e563de8eae3e48fce18382223728c8e6ae82ce68c822a0749a293c4da8e2278bf606b88190b3c46269f8bf606b9a8e05a85ea68a9aae0e982cd372da8e59e9a96009842a00582c231b84821ae9aa222784622fd84be7958f7a3ab8fce1b19a423729a7269f9dfe68c816a3c45e5737281521189a7269f84222fd82c212f85061439e622fe8cf66ab9dfe78cdaba782c5ea68c4dcb59e9a960058152009846269f84222fd81ae10a8f6a3db8eae3ad90ca3df850e2fa8c0633c9ab631e84821b186ca6908dca6af567b00581521189a7269f84222fd81ae59e8f6e3ad8f7e3ea8506143879e3018cf26a89ab631e8eee690829a1bf863959ec152615846259e58571189a7269f84222fd82c212f81ae2fe8bfe1438f7e3e08eb63af8f6e3eb9e09005c1521189a7269f84220b084be06b80166a5908e3df8f823ad8ebe3db8fae6158bfe782c6fe78c848d615c46205480166a5908e3df8eb63db967b69c9a7e10882c212f86fe124508f1189a7e1088bf67a0850e1e78cf26a885a26ad4017054846269c9a7e1088bf60b084be6159e0a0059ab616e8cf205a850e68c817b3e08f7277f401778298566a882c21148152011846269c9a7e1088bf612f842a1699a2a59e84921259dfe1bd801668c866219a817a1e48e621f78d9e36a850617a9abe3e09aba3af8cf64238c0a3159ab23389e5159ec2c21189a7e1088bf612f9a8e3da8f6e3ab8eb63e48f7e7a0850e1e68cf66ab9aba17a9a322279679782d8566a881521189a7e1088bf60b084be6a38bfa1438f7a3ab9e073e49e75615c2c205480461189a7269f84222fd84be6a385a26ad8cf21438f7a3df8eae3ad8f923db966e1bd84921238c8e0309aba614da3217a9e9959bc2c21149a7206b9a8e10a86621eb9aae224870659b559f3de8eae3e49a8e22a91132fd82c212f86126a350cf1b186fe6a54ee718e9e3e12344630b084be06b9a8e444959e1188ee622788926a89aae3bb86d61ae9a426af9a960a68da2109985269c86fe18e8faa3ad8f6e4338491614da8e3b988921719aad3b9d8526ab8ee610798526ab8bf60b084be6a385d268c9e964c058536148eae3da82c212f90ae7af58532fd82c212f9ea26a3567b08a860d567d11210a8c6e) (ReplayFast.packedGroup 6 0x7b1cae627c8bc53fdca363fd4f4f3f88f4d7b0c8721c94f1f4378f1d7afce1e3858c41434d0da4345e4b35d89b53cede4a3ce5ebb3968e563105eb701181cd7acca3e3958db57aacba22798bc5791ca367915ea728d8a7529bca3629b5ea30e187f60ec4f1b3c98f193dfc3820c38f7e0f25e9b0c39aad053cbba21f8d7a3a4414b05280220535e8f331959d7a2cdd63788c417a0c2b6690ca2a6904f4b18a8f4a1f590823f25e7f19087d179cc62a7515e6319087d9357cd5e797cd6a3105e572c88371792d0f241c5e330cd83e5783cb224c05e0b0e481f60f850ef43c90ed780c2260eb5dff38883366afc6421c95abb14a8c416adc85e0cd9671218c4ae1cc448b21884896abcbae20d838a0f25a7f24a90434109a7343a9001411d0de4115a6341090ea3c65a5341090ea3cf5a432969a3341190de3ca83b158ecc923a1559f3868bba32c8c423968d5e3a153030c98371435d0823d24f2743a8f2542bc32638c87253e9c3827678f7f0ec8f7b3ce90f23c84f6b0c796713d6cbb27804ee73868ebf3798eb32c18e4932bc3920f944470218445301c1062fdcf6a4388ed11a2ccae32a8ad1122ce5e118ce323a240e310b8cae03842cf0749a960059a621069a8e12282ce14c8536159856269f9ab668a8d0a05c881a690807e1a2829a1188bf61128f524388fa618f8da26159abd2fdda8e0059a620b385666ad853669f85323428c4634f4bf33188d3d206c09a07345131478c410b3c2ce6a38bf66ab801669884da2248c0614442cf07482ce6a5470b05c81bd18bcf7e4398f96186448b6a3801669884da6a381d26a5862e68a801669885622069a8e2fd9aae0749a961e89a7e12285ca68c862e68a822a0059a62158868f3d590e63e5861518bcbf66ab81d26a587a269f87966a887921648825122cbf66ab81d26a587a269f84321e49a8e0059a621069a721c284c21229a321769aba32384923da90e23d4862e68a98526ad8c52159868d18bc01669885623af448b6a380166989a7213081d26a58bf66ab870a1e59aa21e89a7e1e4841a07580c217f848e3458f6a3db90e24398f523ac848a144862e3b99a2a01d81561118bf20074ee710c8172164852d122c4320059a62158848a05c9a293afc1d26a58016698867e1318511344c41a1e8854e7ab4bf72fd846300584626984bf70749a960059a621068bf669c85c617885de6a39a7e6ae9a3214d92f63e090da3d688191a3c1d26a5801669885121a39abe1a29a42106844601780867834bf70749a960059a62344867e2fd9a7e0059a6214491123d49a3243885ea3b99ab9344cbf669f801669885366a34bf70749a960059a6210c85d66a39aba32390d63da90e23d48bf6158855e1599a2a6a89ab61ec98512fdc1d26a58016698881b19f85130059a62106843e110805e021807e3169ab26908d126af41d30059a621069a8e13681d258e8bf62068f524388f6a1449a723af9aae3de9a7e174930268c4f7b3af9aae1449a72074963a2fd881a3d490e20059a626a384da3b9911278c4ebf1449a72074963a2fd881a3d490e23de8f6a0059a626a384da106870642b84921239a7e2fe8ebd3f5cb1a39245131449aae074963a2fd881a3d490e23de8016698841a17185e2177959e69f4bf76a38016698855e2fd9aa1144da8e22481d258e801669884da10d841a1449a7e1729a323f59a2a6149ab6314856618485021104fd7074963a0059a626a384da3f558533428172166852d144da8e22481d258e801669884da14d85113f5c56208a881a23bc50218345133018819140c5123d541d30059a626a387920749aae22488ee69f87ba6a8869215785023d690da3f588153f3c7063238fcd23bda8e0749aae224801669884da14d88ee6a88c0614048ef0749aae6a3801669885362248792136841a23b881a3d48f5643890e63de8f9679e9eae1839a2a6ad822216a81c923bda8e0059a6214d84da10686761a786a26909abe23b98521118f524388f7a79e9eae1429a2a6ad8cea16a985731c8d3d614c0166949a61206c5026a880166989a8e136985261545030059a626a384da1a48819074c7920059a626a384da10687c61eb9a7e6a885361a4881a3d490e23de81d26ae8cf614241d30059a626a384da6a8869269f85362068f52438841a178850269c41cb07280260745d9b2c88375694cc5e0b09ab1615c016698841a110843e31688ee6af58530059a6210686c21af9abe6908c5a01f844959ecdae2b4566f2b3837558ec016698869e1a89a424339abd56ac98234a50cf10d90cd3b9ccf63b9559f6ae9a324bdccf6423481b0059a621068819444c0c210691121258be62fe84423ea908d444c41a3da8f6e43890e63d48f7e1108bea423481b11086ae10f8c526af881a6ad4bcf2a98aaa2f34fdb42f8fd9433c2a21b39e21423c1661434ee73238ee53fdcb9a29d4fcf10684c612448d722b89822354fab7908f513c4d06e3fd4eeb12d8f513add5ae56a87f650f4eaf))) (q (q (ReplayFast.packedGroup 6 0x809c1d609360232ce8989807c09a06f601b21c9f51805ce2a1928db5804cc42803c95e35889b5802c3960fc6007023813d800cd8626f5fff24a90434108a517f4c32e7f450ff3d0902e43f5ffb7bb8e857fdc8f62695ff302588e17fbc16a0735feb2c48bd17f9c30e0e083c57f8c8c27db89867f7d01a4125f932e388c27e49f6d69cc91e69c89857f6c32a0165fd72dc89c57f4c6460a94e0331f88e537dce023058df57f3cb122f848ef23b9d917f2cb3a2695fc70ca82a57ddd05240f506321c9f753b1cec64185fb72c38bd17eacc6a2395a63698834d7ddc49e17f5f53127872d7b5cb9a2bf8bd1268c95a2685ec71b184ee1ca5eaf2e29e217a0c6421c75e7b29b9ea60ba88e5796ca6e792c0aa2395e37127871d784cc6a2375ddf2e68bd9772c08e0258a710cec33a770c0ce2b450ff2e99fb543ccb0a7ea50eb2c89f99439cb927d44f7f2eb8f7d438cb927a047cf1a187cd437c42e78d50db1089e59431cbbe77750c328a9dc92e8cba277050bf2b69f75116c55a11650b327f9e49427cbb67b5508f2e89ec5111cc5e111441f107908d235cc4e23547571de8755425c42279e50931089ead420c41a78443cf2eb83cd123c41e123463b109863918dc42618d463f109863d18cc42618c44971078495124c41e124450f108850d141c422141450b1088509233c8ae23348d322b88d1110c41a110444f106844d269cba62694a5b28a8a59294ca2a29443d72eb83d50f1cbae0f143d32eb83d139fcbaa39f49af2e989ad268cba626849ab2e989a9112c41a112443f106843d3ccd0823cc401f436801d3b6d0da3b64feb4398fe93d5d0e63d5506f439909d406d0c64064f074318f053aed0de3ae505b43a9059404d0ea404505f43c905d3f1d0f23f14fdf3f790c140ecfde40e4ffb3f78ff93bdd06e3bd4edf41b8edd422d0be43f4fc342f8fc13c5d0be3c55067438906541ad0e242c4ef34388ef1302d09230250674228c09418d0963024b3f41a8b3d417d0622cf505b4198b3d2a6d05a2a650574178a993aed0562a6401f3ae801d126c41e1265fc30c583cb2eb83c9788caee2f1cba22f153cf2eb93cd58ecbba58e5db727f9db532bcbbe32b4fe70208fe54bdc4224bd5daf10d9e216a5cbba76b448310a848111fc42a11f48df22c88dd23ac8b223a4db728f8db50a9ca420a9447710a847511ec42a11e44bb10b84b92f7cbb22f74bdb2ec8bd92f5cbb22f54bd32ec8bd129fca3629f4a7328d8a7129eca3629e496b22e8969238c8b223848e722c88e526ecbb626e4be32ec8be1242c8b6242452f10c852d26fcbb626f49b72ed89b5270cbb627049c72ed89c53a5cbba3a54e872ee8e853a3cbba3a341d30749a9519bc43619b467310d867119ac43619a466310d8661199c4361995d9710d9d957efc32676a43ef2ef83ed0f8cbbe0f856732ef96710f9cbbe0f943eb2ef83e93a2cbba3a24e932ee8e917c4c85e7c45eb33899eb1614c4326145da32ef9da17ddc9ea7dd5fbb3959e8d0fccbbe0fc5fb70f18b3a2695fb3022813958ece2e58e4c973258ce57ebcb9a7ba414f386814d7eac3720de82d67c05e0b2ef9e097e9c9362b44ff321783361c94fef3fc8fed407d0824075fa323d9dba2489a7369c90117e7c3260dd5f9b3868e4a3759e8d7e5cdba3925f93410891d7b7c31e7b75f8f0fe83717e2c3fa6ad4f6b2ec83fa3da5f0b0b99f097e1cbae0c383c97e0cb920ad9ea17b2c9da7d75a9b10a9ec9401d0de4014a5728a82b67a89dc62954fe303f9a993cdcfe23cd5db735f9db57c9c87e7c95f7f1b683713ebd0da3eb5ee3394884e7b85ee72ec83fe7b95f7b2ee8d763a18ac60829ed57ddc0fa2308929118cbbe21e84617dcd0263ff5db72ef821a76d5f6f28a8a557dac1960ed5f672ec8bda2f49f6328784057d7c8f62495f5b4098ef91c8cb961c85a432e49a417d5cb223925f530af9a417d3ce1a3925f4b0af83b13b1c01e41b8ec57d1cc623105f4304d8a1a0a441772eb885605d448b2ee8489792c8fa7925f3f3c98efd3c2cfe23c2502743c90257bdcbb20fe9ef57cedeb27a35f272ee9f257cdc9e22e28ba22569f2e3be8f0643c90c6409907e2698a822f15f3328a8ade0af8dbe2e48a597cbc19627582517cacaf203e88f627789257c9cd7a3a35f232ab8ace3925cbb2b48cda2425c5f6a19cba1329c5d7c7c20210541f70c78bbe0fd83e20de837207d82d27c05f1b0ad83b129dca3629d5f170ba82da0165f132ef83360e583f17c3caca2b187251c8c1960eb471f1c78ace1c85f0b0c98b0a0dc5ab72ef9ab57c1cbb27bd5e332d48b4278c5dd704d9dd57c0c12204580597bfca2a2308a517bec08a0715ef72c58bd9360cd827bb5ef323d905343c90522a65eef3898e2e3105eeb2ec8a122c38bd140cd0c640c5ee72878bdd7b8c62a1f55edf2ef886e59c4a770b98a756aedde26ae5edb28f8b796aec85a1f687de1969ab97b5ca0e2705ed33888e497b3ca920d35ecb31b8475) (ReplayFast.packedGroup 6 0x87825e60f5e07030849612d9e055cec26263856f3896986e649859a651859205c85322af8bba2b08bbe14596f25ce994a17585ce64e99161cb8706548573b2ee8bbe64d853233b90ba64585c664e888a55856f3649994661b81722ed8bba5bc973a577a2566528cee42e991617298a2078899e638a2724c850bb2ed8bbe42e62572ed8bba5ce85da17398a207898e24c8827613e56f3651993661b8bb62af8bba2b0a25689d994a17585da173993a6289916212888a030848e12d8f9218381e21cb96f189dc1722ed8bbe33ba27664590bb3238d4e42e906a3dc8f92125861602d80c2088821e62862772ed8bba17185ca127993a628884a5bc98e2078899e4c4a27309f994189bcc8e88855bb21595b989ac37610252f32d78b5a4bc625b114a256896a261899cabe2a8a25d898cbb258a625f3928cb27a2625b3a895f9884cde688462572ee9635845cad68456253310a24f3598d1d4bcc6421f852eb4bc92ea3a892e5892c6fe5726247031821d65bda1a178996d88bccf619d85322ed8bb22b08bbe2a8a22e057822208a823e143840e627983a3e080c6785821e009a24263886d2114837204e624301d843d88fcbb22ef8222103991188ec6961a79c9188dcb1a2c8814588cc06a764622f057a22b33da2271859e66143452314881a5888c6167a4849549acbe62fe8d29499d26a4998059887cace3a185e23a25c7736a8669715c08a097a1cd6f2c69e1a09c556e5db966f2869e71d5b9719f86826e54d6f35b890226d621b2509ff1884cb220b9a21229e60f3275a0f13ceca5a77187212a0ca822a48bc63ce83c9885db0a716857e74762130c98376883c09631a894223950ab16290a9882c58e876620700b804a06f6183279a181880c6f20a88671878e2028789afa1539ae5878c55a87862036cb9c8a1529cf987fe1fe154857671461ff6c085466bb61fb00980460bc61f7008803a0bc61f331e847981acad681a43032b5830187bc7fa43961eb065825911dcc8211d61e77219b2a1589d19878c57e712614b8528f3d76fddbe0ed61df01182fd6f3dbce71e86a66e15bcf1a8869e6f361db31e84752cac09a0bf43bf2e5819e0ee43ab0ea8b2a0ef61d73a38e9238b9eb9874c0a2873c16a07061cb05c81c1871c0a602b8a712cbcf4640c8f422eb81e223d8eba2cb89a5870ca6e7a980aa0bb61bf2d38b521f761bb14585b186dcd7a3a48e8e2aa8e2e2d38a727a98c7e7ae61b3258805986bc9c226f8aca2dc83f186ac09a0288a71776e19a0fb83ea0cc9dd9869deee3a441ff07e81fe01661a3049811a0164d833a28d823a3618323088f62e0a181867c3960fa619b0e3832a0f94ffb3fe88cd7f1c38e7f161974f4862a4f7619302281c1863c1962309ad1862c5161f45fdb0cc9fd94ffcade2bc93fd861c2020fb5ef32e99ef1860ddba405a17f401891d402cb0e2858be12a6d00a2a65f870e09f8585ec96a2de4bdb2ab8bd985be16e85fa17a73785766bd617f14d85621579af985ec5461529b0985be16e7169ae21549c4585be16e6b7856a712617714d85661579cf985cc5461539d1d85bc53e14e9ae573bdd266c6855273b616b0298c82120616702a8ecd251c20a0a4492f251892e2b454032b58ae22b69401858c2060f8615f2309f6d856cd7e26d61572818bdd854c5161f7614f1498c41799de663e5614b3c983b5851cd7a3a461433cc8fc90c0cf3a84542f70c0802a0bd613f27b81962e8613b33795a1780ccda5945a630c383822b882b62e49a62296903e4139df63cd9e020f161374178f217f8cada7f861330f29a52296612f02781bd84ac17e016612708689c5848cb4a2f4611f36a8df9846cd5e3a15a9735e9a95095c0fa09561172e08bc5844cd7626d610f2309d61842c4aa01661073a28e927d38e5a3958c923198c41840deba3a160ff12884f9814ddf681460fb33f8c41818c1e281889a983dc52a1f760f3078824d83bc1e20f160530e2a0513fecffa3d960eb31d88e5839c8c20af90c1835ce863a28d4220ba0d626b60e30e08175837c3820f260db2428ad17f7c1e27fd4a532e39dba7f78a51835d0363d383cd834cf2277d9026819e0660f160cf31f88dd832c32205060c73978e95830c3260de60bf23e89b582ede0a43c60b70e083b182cc95a41760af3858db582ac0a223860a72b38371828c1e20f3609f23d89a1826c3f2825c20e0848059824cd46371608f3ce8bc5822c1320da60873868e85820caa62b28375335ccd63104c873218ecd81fc9ee2f1607b1b89df21bc60772b3837941fd03241f60730c7837981ae06a296606f7dba06b77490762f160672a489a57f0c84a0e29fc1818cb3a0f15ddf2bf9ddd817cb0e2848be1816c87a0f9605722f898969fc8c22e39a7e7db60532149f85813c0a2239604b05a81c5811cace0f9604323d81e281090fd698da62296604340189257b3c92a2498a4e7b3603f38c887a3a5603b264a0374068f2d80cc86e80bce5e3a2602b40c8f45)) (q (ReplayFast.packedGroup 6 0x4ba412324f812219d8532042a2423d58f9610e818a16d87a214188891e8c0e619da2423d4881279084b62ec8ac22ef8aa265e98321e8a26a63c493f048867614c810a8908f623b78f523bc84b601d881e24f971a674983a656996e17298a965bcbb22ef80ba08981020cf840a63c583b02f9e0553fcbba2ef888217186f653f99595c6d71a17599bd5c6cbba17685ce62a995a05580ba08981e653f885620f8d13212971924fc12219d8532042a24208f8d11048c67614c810a8908f563e58bb62ef893e60e81220548616088a246616583b344973b2ec8bbe088840e60e4123042818a10e8122348853216d893e1469739616cbb22ef9859644cbb22ef81a6616c22208a840e627573b19da2423d89e2a01d8bb62ec8bbe5ce81a6088822a103a246627573b19da2423d58f9625f89825cea20e682573b2529e9524fc10a01d867614ca2423d89e2a04899123d484b62ed8aba2af8bb22b08aa2611997a5ce985a25f898267299c224f8a220a098f1616cbb22ef985a069573b003815662a85da172973a6745913348843a371c18a13f85b5048cdc6673810a3719092057867614ca2423d89e2a01d8aba2af8bb22b08bbe2a8984664481a663c840a103812204d8282672897a83a99c11e8c6761b686be67599b21e886fa3688635644cbb22ef985b088840e63c51131c18491424d9ce1659979371c67614c810a8908f563e58bb22ef85062228d12088840e6434d133d58f9614c8615222c5321659911141c67614c810a8908f563e5850679b85328908f563e5a2811a3cbb22efa27d141c10a057867614ca2423d58f963d49e4212d881e2ee8bb22ef88821bda22e1438bfa1248616088a23e10385e2639410b14c867622285060428dc616a85924248f5212d9e4234498321a3985a6689a0231198b244492f665b583365e9a0e66f468f14c85aa4248f563e58f5279085926448cf21438166054861608881c2008808a1a39831644cbb22efa275344c6766448d1189dc616088840e63b591319d97ba424c41a111843e110807e31690915eecf563e59e6d344d846673997a3118c5233c98aa1108faa3444dc714c987a3718f563e5a2751a3cbb62ef8152001821e10f82221a34d13059850d042d91261e991219d888a14c806a10f8f5279084b614185aa16499ce65e9a0e66f8cf2314867601a843e3d987ca3d88ede3d49e422ed8bb2143800e34a8d1266c86be632834a042810224382225ee8a22672591319d888a14c806a10f8f563e58f5212da27689ea2821858bb62ec8bbe0888232103989e05a85ea177821e64498e602d9e058a0cbb22ef861689fc222103990589ec67601a843e3d58f963d484b689e8bb62ec8bbe0888232103989e05a821e02d80d66398706123627b226860d89dc5321858bb22ef8222103986989cc0be126622b2ee8bb23a7982f3a9982156ec8a66794c472ed8bbe05a982d1abd96217199e5141c53222285061ab867631195ba88a5093314909188ac53222285061ab86763118612141889e2ec8bbe1039901859cf661f28d257a5cbb62ec95ba288589333d850d5eecbb62ec89ee27589ea5ee582f097a24556ec2221854c4710685323e68f927859e42111843e110800601a807e3118bea3168c52424859a143999663199ae29aa1651abc50622285321ab4dc710f8dc611046af620867656e8dc61ab843d371cc5a6268c5e624806a01f982e371986156ed88219d84421abcf563e59e75141c506222853219d99ba66f95ba65e86ae3d484b67909a0f68399d217885ea656911262a5a0f33d92f614398aa00385de5cede0665655bb14199be61e888a14c867616699ce31484423d484b617485c617598aa65699d2372c0c27814507141888a14c867661e859a6738c521108f5212d8dca656870653fc4921238c8e03099d217698a9372c53219d859a6738c521108f661f285ce67485321e2450b2ee8bbe53f95ba5774507222853219d99ba65e879a1ab8f5212d9e4237299d214285062fe800e059849662a85e665646af1068aba2af8ac22a8844610f86ae670807e67582c2632509361698de6879a0e371ca6a886488b896986e222909265299266478d8a6518cf214c8bba2ef88aa1848f9a3e48f72790850a143800e05998a217a85e664e8dc66459562212848d424d0923508bb62ef85fa17c816a035973a087509364799267a585de628816614c8bb22ef909288a5e9714c99262ee8bb22ef99163239e9620788821bd849212d8f92185909308890917a5cc8e64985322ee8bbe64da2721e488a622086f67a5849189cd91e33d85321429e423e49e7664d62573659941781cc8e12556f32209939424c40e6384dc764e88922af8ac22ef86123e49e42424885221395027d49519222e25a61b8532164859a64d994664996f2222991617385c66528e7a64e488b89598a289c994a175993a2229e062f98bfa37162733239e05895c1722ed8bbe17485da64e994a2228c8e1848f9a3dc849602d80be) (ReplayFast.packedGroup 6 0x102840e1c986ba1b086be7a98376886828209d8592222970655288525dd488b22284da672897a61e488b61b897a65045932ae8abe2b08aa264f84da670445b0b2882e2ed8abe2ec8ac22ef8b422a8859210287261b086be7a98376886845a103828204d884620e953a54c953654a952e27688c2682445b2a88ac22ec8bbe1028376116828209d88922d08aa27a98bba67598ca67199ca61e8a4e25e97dd164c89a63c445b2ee8bb22ef840e63c860a4b888364c842cb2ee8bbe60c82ca141844f34495610b2d8322ee8bbe54696da01cc8525ac400b2078bbe2ee8fda220810a14c86760b28072222992661e85aa16499ce65e8c5211398621bd85de178871262a99d200299b1113c07261e859265e85aa67382ca649881e2ef8bba220810a14c867611699d617785e21b698aa67498ca11392f5222c10a1368889113cf827859081002cda24bd8f827858fae113800a18e488b3f680720b2810a14c986e16a8592651991e2228c4a61785de17898a265292f63e387ca769488b3f682ca207807261b85aa65185926478bbe2ee88821bd810a14c8676116995217785e21c486da628994a64b98ba4bd829a3e08f8e3eb87ca18e8bee76940730b2881e2ef8bba22086f604285322ec92663ea845a17785c61788712424985a65498a2647994a13986da05992f660f98ba3e2807278a991288398e264f840e25e8889616c4da042509314c867664999b2675909262a99d201d86da4bd98ca3e0829a7858fae11390df2fb86393eac2ca2078bbe2ee8882042867606284be14c986217785c6178871212b85b63ea985a13698a2652992e647816636892f63e08f8a3eb8ef643781ea267a2553ead92665e98aa674807631692f63ea844d618d85e64984c6656585f13384da645526706282ca2078bbe2ee88820428abe2a88d2216d85c61168dba161ce4a205445b2af8ac21ca86c25ce99d50b2c81e2ef8bba22086f614c86762d78b562af8ac22d08aa210a846616185a21ae86d61b4859e1ca863e0a99ea617884aa061805a22c82ca67398ca675987a49999c50b2cb422a89ea60b2989a66b9a1e6848c4e11642cb2d58b5e0618ac20a982ca63199a261d9996499ca4e26092650b2d8b2622987e61898960b2985d62cd9de68698de62c82cb368829a4bd82ca18e588b0578cf21438f823e28fae78a988a01e8982644588b67698d6368829a18e4fdb0428aba2af8ac22d08aa23f6993a16185a21b586d216799be6639a026819ea662284e6312984e116a21a67f4fdb3f68109639d96661398bf32798af03284b9627ccf21434fdb13699bd3e1c4ce62f48172ee8bb2205a22a6098ea260648172ee8bb25eb979e3a697a51e6d2f63e18fda205879a1e799be1c499b15d5c4ce639573b13399715c6cbb22ef840956ecb5e2d69e6153fc08e050493f58c8e9a58a488b0a099411abc226175c0ba04044a3030a26d048cb422a886c61b29ea5042c1221288886128a25a048810a062853219d85ae145888a17585d224f94fe227993662b95ba1ab54ff64994fe3baa24156ee2423ba8dc9222d71a1284887224888666e44a357e888a8968122042818a14c86762ec8bbe16b851614695ba515840a10d8ac22a881320dd84fa0a882de12784a219c8c3a01655bb2ed8bbe63898f28908f563e5860e088823e616a2465ce488b22295fa2228bb25e7888a2ee95ba5eb56f32b9975556ec88a3a68cde5e9488b0488b5e2d696f222287da56e98332ef9832545c846210883a54558332ee8bbe60c96ba20d952160ccbba2ef883220f95455c6c12256ed5ba66f56f38968122042818a2af8ac21c9872a17185ad515cbb22ef840d222cb5e2d68bba2ef888a22052eb640889e63c50bb2ec8ac22ef8aa2102840e0458375300c042310493f67d889e674488b14587e11e8c8aa66e468f09a9f021468185142cea258a41e75158ea2518412304285322af8bba2b08bbe20781e6048845216185a21ae95fa18f87261a3850a20d883a542468f18f99be18f998e680868e0578cf2889463f2af8bba2b08bbe22085de1ca41230798122042992618f993a17a85d2652a22e647463f048992622a881e04881e6649810a062863e64785b688b8d8a652463f14c8bbe165851a17285da65199166528cee323861242e8f9a3dc8492141c8562139525079c10a04887a26288156207853219d8bba2ef9926141985a000800a01c98ba22a86da1af860e654992e3e68f923688fae3bc863a18f81e61bd884a5bc47a311486d689895fa2a88abe3a98e4a58c4507141812204285322ec8bbe628992660f815661688aa1838f9630098e2102840e0a0813604c994257895f227981a5141c122042853203987a205582261418ed63b78c023e881a6222992622a860d222c10a2ec8ac22ef8b422a8846611a85a21b586d20dd9ea61028ece643898264247a30488bb22b08bbe2a898a21b48376102989d141c0e6048810a0628bba2ec8bbe02e8226040833e10282866388452)))) (q (q (q (ReplayFast.packedGroup 6 0x46953a4998276164411b002845a59385862ec8bbe046840e499411b002845a593858622281260468bb257c8bb657a8bba57f84a642e89da5788e9a33695f5129c00a116964e161888a09f9265104c0a231d8ecd049c00a116964e161888a10499ba649854615e997a04999cd104c00a116964e161888a104993614e856e64781266514413002845a5938586222855e14d90826618127614885a56e411b002845a5938586499800a116964e161812604684123e184a51c3c9ea5d644a72b08aa25158379104cbb22ef841249941272ee8bbe22082ca54d411b046882e161800a116964e0498132116800a59385860498b421898bb62af8bb22b08aa213e84860de837609f86ce42e93d654a953238483161c38fba39290d64dfa0e252e41272ec8bbe1029265046cb42194864e0468436161800a116964e2d78b5a54d87de05c852a468805a4bc812612984f9468cbba2ef924e468885648052f30168c420268c661bc411b161811a83f4b43161800a116964e4bc8b4217184fa54e8276499553b161800a116964e515926554dd93a679855e66f55332ed8bb25b196ce27496c154acbb62ec8bbe553955627495494f5cbb62ee8bb25e8978a27497754dfce9a5e089d25db50bb42e994130acd723598c41161d37e4f585863e18c294bcc00a116964e2d78b5a2af8ac21f8952a54c87260b299e64bc998d54ccabe2ee8ac22ef8882127872954acb5a2d787e2002845a5938abe2ee8ac22ef8b4254a952f1ca8881161c6de2af8aa216153d763c800a116964e64093d614e98ee42ac17242a4b432d78b5a1f68b4154ac00a116964e2d78b5a2ee8bbe1f88b4212788812d0cabe2b087260b299be2d099e54dfc00a116964e4df847a02780a60248c2a4f5d8f2640856a61a537f2af8aa232085854bcc552623493f24f96354bacd1e310526763c990215798e1489c0c288850db032813942ed9ca15799e9424c53664d508367c99ba15999353f6c09e87c4b4315b853a2d04faf31b8fab02784792d0da02614998d222c88a61e9882157986d222c88a649856a64d488b158857666e48175988ea259a445b205845a2d08faa2af8bb22b08bbe2a8840a3e188893eacbba8988ea258d488b22283752d0c45a2ec8bbe1028b420028faa61885922d5885a2094fab0028ac22a886d230083753e1cbb22ef840e3e0c1321024d132bca181300cc6e3004c2b2ec8ac22ef8aa289a4c0313d8bef02484792d5c4f262f4b4322588aa66f488b1b68585221c1063b78f61205c8aa63c44b3147851a12c8c0212e47a332984b91e7c6de392479b3368141164c59264984e2611459313984da60f41fb2528141048c27e070410b2d68b56893400b20588862ef8bba16481fa66f888200299ba04892ea042853219d87a261885c6177879907ec886164810a07e88161e787a300281224ba859222287a2641488b0488bee04247a32af8aa212b84aa17185de1788e4a119842a2d78b5a2d586de7f4924a7a2805a34785a6061479f00281224ba8886164810a61881fa10b87a2171871216c84da002993664b991e1e7922634da2651e8c4da64e463f52e94be3a694c5048d71a0028122116c8a21e841fb12f8bba2ef888207e99bd048c10a164888612f8bba2ef863e048888207ec4ce13998e5048c10a2af8ac22228436191845a1cb84da13984aa64e984e04886ca1b181fa886923e68198ce29399fd222cabe2b08aa21ca842e12a8b420dd82d22224b432b08abe1ca84aa10b8b5e0d79fd2222d24a07e445b0428ac22a884361c4864661781221b286c65ce83763e1a21a11684ce65a463f19d8532042800a16488862ee8ac22ef8aa266e99be220863e10d8712191986204886ca1b199d60dd98ca88699c6116ca4e48f845918fcbbe2ee99be2208abe2b0872a18f85c61e6c5e262a997a1e699d1116c45a51548872d6800a2d785161f888861b1888a4bc879204284be19d8c2a16e8b4264098ee62d90da61a4b432ec8ac22ef8aa25c6840e0dd826a2d04c2b22185a62d6800a2d785161f886c62ec8ac22ef8aa230a971a10382760dd4c2b2d6800a2d785161f8888611a888a19484362d5924a894810a3278bef5d598f112ccc2a12c80592d0cd8a22485f62aecc9e12e488b0028bb22ef888a10292e9224c0ca03185f5222cb5a0028b5e14587e219384364bc810a12f8bb22b08bbe2a888861b183720dd840e42e826a116827630a85ba12e8d8a17d48872d6800a2d785161f8865210d92f204284be16c98623188c9e12e80420e745930028b5e2d6882e854800a22185911a3c51a84245932ef955e16488525c541fb2d78b562ec8ac22ef8aa2102840e11683760b7805a14681fa06d8185116cb5e2d58459164cbba5eb445b09d868d002c10a2af8bba2b08b422a8881e002882e0b2845a16487261b086be7a983722ae8892531979a22293f92aecbbe50a9552222937d224c852526970a4f5888b0ad98b5164c2ca20b8abe2ee8bb22b08bbe2d08aa2) (ReplayFast.packedGroup 6 0x5f361331d8a1131cf96d5842d7a6841cea260960c721aa0c583fcd7a82160eb15c9ae5818c7ae1cb5fcb31c8dfd69fca4228f86692a4da7e37043d34099df607883d20f38a927f25abb216a0626ae4a032b2872d23eca0223e60d33328cb63104253181825182dc9e25d460a719582a5828c4ae17c609f07599c1346cd1a4c3606312b85fd26bc1e28188a9226b492703e892581fc0e67e760772e1a07d7b6cc427789ed981bc95a819c1e28194d1b1d093050f5cd1a0f5606b02a8951816caaa81d60571ff964d814c2aa7db48632168861296c2b6296603b00b80520bb55af05b81cd29fdea629f8b02794476f56b938e1db93b556bc7721e095ad80dc06a314844980ac2a2809c0a60bf5e93174825e16b4a6b02a8a693f7c6167a4848d3ddcfde3dd4e0329c8e027a950b741b90b5805c7661de877e4e1464f0b4864d7fec31620f83d17f7c43610b8731548c8465485a131909a117f4c4d260e570b77d9aad23ec8fa5c247d310d84321f45fab2029a717e4c20a35f909d248c8f627389217dac5fa7d4c0d612e5e9731d8c7229b4ec702682f10f1d0363d383c5232c8ca3b15e8335e8e85798c95a8155e2f35d976577ecdda8055dbf0318059769c30e0c593d172ac19623090c1718c3824305b7701a84496c6d4ea53388c25365acb4d4933e2309345193c39a1935a9704a82de0da5a7f41990c969ccb9606783b5652d94a0f35a1f3068059480c38a4805a1b06483b5684c85a207a189683e1aa0705a0b2f38d762818b4a2d389b62b18e85681c9ce8275a03357994567fc95a80d898967dcd7a65159eb20194a1343cb7a3438969677c1e2256a0d20ed59db14585b5675ca1e2f859d3065a03a5ac53b31d387661df93b1673c77a1d995b501cc85601c59cb3c2904d668c1e225699a1671cc76237593b2c39939670cd7e26f596f794996e23959a30f4a02a66859bf2759db966cdd622609b2966bc8f669c59a327589a5665c9ea2569fdd663cab23a1598721a9a953fdcafe3fd597b2c388fa27e895123fc8b623f597327a825965bcc7616c5883127988165ac8be2a859672bfa1aa640595b38c8876851595312784f9652ddfa0944bcf35d8a068558bce2f4593f2eb993d651ce323a1593f25681e2275988a0f18a8a4168f3d64ec9fa2f4593735e85f564bc95a45b592725690264178a8a26858bf35d98bd30fcc1e30f8df1647c09e6314e6b1a284b930ccc3a30c88ba39a59170c9872d321c0ae32142af0ab8ec5644c0a611f590f11486f1642e2021b959070a8866d640cafe3fd8e022a858f3342852d265c42a10c85ad263c98e2c9899563bc93a7ea58e731e847d637caaa2ab8725635c0c604e58cf3048c2e37b432f1c7872e0cb866d632ce323a458c7320847d62fca0e26f58bb31c8ded111cd7611155d703c95d562dcd7e08289bd62cc8f662258ab14585f1111c4462db895e3329ff9628cc2a17f589b2aa9e2d1a3c5fe1a385f95e2c0e680949ff27f9789625c1e2835588f03281415aeddca0db552320f88365ae55175459522551588b25681e20f1a02a26958832169e8161fccba3339eb961edc6a56e9ce961dd68a36f979561bc45213e586b22d8a3a2b4586306d81ba016464f19382a5617db1a2939ac90a9c31a0a9585b7459c6215e9d35613caaa82949472838945611c43610b872960fcab228f866e1ca58337459d262939bb55f7dd167468976747552320d95215e6c0c6022814145bca2a2e39059410d17245b8059044d042247410f0438002044578b35fa0bd5ddc87638c83267d4519b466919e016575746f91c2016573b219a19d59cc86659c4bdb0fa83ee2d48bd9525c83a20c94955c6c33621c83ed5c2c20a36189c15c1ca0a2f58aa62ab89ba2dc83e15b1cb8e857552320c883a54856b32e59f6957fcada69f55eb2b69f91141c8421414b832e0a0691a9c6a688e55bb14da1714dfcb8a82d4c7f2ee937d29acc7e29a53ff2be93fd553cb127d350b30cda059111cbba42c441b1068445235c07a235553b2b58b8281b4aa32bf8aa154dc6de85a553377b9ed628489b154ac9c226f890686c54570fd831e0de9e0a7c053d74928ea64a9537f28e88b62c88e1a2b452f34bc869a75f86a272252f372a869275f527f0789b75499cafe2e68a6d498c8b230e8c1a2c28a7229b82e637c4e6b39a8b79495cada2bc927d494dbce19f9b99438ca1a438524f814903d48fc43a878857a87f4b432e48b412edce322ed5203214a0a1468d1a227489e649551a349889da49450e322c88b604d8b1e25450bb2839081424c9ce843508322e88b68444fbb2e09dbe8454f870e18585335cb0629c4cc32c88a3a22d8e222edc3262b44b5f0c79e550c0c3020f24b430af838284c4ac320182be2e48fa52afd23a230923d2a8cb9a29c4a6b29a88e9222c86a80b45d73308cd5161cae243844a72c48e1a841412708c85d5046c11a0499986157991d049c53a424411b66e99261519979002c45a002964e161888a)) (q (ReplayFast.packedGroup 6 0x47891e6205954e2c48c662ec916a4598cda2f38cde7a39f9a51a946651b95a211d8a3e273a21d47ac03e012821e8bc51e751d91e3595966a2058bce205954e5969e02336965227391ea3b98dd647991e27a351eb2058b1233795a25538c662eca22211d91ee47aa21f32c8e1a7aea2d6710a21e3b0cec288b5e0359688165538dba2e59e02044cada23089ce23d8111672c2b603d96c6672a1e980ec3821615cbf00ba03a640537f7b58ff649980aa63b43cb0e0937e3de83c90dfc37e1f9566336aa26d205d662205964d710dcbe71984ce7105cbf13184da72f4f1b3c6834d8e9c16a7635663593966247a91ee35ea2bd590c762590617f386a14540be17e40b63a337982ed8e7c8c27e8639b02a88e18e5c40286050d74359fc18e4dee20e187fa3f28f327d2638f03f82b657f638b3198dee8e1cc26339638303e81372e38135592ca1e7b5a2764eb964a51ca33e597637f59a8e9e59961732e4a1718decb966775e7320c9e718ddca065965f637779f627b563732bc8b2d598d6623a996652f3cbce35da36f2d3a0858dacb862f1636731aa04d8d8c0ae63b5a1f2c28a6d0a6c29a687635f14c8c011f3ca4e01e87ce235635b38586698d5cc2e37f635330b8d3d8d3c532072634b0ffa341431e09643160bf0b98ff527ecb0e27ea12282f634742c8b7611863430809719802c416103831e802633f2e482b620d87f63df5fdb7f68ad17cece1a7ce4f6b2198f697dbc2b67db602f386a02d8cec3962de63372e48a598adc1962e68afe5ac8f2a3c7834e0aaa2b66599a2183cc19667f8efa83c6333219a0098cbc03607043af2e482b60eb632b2e5819666f6033386a03184dcbaa2e48a2a0e19f82394a1357c5df167a9632777da0dd8c8cb2207d6277100a2a181bc9d681b584f6139f557c0c31e0fd9e0a89d9f018c7c0e676659df0e0819627599dd8c6d9fe3c8631715c9aa58c4c1320dd573b08097398c3c31a79559132b18951320cc82644471f10d842e1c7486f0e58e5e21b87dd8c2cbfe12659a3211830e6685f5b2569f5a2694e9721f821a3a58b6e2dd89c62b283f18c1c9e684563033888b223928c6626a62ff0c682d2795584f613a05a0aa80e657f62fb089834d8bdc82e8515dc30c783e12edcbba2ed43230c89dc16ddc55a711493324c8ad161dd8765e9493324c80ce2424c5b3169b758bcc42e10c85f581fc2aa81f5dff2179dfd8bbce223af62eb28a9f82415cf36415622b2269c1d41fda062b98b8641f55bb88aa17656e9cdd88adc5a72285427124b432b8830e88a869a2d062e700a86718b8c6861a89c6d04dc9ea2309ffd045c3260dd872e045813688b570b2a1970a3c85f4b2e49f498b7cb22386831e2ef83fa7c18b462d38b522b4a08626c83e18b6c3fa8a862d7364a2bd8b4c7ba19b62cf38887258b2de0e7ef808e0bf62c72818d998b0c2fe0dd507f41f8bc56afce226af62bf7a38e5682162bb7728e018adcb9a77299018acc3367c7c3e67c783f18abc6123e68f7237260571fda05505ec17a10762ab3868e914baca3a28f8b622d992e98a9c97624588cd8a8cb162f8627f03884ba0378ad14f5d3d64a5532f250a27d1c3c70e4cb629f5d689de5df629b00d802605061ff70384c270061e3878a1fe16085566b762977459c821309cc93e2cda218e4ef731686b601f844907ac1664bd81ea3bd8f89687c6fe687629313184498a3e1d271589518a2cb760fc628721f8d86086a1ad8a0c8463df627f31a8ce57edca167ed48ff1009f05047cb1e23f805a047895189ecd7e366627709b838e0f859ff4099df60e0a06d5c1cb963fd92660aa88be67f83a9282ca0a5c160cb0dca0ca0da62731678fad89bc6ce765429f0a783a189ac42a899c42e13e62632e597e1687c4b6204a2722ff863947ccc7e47c447f10a9a1e11f625b024a25731b847d894ca4228d82fd5aecb0a0b896b9893cdaa19959131b79911885df163fd60eb7cc82be4138f360ea5d4f885a0e9724c3fe8174a772c28a75493cae22e48e3e4938a59444c4ce4445c7b7249c7a1a49d4d724c67a19f9c91891c2027c44df337f8cd637c623f05581a588ec0ca13a8145885e23a885855e1589b2d885e23a6c58576885623b15e857e1599b0983ae23a83a9ae2160a21583ac56e83a623b71a9aee15a9c8988bc68a836622b0ac8f7d889cba62e1a0b17d6df5a7cb622328d8a3e37f620308083f20a29da20cc986187cce323a5570708197060ff8b4a2d489ba87bcaca0f843ef0c783fa0fb61b300a802219a8c2612e618b0e1a1ed860ca1e7f341f707d838e51561730ad8f7d680c38a20d83cd611c3263889845334deba6804cbf3348cbe7ae616b5e58ea260555234099df626b42571828255545d52254557070ff9705829c39a82956c72b696c55e6c25e5e65cbb32c9cb912cc42e12c5ecf2bd9ecd3cecb923ce4b2f2778b2d7ffcada7ff60e72b6a0e57e8c9ce7e849ab36a8dfd0f1c1e20f189a9857ce5e82161575d88ea2) (ReplayFast.packedGroup 6 0x863920544dcabe4a9834e48c8b125ff9472487911b1d291592afd0864a991a222c8032013804233681c2446923a48d917606591d60fe91367b2813e03d8abe68951d7446923a06588b27778abe6b651a33c29241421d2a6590907f4a58f0b0d392a6421907e0d38f0a3a8923941fccda468927a350907e475508748ca15e4694f0b48a888a49d424f4218f0a09351b30d39231222ce1a22251a74928ea24ab51532879ed5438dcf6739855e713434f46c9152492834e49e8ea646491f248591f21df923e2e487f600c8056013804228491a6438a2da4489272677975548fd21648f9fae453523f498928d485c74e48551f34698a3a22d8b1e2ed915d46ac3f60c791a9470c3f60c79dd546cc34e4a951ab21fa185466c3f68615153492834e49e9152497919246a919946bc20277051ab28792727b5925689d915a7b5928e2e588c2295519b4a9927246692624695103440874a44551a71df9159466c3861fd91225ac8f2e406928e230a32945bcb96674515f3a792ad454c34e4f5512f2a8953649948cb07681de23188c9442d15a03d925d441d7fe4854fa749486866f34df322c8c3a30686e237c4cd711d923e8784c7f71e869a8b84c33823a0dd0f2c032015804e01097550d3c34e49243a30c3993d0d3c34e45683a20f28bb2330921d0e8d27a0d38c320e883ca45692720e293ce3358e4e83f8c7d335e396336895a0e28ba63cf8f4645b925e40c919266587f62e5935222c8aa22e682aa23f8fa644143cb0f2929530cc3ca0d3927a30c92964648b1a0fe8c7e33596424484cd70e187f600c804e49c82222e9895a2e596b206581c23c898664174c7f39492ad30cd1525908cda7b2912a440914644f914e1fd83865ac88c23cb901a8ca43a349e83ca46c834e44b805600c80420138bb2330919a38e879222c8a3a336a39646a91a644283a24578b9606587f60e183b63cb901a8ca88c246b8aa27778b9a0b9835230c873647c43cb7a691c27fe88360e28ea27ea8c7e0f292ad31fc3020c18c7e4ab43cb31f8306386883622c9e824a38b4e33591920aa87f60f25ffb0d391597a6cea24ab834e4568b1b0c78c7d0d3de9a81092967a6834e46483063a88b1a7e08f2641da1167ead27a27691d7336925d2c6cbbe4ab8e1a61a8b064a3434f0d39e9a81092963a892ae1d88b1a4a351cf3c99fa92c6ce1a3af91f90d3de9a8108ae27fe97fe2c691927e082b62e48f2a3c98a561dd8f1e41d834e33791d6473891684560430cf9eca2c497fe5908cda410a0421d29205810c74a48391164309209410c032015804e010874a4105e9b0cf91c27a69eca464a33e4a35e9b7a69df641c927a4a58aee49ca01b274a36951ac33e8069eca464946a4a3601b3a892957fec74a4875ff336e954d7b2c8b200c80562a8a3a2499565f379965d498cb9a498565f2c2965d494dbce1a09251786c4f689657ff3888bbe0cd98692d6cb662d68ad1356cae67b24d5733b8c523499e1a88c4bfb3558bfa35657eb56597ea8de97fd60bc1e23be9f2d607d82e842981d7dccd42366582f60b97ad7d6e1c68955f1b09f81c90e7cd3a0e75eb709881c9316c6a231659cb256905e3c896b1668c8f6230895a2489f72269584f40689892a6c8f62a68921430c3862bd88c206582b6430567369784d270e433b0ce9dca04e4a938cd9f6e3158a9159ac87a0cd9f1e2dd99f5599c8be8ca565f0b98a79596c31e0fd9671595cde63fd5653275a0f1543d00e26454730c79671519ceea88c53af0269eb60bc447711d8e3a519a37e59352ff03d8af20c3a041294ca1e89d48177fc9b4111dc4765998816590950e59688167f389ca7778cda595947259492fe597966a4eb984e0658a51596c816590950e0fe93ad590c3fe860550f5438cda593965651c96524bf965e27a88aa672550f2058cda7779ed60ff8a06593965651c96524bf965a2e581962bd80f67e888be4998de65904a5336e88c22b68a5151dc336388a01911dd66654384765954e730e090e52cccb2e3ae8b3283b447751d964e39c93ae11d88167d8947251a965d39cc8168e592fd2a2cde64df43c72e583822ea895a275988a83b83c62a28f3e39c905951dccda51d47230e0a31a1c85477594847620589ea51d94720e0819659388465968a067fa8b4a22a99c2075994959ac8168dd9fcd592ca067f3547727a999640d8f0a59381e2095a13951bc8f6668546b2e482b6228a281519cd7a51a94664bf546b205946e51a8bd22aaa0c65939ee6592950d519c81651b946a2f48b162aa8e922f78222519546b205964e51b9eea682965a2728a1e4bf965651d946a59488f659a877e4eb5e0321e98c959ad64e2059a0a59683fa51c950e2e599de07888a67d6564706583aa3cb8f0622aa1e951dce6e11d881651b9f064eb96661df964d51bcb4e6519646593874e51ace6e11d9665519c87e101516b382916a7fe51ef2239949479cb927c651e32e581960e0a14a4f3516b0c58b2d459c8a285c4477))) (q (q (ReplayFast.packedGroup 6 0x3b7810e7ad98a5006d84201a84da0308002655842e28e8a4210f8f623c48ede006810e62980d605a805a02698c2049834a18c412728e8a4210b80d605a805a02698c232780aa6678c5246c85e666492ea2348c6629399a9043c0ba08c8105006d84201a80c2136843e3d88ede000995628d890e00698c24f3809a0cf88e2664891666680aa6678d5666985e604998a5006d84201a80c2136843e3d88ede00099562ad8a9e0aa834a0dd86366648916666801a08c98a617999a602a8d5666740ab16a9f19006c916666827e28d935223092b5004d97613680aa03080026558a3661c8076158843e3d48f623d588123b78f96068984208f810e24380127849991004c076030843e3d88ede3c49e2a3d78f163d4881202a801a0d28102003801206988c20b1401b245999a1fa982a28998c205886da1af99aa65f801a2358d96667401b244891a29288c2069800e006815a0408f8a0ec83461c09055043c23e04381060d2801263086da1af99aa65f8f8a1d2860d068cc9e65d9872158842e10e8a3e28e84f2568839e16d40ab030800265580aa63085ea61081a265d84da28d84f256c82b650f41a317a984202a98c201f80c2000995628f8a3665d84da13ca21a2d595b266486f63178a4e11299aa3d78c663f081a237e45eb02a98c20308a362ad8a9e03984e20d283764ee85ea66a8ef62938f626648ede65d863661c823e043890e784463728d80a223898ee2438633666824a04345eb0308a9e02a8ab60398376630834a138938601f8002655925e667a0363d88ede18c98a602e85ea040463310b8b662d885e63478a3e28e8a36175921509cc5b611d40ab0308a360bd833e2ad8a9e29082fe023837a61084e202a9992317848661c80761128f623b79e2a20a86ae6298a3614c997608f8102043800e24581a666688c209c40c319d86a203099a9121c09a89440c3319a221000c48600080c219d869219f863644f99821eb997d030c4c618c800203086fe65f8a3e1bd8a4219c87ae6608f563e59976227855e18445eb08c9975030c6323d484b600084c6124848e32380c266985ea629478f28d8a4202386ce0bf47070d798e9068ce3a1e341636668a3606881b205581622609136629827309c935118cc6321318a363f94003131848628d8ab22ad872e18d80023db8f561c18fe73178c52664999e1049872890856265d47070008f6e3d58ab22ad84861cb863618ce292017806a01f9842630946a63a40032ac8ab6121872e18d998a1c184c628d86322048f52000849a2f9a292021806a664a21a610400328d800202fa2926108c5e2ffe21a664463719d867e69f997d18cd98a1c184c61248632660998a1c184c62ff863665f863a004848d18dd98a3f399a61c18ab22ad84861cb84c628f8a4210d866a1af86c263099aa3628ef66678f623c4848e28d80c202f98a6610a21a5d5999261c89823f9463366287062ac8ab6121872e1318b6a2d98a3e29087ea1a487de19c997e1e5863218d80128c257570228a3a290816a76f546b28d8a420d782f14f3ca362908ec54a9cf76354527b0fd828d49dc53a6cb455b49d855a6bd85566c2455b160855a73752776c59cea1549d1d49cd272158857214f9c5149cd2726bb85366c0527315085666b752637948c8229b525f31ca2213a6ce3a607923a3a6979d495cada7bf52530aa96c5490d23a5e94e832b18e8226d523f2d289b548ed81e3a88e9e60652372289d611a9d6aa3a796ad1a6c69a1a99b8a1a89be148cd762230979548ace9e53d52235a788c25a352173198df91a6c6a61a4869a6e6507f106907e759450f33d983a79a850d3abce2a3ab520f6179b0d482c35e8cba0052d0cb922d04ffb0218ff91abc0621ab41132e38111481cae27db51f3313a2a5475c8a688a513f290913d410c5424104c5b1388c5946cc26687451a32b8a335466c09288e51772e2a2613f6c5a63f65083420805542ed0ba01551730159cb9457e2f26ae468f8bc868d453cba66495147275988944fcab660f51372e39fe1218ce36218476f805876d44ccb9a6594073211807144acf7a5ac4c332e28c31446c4ae1cb51172029a19442c08a812510375385c211d5087022817209e81bd3fecc5e3fe841941fcc527645043059989d40dcc128d54f4f314a2313a5cd860c7887e0868e960fc8ac67f5405701591b249299864574f0b2c58405296ca6e1b78a710f2c31e466434f802a19d015c0560f2834e49248b32b88b923cf9dd27fc8a590d3d2a641f834e2ec8cc2337915a1dd91dd0d3d2a641f834e49e88b247f8f0a66192213c2d20a33692063d38f0a4454f4f8e5946a44c4f0b21181e266590363d391722afc3820f348b341f92a649e91927678f4640c88b2448a39644648b33369272665925d015cf0a4a58abe42192a649e91362c497fe0fe91027b2805644a914e3368b92451913e06588c22b6910a7e840572c497fe4108b125ff910200c80567b282f222c804e1d2920e33682b6070920a) (ReplayFast.packedGroup 6 0xcb947e0888e5e59f87f620885625448836707840e68296928de9699158c32e05396aa1588ea65a845630cb814e5aa8b4e7bd877e4f04483797a1a50f9c31e0fe83e50cbc5d6158832e39784922088e56165848221d86321d8a1961999c1518cc5620cb85d62d3840a2c49f65120dc1e10287361d893d2456915612045971758e5e20b859620d87624f745d70cb85623978632175882e165883620f90ae5ad46332c88e1a3958e5e2db8b662ee8436199990621d8cc20c984827838376103828209aa00204545d70cb8e5e12488221d7863270788761cd921a17595c918cce5e0cb875e2088b223868e562d3863210a8c6e1759f5a37f9f55175ce563969776175873648746332c88e1a3958e5a2d38bba18c97761ae835e0d4986a89985d51aecc7e37c873648685d518ccc7e3198e5647791da567459f029a255165c56239795421248822395995a1999e72547432f1588e5e0cb859655088325478e328bd459720b8e5e20d883e16596b50cbc5620cb8e5e39386321d9974616788765bf8f4a767459f39787665d188221248e561ab859e1999e725bf459f5dd859d1abc76250846378de96ed18cc766564460f16b85eb85b8475168c5b256e8475167c75e6739631158c56221e859738ca145158c87e3978e561998596124882216785a2397849279c8561168ce5e395866679c83fa5be8ea605396fd167ce5e16745973978b7642c8596167c7365ad45973978e562dd90b219984922089c1618a859621f83e5165c31e158c7624f4432f39784922088e56528832e199949220c862a751856221f9435158ce5e528862a20c8492393838a1e990d63f2432f38c8e5e39588760cb849e1d7945d124c7ee67a448321d84a5119cb227b444572169abd114e1421e9443b219a099109c59611d434716384750beccee56a42c710c8a3e28e8d0a7d1429b78a8fb5058c4ce1bf815b3238491030cb6666340ab1198475006c5a211d400328d8002646801a02a8c02786a21a16785a21b586d21ae999261c999e66a98c265f8c561f340ab6108002646801a05698c20d28a9e2ad837665d84e628d80aa61c80c213b939605886d666a8a4e3219991058d87200680026469a9a4be85a2664999e2609391056ca3629080a61b482fd030d95602f806265d823e139801a0d281023b480c2056997e1a08299056ca3e2908ab22ad866e8188669030d976139801a000991a19d86ba0a6997d02ac0026468c6e6109976139801a2ac8ab62a7809e167a2721208eee13b86761ae98c20dd99561ca997e019834a0a680be1bf8ed23ef93aa04086061e1401b000991a10a8b6a2d99982056816200686c61f880aa169845211a82fa0d18c9e17892e902ac002646815a00686de66a8e3e02a80c20b1998211d87fe53c40ab0308002646815a00686de66a816228d843a104999231588ae1b1997e368842619d842a28f8a3a38e85d637084ee02a8cea43299566698c8e419443b6609976667856e11d40c303080190b1c002646815a00686c665f8b662da87e22ac8ab613b9ec665586fe5ad401b058815a6609976000991a0b1999e15b889e593845265d8002646842a28e8a4257e84ce139995661080ca5d59862629801a4cd42c705880026468fda056998265d8ab22ad889e0b186ca65f843a13a99561ca86fe5b5443b630998265d889e2ad8a9e61083760d293f50b1d98265d889e0588a361049992000991a16998c22ad8a9e66a843a29393ee0b1837510eca360d298422ff98ea058834a61082760cf99aa000991a027815a660997628d8a4e10e999e15b8476114813a58980ca133995510ec00264681620d298421698c010d1d97e65d8ab22ad99561ca84ce89242fb65f8ab22ad998a1c986fa1e596b50b1c0023009919069c45211d41a312d9fd1058d976660987215a815a000991a0588466227964d058ca3629081620bc816265d998261c856a0568002646842a2da8b6228e8a4263083a6227964e4da84520d2944a61098ea1339956032805a04e826a0614163660987205898c20e9997615a815a000991a10a8a3e28e889e59385ba114944a1339956327839d058d8721c18002646815a65d998215a889e593845261084e657e415b000991a28d8a428099982056987265d889e63086960e99479056c0026469e1a000991a02799762278a36290984205682fa630834a1a593b5056ca362908ab62a7a2c1049ca36290a025030c00264680a611540ab32480c1004ce9a4904003000998265d855e13680123d58f9602a40c328f8a3a318a0f902ad97679d9981006c22208a823208e9872610999a02280ca13c81f9004d9761368002660855e030843e1108012314999d004ca360218076664841261c400363a9976004801a09da34e09d8002655808a03284da28d80aa13ca21a568814266485aa2528ffa667897666640ab0009956032808a09d890e13c8141006c01265d84da0309842006806a28d8532159999e10480aa664999a31789161128f62)) (ReplayFast.packedGroup 1 0x158c32e397967e51f83861fd856221d887e59d95127678f3e3c996b25a44563))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,58554549),(4,66711776),(5,14315832778760),(6,31859231276),(7,7154040715702963204),(21,105667),(28,12806283623967),(42,24336730668),(48,66968787),(56,26757124263),(66,31737101994),(67,4758337853920645636),(68,7982888557129),(69,595841864648239324768577681),(70,15349720893485),(71,984109663875323186975876),(72,14384016725124),(73,28367211157),(77,4087238671737352),(82,13766483845257),(83,66974367),(86,20218438504487),(88,20218437722663),(91,8811378329066123),(93,19670830431770),(94,1913118077396995599),(104,26746787483145),(105,24337795628),(107,6838640511356036),(114,45162637),(116,14311925769224),(121,8952246238990364),(122,2002345645007969798),(125,3897948306243662481),(126,7365098001992836),(127,6836920374337156),(147,12425583190874120),(148,4902735617156455436),(149,4902736169602916878),(156,16240656586796),(166,157453),(167,12803069782666),(169,12252776573075),(171,72387552951062352637191292193796),(176,64326293),(177,31870002859),(178,29979405375),(179,27952979976),(189,28501422229),(190,6561154026616150029),(192,1750392832935080982),(200,4439367835569164935),(203,17557202436661),(206,305071053644831502460243746953),(209,31854512684),(211,7894381188948110),(218,21515020424),(223,1182763120097559780877466),(231,8530935482505890),(232,1126911498020117295633),(234,19524392069132),(235,9998206727893516),(239,5118802502559740948),(241,2290613471667301393),(242,25543127697),(243,19662099985422),(244,14536653850295825),(245,13479879285156878),(248,11016497343630),(249,15487425393817),(250,13078217176206),(251,15487425393294),(252,13078081645710),(260,31865277069),(262,20075359784997),(263,10492233063878159),(265,31859234348),(270,1792708578486483756164),(271,10277415978813956),(272,10280715588489253),(273,17551302427810),(274,10280715587439108),(275,4582212389222514231),(276,5138400337273316378),(277,17136296487574),(278,58550849),(280,34291150495),(281,33484271257),(284,187185),(285,88108),(286,15691170269828),(287,3248514064563375236),(288,4602202348973554850),(289,28367202957),(290,66942647),(291,20210784423430),(292,24981568053),(293,20217226874374),(294,10351222039006726),(296,2001325297820770319),(297,8989156282301602),(300,1144918902398055750640772),(301,199463),(302,15829951401606),(320,156453),(321,12803062398519),(322,15415744692776),(323,2001149307240846345),(324,4367592538999445154),(328,5497068583478629380),(331,16105367230090),(342,8316453928329261),(344,17557202436625),(353,4087236378506265),(356,29973614633),(359,24203315861),(360,16243074091068),(378,12942391724172),(387,25277581452),(395,20555726346256),(397,1903295973447884880401),(398,10774259140945426),(399,17488091840540),(403,25146241683),(408,12806297577106),(409,16655125670067),(410,16654588274322),(411,16655125145234),(412,16655125669522),(418,8142874722520726),(419,2198664035711895280772),(422,16792828323893),(425,17488080306740),(427,17062862815797),(450,11842739051140),(451,4042272049052555840),(455,49901219),(456,1443936741721647121),(469,24467534377),(475,24203309177),(482,25028816324652),(483,16864638741129),(486,8772472885546116),(487,8777842679958165),(488,16448426692230),(498,208749),(500,25550747299),(501,5660817893912503325),(516,199475),(517,1959108913216738068492),(518,23124581002),(536,15899345904790),(539,17548748608671),(545,5280754788997532676),(546,66974395),(548,31988454023),(556,5179121528474974745),(562,72387552851818996855695739462159),(563,11406618723912196),(564,11406619797654020),(567,30657319109),(569,30654171780),(570,15696547383940),(571,923491852253352173572),(574,34279887505),(575,30256738961),(578,15833181032070),(584,5911824375046506504),(585,5911824443228312081),(587,8670639498302102),(588,1163827537165161992891529),(591,17488091893800),(593,27825087112),(602,31461054090),(611,11688643994617868),(613,25278367372),(616,11759150178277958),(617,11757088458443790),(618,16866929109171),(619,6026879402484973073),(620,32130567823),(621,16383207118022),(622,14321487285390),(623,16383207117966),(624,16383207115918),(625,16383071587470),(638,32002907849),(639,54367433),(640,16931750506150),(642,30253334161),(660,59060881),(661,850138489812765391385),(662,7755433906367141),(666,32935873173),(667,16797136956100),(668,15147331848340),(669,16797136153241),(670,16796599290004),(671,16797136145044),(672,1750639124755791386),(674,33479305909),(676,110412508661818064681757950112971289),(678,285751209015147019488996360),(680,30254925972),(686,24471752326),(687,19662099986958),(688,2995145789423133),(710,17556937981593),(714,14592727393421),(715,2649236575264828042257),(716,1018473647945519507741355025),(719,7786519121491432474),(720,2994939356789273),(725,47795849),(726,17281662946454),(727,17132666303124),(736,7984500744212),(744,1750498381620848652),(749,8986886527348377),(753,24202299093072),(755,34290909903),(756,30256771280),(757,15491466895520),(758,15487425658510),(759,30256767136),(760,30255718560),(763,15691170269833),(764,62248108),(765,151305),(766,49156775502),(768,45173385),(769,5316783586016496644),(770,7173748923172946978),(778,16662251275426),(780,1750498386051349014),(783,33350314147),(785,29968112265),(790,39222266377),(799,16792832002101),(800,32927468181),(801,55675557),(805,17075641880744),(808,31869458603),(811,13078217174155),(815,8989296944317602),(816,17140997254809),(820,4602202074095644322),(821,8316454204688524),(835,2310156276534588552330),(836,2183160955518882316),(838,12531141767696),(854,22553028235784),(855,8988677133927586),(859,31058927306),(864,8989225404431522),(877,17212950832818),(881,16241059190285),(882,20218434833935),(893,33350330548),(896,7755433907398788),(922,2051487103507484191878),(924,2092772301066223133),(927,13449173917031486),(928,8989016565060799),(929,34291182830),(930,34291182782),(931,34291178686),(932,34290130110),(933,34279866009),(939,8706650916089506),(940,33484826837),(941,6556685278930984),(942,7588219999861902358),(943,33484810933),(944,2272956331818542517910),(945,14588969297037),(946,31871060013),(947,30657317508),(950,203529),(951,207625),(953,34290903733),(954,151333),(956,199439),(957,20081801185813),(961,217873),(962,15491049798800),(963,4439367835568381575),(966,10033596720490504),(967,215833),(969,213789),(972,219933),(973,221981),(974,1071499419310914807825),(979,10281332988987913),(981,201509),(982,30254932128),(986,30248091289),(988,203559),(989,188199),(990,147229),(991,1659510221278818836),(992,7892934590014089),(993,4087236386372121),(994,10774465299375634),(1001,16791486146613),(1002,15691170269837),(1003,23129574029),(1004,204595),(1006,1750392832666121228),(1009,211771),(1011,20218440863269),(1012,25579378755636),(1013,33484826825),(1014,31853726349),(1015,974504582780297222),(1016,1755832184021653148185),(1018,201541),(1019,187205),(1020,16930138055839),(1021,32808217236),(1022,2678969353654309),(1025,215881),(1026,30251761809),(1028,213837),(1030,217933),(1031,219981),(1033,211791),(1035,11792822720302148),(1036,217935),(1037,32945055924),(1038,208721),(1040,20493046666767),(1041,215893),(1044,7444104811786046486),(1046,7516303143849202714),(1047,7444245549811274778),(1048,16379841691278),(1050,199535),(1051,201581),(1055,1381111266239533025348100),(1056,66953411),(1057,14385500985993),(1058,204673),(1059,24202299085329),(1060,1921998826287383482940),(1061,20486201562637),(1063,16383070511758),(1065,20280848437264),(1066,44911245),(1069,188269),(1070,66946705),(1071,11546325554582033),(1072,1533938094405071377),(1073,1792762621681474276484),(1075,32932193941),(1076,203637),(1078,5922471102452356),(1079,10773365787747858),(1080,3753621256268700202),(1081,2092772301066222106),(1082,8989152118129817),(1083,211839),(1084,1968078748044876128906),(1087,7568867561991580686),(1088,31724750988),(1089,4493481397830074422),(1090,11839114910345),(1092,20217232908839),(1093,5119330611738457105),(1094,16936045473430),(1098,10103214249882641),(1099,15490522110117),(1100,15490523146381),(1105,1425851493430864913),(1107,3811454284453059009050),(1108,59091601),(1111,2199276666344192160910),(1113,2995146723179033),(1114,572219426876885858787854),(1115,997568046151027143697),(1116,2301059005012422241414),(1117,58767901),(1126,13766353039497),(1128,23380213643801),(1129,66684513),(1130,34267280017),(1131,11016497345169),(1132,28103220877),(1136,27019522705),(1139,14677183296715290),(1141,13081975489073),(1144,1389399799974607377),(1145,9998210889430041),(1146,16382927125648),(1147,378389938381259914091532),(1148,11407237869474308),(1152,10071468409634321),(1153,11969020128410137),(1154,3608554644369117828),(1155,4402419562538360844),(1160,7472854957591092),(1161,1839195711235432463),(1162,34123055644),(1164,14595392834112),(1165,7331843665856577),(1166,34156429377),(1167,16384952213190),(1171,2292091768809470489),(1172,23384642853449),(1173,11970670339856969),(1176,3970782160593439381),(1177,32808217284),(1178,25028546304044),(1180,8315216172442157),(1181,2180107440857894114828),(1182,7329296364674188),(1183,2254254776045591608849),(1193,20287171644494),(1210,4295746193206367394),(1212,8601229862164533),(1213,20493313791503),(1214,26488164517),(1215,2182562408059122193),(1216,14868010840724),(1227,17073352036489),(1247,64078549),(1250,12529533252161),(1259,14591654439565),(1260,12531143864897),(1263,17066905120888),(1265,5174290599591316502),(1269,65126595),(1279,14595412521561),(1280,15420046226005),(1301,3897947000169374865),(1305,10386267629963785),(1307,1172794100384710537745),(1308,25140739737),(1309,33468273311),(1317,8949346196026908),(1343,7048439326118534),(1347,7425738431041672204),(1349,8949636802314815),(1352,14538715573272081),(1354,2198916836179791387780),(1355,2347174772415271615638),(1356,8671809743694991),(1357,32928516757),(1358,6677218756628),(1363,34290919649),(1387,4511425704489982596),(1390,8316453934626861),(1397,2069391931957605310985),(1402,2996179539627028),(1407,2996179539601416),(1422,66974951),(1423,10774259677816359),(1424,33479278225),(1425,739259162744864121352),(1426,33479302816),(1428,2784860963086856),(1429,17141404625556),(1430,25140474513),(1431,17139789556377),(1432,32931145365),(1433,11694759893809681),(1434,17553579392664),(1435,17002741966984),(1436,1736990112672209195556),(1438,4385324640052536982),(1452,9997661133616145),(1454,7755220623109253),(1457,23376050819604),(1468,7472843820673088),(1473,1154336520415557232638476),(1474,19597013317151),(1478,24603868814),(1486,25140739729),(1493,14521590422153),(1506,9579994502144524),(1510,13766481484425),(1518,20143275268136),(1527,4258729891902814256),(1530,1201772199447928387942929),(1535,17140191948447),(1547,7424717049151896081),(1548,4402422312391178288),(1550,20218434833929),(1553,33468270233),(1555,7659361836674353164),(1556,31858448013),(1557,32945591468),(1558,4258307126458343469),(1560,3500891359399975558),(1563,12461489343624),(1565,17070931634752),(1566,4258024414541537325),(1567,17557206160034),(1568,25146780329),(1571,7048441742037636),(1572,20493313791498),(1573,1206513730503194565162001),(1574,29175148198),(1576,4367519833254347918),(1578,16380785941158),(1579,15829951401609),(1580,739295614647971359761),(1581,27971654801),(1582,17075377134292),(1583,17551302664846),(1585,16860475116164),(1586,34288008375),(1587,33350342356),(1589,5921439236297348),(1591,29175148210),(1593,16310719302276),(1595,54889092),(1596,16311525660298),(1600,15490523146372),(1602,4404040798633028260),(1603,8597930390147732),(1604,8705411282995336),(1605,16930540702873),(1607,16860475116173),(1611,7516303142908893722),(1613,34270170254),(1614,30256766665),(1617,34291178679),(1618,738988346639628114956),(1620,24606230664),(1622,130743),(1626,30254901317),(1627,7050437433054340),(1628,4902630614198654984),(1630,15489718126728),(1633,130747),(1637,11757019470249489),(1640,813190783305485917192),(1643,510865718464570116837956),(1644,1921998830070982023740),(1647,5984022706571452940),(1648,27971654798),(1649,31865278661),(1650,295422652465552198550696977),(1653,30255693969),(1654,16242940659852),(1661,66974903),(1663,7442766773364734481),(1664,19662509981198),(1665,22967089928777),(1666,66962127),(1667,7755433892715146),(1668,25146780333),(1671,16797136160921),(1676,12004201134830612),(1680,2092772301059929108),(1684,174879),(1688,4087232486191633),(1692,9997661137811994),(1695,28367743155),(1701,12460950106757),(1702,24204365989),(1707,19662509981206),(1709,25146769567),(1714,14595410397712),(1734,28506622492),(1757,3068225480511735821),(1765,7330603511881781),(1778,12254092484629),(1808,14315974336553),(1813,37558921),(1815,3428587610832396329),(1816,1588262417554745356),(1821,16860746704530),(1828,30251761297),(1834,813190677333598021649),(1839,7931147859347096),(1851,4402139599398264877),(1875,16243072505901),(1891,20036262538),(1893,16654588274325),(1894,17131724417160),(1895,19662508932637),(1896,25543124622),(1897,24467488279),(1898,17132664728712),(1899,16861283575442),(1900,30253355662),(1901,54366879),(1902,5984022775561750540),(1905,174877),(1906,15147331818117),(1907,7118946850904203),(1908,213845),(1910,3501489495608204420),(1911,59091616),(1912,8847113526539938),(1913,1088250721305268557792410),(1914,33479309472),(1915,16935246204054),(1916,33350330547),(1917,211743),(1918,17212540022453),(1919,17136296487583),(1920,34288004767),(1921,20218434833926),(1922,11016496292491),(1923,17135753573012),(1924,55677125),(1925,203557),(1926,47270537),(1927,26486067365),(1928,24202299088921),(1929,203589),(1930,207629),(1931,17555565090880),(1932,15212553781407),(1933,25549431977),(1934,201523),(1935,157479),(1936,199467),(1937,17143954770068),(1938,30654171797),(1939,28506688165),(1940,52529829),(1941,17132664728724),(1942,4403550420481708181),(1944,5987717959399545356),(1945,156459),(1947,20899189512232),(1950,4403550420481708213),(1951,6697975105284778),(1952,66974966),(1953,17075373435059),(1954,4494221511301360290),(1955,17556950320290),(1956,3447376687783026313),(1957,16317309628629),(1959,8354875116201114),(1960,9998692604721684),(1961,16797136956052),(1962,12391577135651401),(1963,24202295917081),(1964,34289608370),(1966,8989294401258658),(1967,8777913827689634),(1968,16929599864470),(1970,17141404632728),(1971,3030314182094467904008),(1972,33484288183),(1973,59091664),(1974,566865534806481813436712090),(1975,17548607307417),(1976,11056628142729757),(1977,30256742033),(1978,59095241),(1979,8989020060222626),(1980,7444104398663094806),(1981,30256742041),(1982,11839114384521),(1984,3771846210603000457),(1985,30256742553),(1986,14661857919129),(1987,26759229106),(1988,25146769038),(1989,1154290462286006700283014),(1990,28096676493),(1991,7894377429545110),(1992,65398935),(1993,66974879),(1994,11548799724179985),(1995,4902701257823887886),(1996,23380884744733),(1997,1750181518664540686),(1998,8989158832432290),(1999,146193),(2000,13834129842830),(2002,9998210895723034),(2003,34290919640),(2004,15829951401615),(2005,33484826777),(2007,11546532117254664),(2008,30254906520),(2009,15491466869912),(2010,4295532332010000551),(2012,61972591),(2013,6147068119103343638),(2014,34291162769),(2015,4421140471510807190),(2016,9998211568384537),(2017,19662099986969),(2018,15487029034649),(2019,7931348507765908),(2020,54365329),(2021,33484812405),(2022,8989155074337442),(2023,14868009003144),(2024,850138279326084241416),(2025,4439367835581754505),(2027,59091657),(2028,5921439235773062),(2029,30256763537),(2030,17557220590754),(2031,17135753573000),(2032,38401764895),(2033,23932512403),(2034,16868814727348),(2035,33479303328),(2036,20218437193225),(2038,595841864647958121852769412),(2039,16930540701334),(2041,19657938711054),(2042,33479309520),(2043,23123008132),(2045,11757088458445326),(2047,2092913041244194824),(2049,7047339814490758),(2051,31595798214),(2052,2236207380934359090338),(2054,24202298039885),(2055,11839786261130),(2056,5984022775290934796),(2058,14592735267477),(2059,34290891963),(2060,34290890399),(2062,4087236379032089),(2063,17557083483807),(2065,16999254146714),(2066,11839114910340),(2067,30654171789),(2068,11972938083379780),(2069,23101470237),(2070,33193800328),(2071,59085472),(2072,4438204754808360086),(2073,3085761198471752987665),(2074,3898442266671648901),(2075,6026877271765955601),(2076,14864923570824),(2077,24202298038801),(2078,8740318087563412),(2079,14868008937993),(2080,26749511816),(2081,34291184366),(2082,11635106588817),(2084,600766304713848006137896),(2085,6836922119429764),(2086,1792762621682012202116),(2087,27971654671),(2088,16386289659562),(2089,12875144177811),(2090,28506688141),(2091,17213353486002),(2092,3811453721503374023194),(2093,3718009644050841617),(2094,1968078748045682224273),(2095,16797807241881),(2096,14868010840712),(2097,34290130107),(2098,1995857161652729356420),(2099,32939020485),(2100,16661573108898),(2101,1206513730503194565161998),(2102,1163827537165161588665478),(2103,19662099986966),(2104,19670830431773),(2105,1533938093599765516),(2106,4263158245243404),(2107,10068163423644689),(2109,8812267649988250),(2111,66974969),(2112,4602343361617167522),(2113,17488064594497),(2114,34156376161),(2115,1921998826287517700668),(2116,24444430873),(2117,47270111824),(2118,4602484650471949474),(2119,8742591207139507),(2120,30255718603),(2121,16383071587487),(2122,3500820990655270020),(2123,11841933744778),(2124,47737369),(2125,2290824376312674841),(2127,1750498175462418449),(2129,66972862),(2131,2236207379969595496098),(2132,8809175004830362),(2133,34143781448),(2134,27971654854),(2136,7294181519731857),(2137,20149464254508),(2138,34146927188),(2139,12942121703469),(2140,2994940296313369),(2141,8316453904472613),(2142,2310066204542041142410),(2143,66974398),(2146,4087445900257821),(2148,19364385929),(2150,25543392915),(2151,13081841319566),(2152,3500750621911618697),(2154,15147331820165),(2155,8388202041261710),(2156,6415949295079045),(2157,8986678219326612),(2158,16243078552228),(2159,15212555105962),(2160,4403268670215762066),(2161,15147331832453),(2162,22989052548),(2163,19364911748),(2165,8988400770710690),(2166,16310720352421),(2167,14592727389828),(2169,3753620840730621997),(2170,4902736442195976712),(2171,13696692466830),(2172,17557083487415),(2173,28494080647),(2174,28494080651),(2175,6626090876424741),(2176,984044991445803140194952),(2177,23128252557),(2178,16310720090277),(2179,101001),(2180,17139786148505),(2181,2254563524284368098438),(2182,55675529),(2185,7444245754626742810),(2188,10280714513697289),(2189,8775843361131652),(2191,4830535838628321796),(2193,25146769041),(2195,16861284100275),(2196,28367202948),(2197,24203315844),(2199,4494256693794400930),(2202,44385928),(2205,30253593233),(2206,61972687),(2207,2273100658525699920039),(2209,34280152735),(2210,17274131786894),(2211,3898442266670341773),(2212,10280715587176964),(2213,3537448199273871401),(2214,13766481745545),(2215,4042487003575779345),(2216,30253596825),(2218,34290916542),(2219,2001853407536631311),(2220,7894380652082328),(2221,73151927405050564740650467059048968),(2222,7755433907398793),(2223,17556949271714),(2225,32005800655),(2226,4493056915609301650),(2227,17136699139222),(2228,8527630232802962),(2229,17556941669538),(2230,30253596313),(2231,8989156283858585),(2233,16655125669509),(2234,285751209068872729145651734),(2235,33476144821),(2236,62473870),(2238,2584130318511991168525),(2239,17135485137555),(2240,8775501788309145),(2241,24202297252425),(2243,17132664727699),(2244,7611458537466001),(2245,2180107296821870860808),(2247,17131724417033),(2248,4492423457056567953),(2249,28389473532438),(2250,11686650724760081),(2251,19364384388),(2252,25140472974),(2254,4511425704497870495),(2255,2995146320525849),(2256,24603868817),(2257,34273575071),(2258,30247042705),(2259,37820973),(2260,32677152940),(2262,8777906835777170),(2263,43323949),(2264,54889125),(2265,52529805),(2267,34290916573),(2268,2649291673991519153169),(2270,2784864855931409),(2272,4087238671749649),(2273,17075105009832),(2274,17075369250984),(2275,1534043924281440793),(2276,4474264344095261),(2277,33479275153),(2278,28506688149),(2279,850138490570293909512),(2281,20036263565)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29870,get4 s29870 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29870 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc590ad450c40e83250af3868b223379f56336854a08183c27a08b6e27190ea35e8e9220ba0de77d90724a4925a8c1926d271c8b600c805642e908235d840e365a146271a0ca17486da1b78b5b16c90ad152cbba6118cc243a4207337888a081950615291be43a454b1d1919d081cb2232c8e1a3368cde2c690ea00f804a00b842a10c91ca2d6890a35d82068218e920508b6e81c83de26f81c236585492d6cb1a43a843210a802e012831e3869f562c88bba2b48b5a8218d8a45283f6450514b070854b1528271450df7e63f48b347f88b2619513b1dd94f922ccb1238691420f09f662d38e8a20b913a22c9f85450d19644ecbce0158b12336954e7e68dba452914204491394f2cd96362a36e7fa51970538bce0158b123379f9a1dd919547fd86665698b6386888a7a08e5650091fe61793ca291915a63251ff3868a468cf874a6988dba22280527a091fe7ee58c322a9c0d500d402619c32e83f540362d995a619888a63093cb3378e1a336940236ea03a7a08e4e0e08bae2e48a2a851882e0bc9da630ca0de3cf8f2641683b625c94110bcc2f24f258673868a467a0986639598cb0149e8d630c7f6617874a5ad586742e91214e6d86650742f31d19399014c43600b805210a82f21bb58b7656814e60ad82a4e050e724b8ec11e5c3827d2879643958b34c18ac24c34d87361805635758a73868bba0c7a2de8b69ef62d1892d627deba8214bff21f8bfd622c8064e4587b2d483e15c2c3822e483b25c29a415ffc7f65d044a72c48e1a0cd887a5ff9fde12958731d2930d61ac7f64c758671d296f9617c7f64f75843201951160fc8065a8582b1d2951d607c87e0f9def62d483e55e3d80e5e5877e50657771279e3632e8cce1928c4214791f95cec7f65cf55f70c7a331571c3861fd83b556fc80a11d55bb0ff973956cc4c2721495f2578d1d56ae1ca16c55a30e78d99567ca0e62d550f008a32d523c1962e5895a67f950d51ec9ea0b353cf275914d2bbcaee27993cd51ad2864a389e627497c211197f1360c1e223d89de83544831208d81096c3aa7cf8259510cbbe6118cc28c8543f5bd9fc256253cf33697c14efce52605445f117812a13e53bb8c087254eac8065a7539f271805521bc81e145886d4e5debe2b452ff6038ea65e5526327792fd081c3f6081522f2c49f9929fca5a29f4c3f1c5871a3b04a5b7948a5929fe1c649898c629f4c1f3078c3e29b51d32c583fa0c7836d472d22e46287f6491510f44391ca27c91d14e4c7025a246632ef866a1989a7e36ca3394e2e16e16b95a14e1c09e895536b283a2851c0d47e1fd967d0aec7020ae9369142d5fa14296354adcea25ab527785a978d49cccde00442070818a0e26f909e2dca1ed1dbc76e4ef513f3c58b293f2cfca13084ca48551372d487e1438d0e244f854644d513f44f9c85497cc168e1524309f9bf5487c02200d81cd485da821519a753c4c8ba3c452137459b0e1549ce147ecc2a17c51df2f98bea354513f438853a719513773d8536746512b44a9136151855e70151376fb853a6fa512b6fd9c0a435c53670350b322d88ba26d805542bc476155d5ba42b855614e856e714455771a855671150af56ea17615e9879156c55a11d506722d88ba0158a0e856457f05c857d415cb8e495501f30a8d993f9cc923664fcb3f29cb214d9cb53f2c55e1519cad3c4c8b63c4805530acd7e0158c293f0d1a26949f853efcba664b4fb72798c313d7dcee3d79b3614f9d013d7c56a14e9b053d2c28a3ccc5da366455b1568f323d2853e49d4f4b3cc9cfa15a9b013ccc56e15c85426be4f17011802a0734f1328389b90bfc03a00882fd3bbe096776457f02281cd152d272152454f214a171152c54a153857e6dd454f6b8854e6bd4e9b2c88dba7b44e5f397869e19f9bb1397dbca6e04e5b009a1dd1a1c68664a4dff0d7808e0bb4dfb0c9a2cd18ccdfa18c9bc537ec67e1a09b8d37cc8c22799539371c51611d4aef0c38aee30c4d576fe867e7064bff386832e3a24bf71948db52dad12a8384b630c598b12d7cb4e3a143d726d89ba35081d60f58e7d199c6668938dae7d5424f093a1150dac3760da831e103454b49c9c6a73a854a6c54ab70658f32407a0225ac4ab33b087292a7d4421de948d05bc16e2064a870cd88728264a6f4999e4a3fd4a4b0fe8b5d28ec8060af9f4a289ddc65b1491b246938e4e2939d246c91a56f875a57d491b1d2938a57148e30408bf660e48d72c18ad1227c54208c904220cde6618547cf10b843217c44833958e5a12047973c88a868c9478737187a91c1d84648447030af82b24fb46d31a287311b2cb061ae42bb0ae94b5175cc667c8432f35e832e175924a491a2bd175c32e1758d7a5e987425b586bf21d98c91aecc6a3198a6d18cc69e71c45d70cb9689165c02a05045632e2908d0cbc32e15896a247d91fa3958ea67a396a9158c32e15893062d39ee60cb85624c18e5e59f947e1fd951220d951251f8a524f09f6285c969d) (ReplayFast.packedGroup 6 0x394970a0aa9d9a039845a4d189724cf445b8e584663758de22c8845a3309846388a25e0c98cb21828c2a4de839e1478d9a4ba8a0624c537b11d882607281926c253234c7971e8e09729495cb924bb95da5839606065925677195c5473c2061148fc2456898e3c09506336a39622091ce4c888462918cc623787464c396de18288c274a53235b995de4d151cf1148fc2456898e3c095060e0a39633792ee57295da58387f62da4f032638fc245693223c08ea20e083262ea97fe5d08e521198cda36e97c65c282aa76680e625c97e13c0c45244e9159263cfc245684524de95061158cda8e58cde263930e5b796e65728ada27a88c203e860a87a8f024018929263ccda7678f3e3d1901240c91ce57781961d1960627a88c2665898e505961d577dd9e0c58e1228a97b62b693c62cb88f25f595472818d7e48f9fe9473c7464bb480b0e09d9e2028f3e4739345541ccda8e592de55d956a5108cde119950636ea381510ccde510537b3f084564c8d956456cfc208184524de8b22647915a8e58cda55199660c98cde1198dba4c8970a0aa837603997ce5fb81364d849732e48a2a23092567ff903e413905e3cd89720ed532357797225cba3824c8596764797025fb96eb4789361584c7465845547336a3964de954655e92e255b83865ac8cde3cb950a3c19975456c2063f0937a6478b222e496ea45683266088466336974a5f38dba5c282aa0dd80e65fb88c22799ffd647c7f65d2515b45694555bac2061149599573c7b21ee87254deca464de95ce5b8c85a4ee55cf1159379563cd964405417348940b281a2794c4c38257396ea4c496e265996b14e0debe897537b5c0915b337874658d4e1f3878e160e7513b3a8958d3f0c452081998a3a882061148cde6628b9244e8e224de8b123369f6632c8e4a2d28dba4e083822118fc2456940a45594124958a3a044903e4f0941677d9e8a2818abe358939b07589bd4e0d3821dd95054ded41e1dd962944ec2061148cde6628a2a4e68b123369f662d2913a64793d25028ada4f188f223d9416281a15944ed13a1d2938144ed13a4de598b5669426225c2b622559831d892b565fc74a515593f2b096f9646c19628953a33b0821a76852af30a88ba8498055114d3a21148a4b0c783fa7bd8b520f8a05e5908b22292a0721f5c0c633794fd114d3a2081991a11487d64ab8ea22b596ae5d282be0e1a13e5fb52af1f58ea25ab93620af83f60809f4264f97ed1f5d88a0c798225d096a20e18e5220ea3927d296fa3c88e223f187d61899ec1114d2ae64693a23a8831e5ff97424a592920e18e5220ea3224d5997e5be8e2221c87265f8862611496b165fccde1d1962965dc60a64b59671829f3e64b52af4e8991a08199665d287f60e192aa2c892ae07d936253e97ed659c206608591b4e88a466469dfe21793b964ac7365a8591b64693a2081992a655ccde3a8962a1d196f964ad73264a593f37c97cd64ad82233795f607593625fb980258d860a7cd59275fb8ea25f8591b59693a3646992a6498cda590993e3378b123888e4a36e92be504940a8e093a164fccde4f487464e8592f27a80fa87a59272c499263378e227e591a24138f367e08776576592b64a992e6464a2728983a964bccda5908cde504814a2e492be50293a20658ada23089ea18280fa7e894162819a8d64ad92677f8cde1d8877656d5927337991f1d28776572591b081991a3a8941e1dd8cde58a591b5098cde1dd9635641c74a50754575c093a73a896f9459cea25074f7f1d287464e94e9b3a687952acc31e2ef8b220fd94562ac838e8584897459888e2e488963df50c721c87261cb864612a90c563fcb120c783fa2929ef681ca2fe0238b5282583e163acb9229181964888989115c32611558cb0e58866854573308695f5510d5061d1951d2acc31e2c88e225109e0e8b291c229082a22ac572721ca2b157ada325b153c73848baa83883164f153bb38883264ee526f0e588667c751170cb9f253ded7328de9725081d95a081480b0e09d9e3de9115081c2062029986500480b08196fe202820657a926e4d6959262dd1e25f9526f607926d57ac80a294926d523cada72a54031fd974523ecba6672483f0fe9edd202d402081880a5bf95920e09d9e0c5883e77d830241c948e4d68ad65f9a30680697ca23e97f9569caaa2b3a311553df6a62a54fb27b81963ee548f27b97e5500c206606480b49b8206606880a3a5805621f91aa4a78d7a1208d3a3668cca288480b49b8e9646a820611d880a661935a5fe974606489e20e18fb94f2c8f627395e9093c0e6093526f65682065088206496c74a5bf51ff105a3452f3ce923a38ace8a248b321f85f9081c8b22f3820546fc9d6523519f022a29a0704bcf2f39865452c6fe5694bcf2f3805629490ea012802e10a84324f29149081c20622c519716c938616e4207081986542bc03a0c6a0d9271c5b264785b9081c54a0818e1a7d58b223378cda0f09e822db89c643a921a)) (q (ReplayFast.packedGroup 6 0x5cd8de62e5819603d8af649988be7e847330ce8b9a7fa89ca2c488da7ba87320e18a8a2088c561cf83125a3969203d8af68ad47335ad972a5cd81961cf9706379967d114cb9a7ba991e5d294265c097ee5f383860c480f62bd8a8a208a2b50cecb122e69eea1b29eca2ef936261a931e4af933e20e87323888cde21c84524bb833a2088fe11ccd8724af433b28d83391b2cb9a7ba9eca2c48e1a3b986ca0cb9f4e72f8dd2846466f388833621c84521b28ec229b873237490ce19b802a3804453388833621c9fde37984520ba8ff5129c206175870620493525cf941a5ce87a620882f65a782b2129873e5bd44a71298872605883a6f447a75cf83864a292825ce8b1219d814e5f688da60593be2e581965ac97f220e8f223cb895a2758fc64f3898e406898a26487a63518d4a28b8a323138c0a3ec874a18e48db281821a84899c1204c8da2e69ef623688122e69eea2dc83367c486ca0848ac229b4b732a28b9a7ba9cbe219937e3748dde30a8b7232295be11d81ca20a81926cc8e7a6c84c8b3778dd230a8b9a77a886614585f217e80d60f68ac1315c76259d4b734af930e1cf93052b0cb9a7fa8a067ba8e4232c890a77b48db3da941a23696f677f87625a748db1d29419204cf6a80c94262049ed627288da2e6a0327ba8a8a5f396ae20182b203d96461d89695204e03260547072048ea21c1820617588123228b0628d8bbe2b0831e2dc8c564e98e2221c87261cb846633693a276b4c5739b8dc12dcd92a2dc8ac35ff8b061058ac244193a6388833621c94765c6a19a32b9e327f782128259dca2ff88227079a4e20e931657593d92ffcb063799f152b0c6f633e941d1c1c81208185d63a88c8a2b08bfe1c196fa2a1d7320158b06388831e2178726195872e28d8bbe2b49f120e597322a18a3a3b0812e8204bff64a8b730c78a552b0ce6e1059ab66419455204cac22048b722ff8c5637092b63378e0f1d79635370e2125154c572ff831e2b0881229587365ab4bff2b088122ff94565098cde8bb96ae1da96352ffcac22048c565094b732b09822204c5d62dc91fe3b9832e8218d7601588112dcc31e2958bfd2b0c2060539815295c2e6597a20e7664a3b0b582e282548db80c9361198c8da29e45d759085d518acde61ae9e79175cac208185d63228a5639b8bbe28e91660c783f6782862a2a4945518ac3f662288221bd91ae2d48b720e386627058ea25d0862a5a84a3b3228a3a4594a573a8965a50745d70818ac2175833e3228dc22958cf9370cc8a8bb8cfb39b997d175cac23a882062b0a24632292960cf92921754c8b39b8b3785a98052b0d64205382062b0982246992aa2cd942666094268bb9456315ccde1d496352cdc31e0fda0b9175c202219926e0cc8cde7c885d63748aba6284ac385a98092a4d84633090f1295c3363888b0608088725c99da22d4a1c276b87250a9c2d60a948132c19f4e377881128ec31e0fd82e679549bb26e8055251c74a1dd95c123edc0a6fd90d611d48130cba0862c19f4e3748d5e47d91561cf92191e5c42e10c85ed114c33638890c50f5c8065ab430b2e495e9081c3d608189462cd87962ea845a114830a2948b9228a9402564935a5d197e6394a37a5ac97fa3c88a0677d905e0f389568274207114830a8b68a060f589465008a520818b9228a98264d697465f997fa0e18e5223e430b25184520f5881228e845a101a05e0c287624ae940650381968394a3b0c28a4619d82f620182be2cd89460f59746508882220e925a21c9bd10c2cb3625183d65d194224a692a20c248130f5881211485860f59591204c896508430b1d28309161ca1e0809ee60ff8b522f88aae0f8430b84d883a39483861fd9f823c88fc61ea8cfa16187a63688f2a41190ee2e48ae22958c562ea8dc22a490ca383881239f8f8a322830a8ba49471148ac22948f6a25188060f595924d697e60e08a3a8de97ca3a697f92b0c9460f586ad251c9460f596aa2288b360f584523da959221183825f98a524d691e25aca37a5bf8f225fe86422169df62818d7e7c38ac20f349470f596aa5088946620877658c4e9b35f89f92cdc3d608198252cbcada27399a12b0c1d627049470f58293496942104ce08a0b481326a5a26a251829207fc05607f4abf49491d1263cba682c479720e884654f445b0e0838654f4453081923a0f5c4523f0915a116898e8e58e9a0e088460f588061e59f4a36e8f221199df62af81d620183827d28f224099df62b098b25b9a06e28e96ee76c96dd0f5ce9a8e58a460f5967633796e23369e1262288225a4930656d92221829d150f5c8468e58e1276783165a493063368f3e4048f420e08baa28a968e2b689ea2cb8eba63a969a23c8b362558a060f54e9b54488060afa39655d92de0658a263369569263d15a1148fc2116913a3a8884660f898e3a696a1263d93e5a849730c98e2224cc85a1c9445b4568baa3f084522638f028e58cda54183824738326337846636e92564c887f6) (ReplayFast.packedGroup 6 0xa784fe0fe959a0e087a64d89ed61a989ca28197ee22388a6600819607899491a9c29e13f83fa56687a64d89ed628197ee8de980113fc1163a784fd18dc8725dd44ff0a794260fbc77e045437f0e58b9a2bf8bb228d86420cd885e1c7837e3989df90edc68a47e43b32b18e2a804437f0df8e361b4429f2e68afe6829fae7b58056287829e29683b20fe8a760b98dea3768aa28ae8e0222f9f9e00b802a35783ee19c84fe0ed87ea1b843b7116958255d95428ca8b9606583864088f360ed44ff045874e4c343ef59ba0c50ecc29e0ec9f610a7ded62879a0a045832e0fb83fa0a799866228d1a127c74e0fc445b04583f238291e276783165f5a3725ed43f354786365b9429f7eb9a0a2bf8b9a2ec8a361228bb66518d6a242802200d99020a78d0d0fbc1167d883f24ec43b3682805611642075ad9d9e5504117081825a045980d0a4ce267a041170ec825a0459ed62819dde0a483fa50084020fb445b21f8d7a1f382d90f1c87e12042db21f8d7a86d82da2f343b311699860459dde7b583b20968a065f996fe0a483fa295831660983c65fe429309683b20a4445b20481150fbc9a629543d720798c90ecc206096980e04583b2127825a0fb88720f58056656929e11686ae1a9449f045825a0ec83ee21c995a8d2825a5f9825a4d681162bf8b9a7ba9dde2e58196609895e5d194225f28386394883a5718af603d8f227e8898e22f98866128a7286a9209116df12084820e0e588720cd8b9a28d8bb2190a2163768dea21843ef21c83d601583362e683fa0fb8f5a8669f0a5ae8a12307a0950f5c21a35f8a0686b43b3264825a65683b229583d620195be68486a50f5c1162bf8b9a2f48a0609689a50ecc1162bf8b9a2f48a067ba995a2649dde101825a11687c625188ca0ec97ea12797b25f48a2e0f5449f3948836096a37a5ac97be3c88f2e77d8fc643b8f066809aae1ea81d62a584fe39f8d4221d992e1274877182849f17d849e58643b30458afe2e68bd22819eea656825a4d0935e4d28b9639488763c883b228bc2aa8ae9f9d232d57246d91ba4b69596559957e2e596b22ea8e522568f223cb93ce41790264068d4a3518a2e28c866e232a32926bc2d682949472519319269d35a5f9a37a5fe4993454811521ecf3e40a89ad0fcc33638c887a1189e022dd95320fc48134548811257cb9a2bf8bd228197f9251cf7a54f43d748081e227788f63cf8f463c990327a88b262694117096981a09682064bf825a84281160f5825a3a5887e01589464a7a1b5251c1160f582e644548130969359045c25a2648116204940256496fe62d9359204c11610383d67c288120cb99f5204c25a84141170f588122578116251495f204825a0818ea26569811204c25a20496aa1cd96fd204c95e09683d62a38a565bf9d9e77d9072204874658c481300482e633895a65f29e822b98b6e204959e5fe4a8f46a8011257c20609692fd21dddf62638a8e6ab41172c28a362ee8e3221d99f62db832e56782e6045452735885262574aef86aa1c616d4a57096959119bc95a19b4993096899239b8011264c25a66198250f5c3d6251c25a48e48ff3068c3a4ab43d765683d5204e01a5f947c709694010f5c25a0a4433b21f8d7a0808bcd0b6c2ea0b6a0950bcc8b622e939d096c2060ce82f22ec8b1223fa3962518a362e69ed61529eea281937e0968e223378326439872a29f8cb22b0872e42b802200d9dae07087c61eb860d096ded628189ca2e69eea152825a51083d60e08812201969259d969a2d8968d204c3822048b6a18d48135b987365a443d7152a39620487364c1425b0968cde2e69eea152a39661983d64c496ea584425b15298427b58a062728b9a7ba854a8e58cde619957a4b8956e561950a06580fa182992e0968efe0aa90125998aa1251c8fe8e593522518cde336958a26493aa1159739264c3825f696b23cb8f0658999765f0494723f958a337a3964d497da5bd9626767860a3d18cda3c1992e5f048ff7d88cde50687765894863218837f778837e31048132e688fe4c347a72e688fd175cb965f644533a893610bcc4520bc85d63a88cde58a875e5a845d71758cde1e98e0e4ad47a75a9875e58b47330158a0e42c47073478b4a7969ea51b2c516553466f2739ff50bcc4528bb84520bc854b37985490bcc45217582f23a894563378f7d0bcccde25182f1175cee6619454b7c88a55129cd8683144530818452601986685a44530ce82061149806129854a85a44a760197da129958a5cf941a20d8aed129c4521228b35114c4526018b8a5f6973e85a928e50f928677d90ea41c941a51a9e21114c88a2cd433b1c185d6081833a0fe9dde6299352204973a0fe928e4a1973e60583864ef8baa77a964a5f698fe2df97f25ac88222568f3663e8b3d0cec206175870620484a67b28b9a28d8b122ef9eea236866e0ce86ca114873261793de4f494120e196b22a28f224f08fc67b847330ce8b122368b9a7ba87321fd988a5ca971e))) (q (q (ReplayFast.packedGroup 6 0x3a894f5128db2675a9a9e7599b6615c84d212842fb2d89a226a99aaa3839a9e69a8cee313881242d82f93aedcda7328a4e6e7493b321893a7b54e9b22a92e53a2da226a989826a7401768882460054b6308f9b326cb8b626bc4e033809a2208a9a2d38dc8aa530455b16e8559383e3166884e0308c823e6b04dc3050814a2c88321344d79e5e997965d897863449771034c0d20874d6b3898e85354cd5258c4d6308c9a4d357d35a3a99355354cea658a4d4f69e9aa64109a2d017c05e35391020489102306805f3539c5a01784e26a04d4f01791023538d5213684ce70e4d532e48d99353c05e35384e66974d4f136805d346d67213784c269a412309d9c0d017cd9a44081220179a8202285a205c8d19017c05e3664c1b0228c19347c5d2756405f04885a244081720179aaa0228d1b09e81c1017c122440805e09f827a693405f04885a244081723468532070805e02280a26979aa641f8cee314a165346c4761c2808a343da5e1599aa533eccee8594caf1729cd1048d1020488d99322dd6e722824a01a810624389168d99d65307c24a08c9b69305c26270045031ab850230541230488c1e3058c09315cc8e4a99839305cc1611d85663154b6333b8b61307c0be1ab85321409c5a748806a41f8f5212d9e05140c5323228c1e32b9b727238b2601a850241f4caf7f48f6e12d8f563e48f4e2c99b55322dd7a7229fd201a8eea41f4c1f14c8c1e7209c8e3138cee7f48f6e41b8d25307c532168806a41f8f523d584b63e59fd279b85d27574bdb2f69c39048c1223078c5749081c9307c12230284761598c17072827e70a4c0b7c69c0d2f6dcb61599cd1048c532305812272d9c3a7349b5a2fd8f4d048c5321ab85a205c85c60488c1e2f68c5e1068f661f28c0a1e24c1f6d99b5e6d897ba106478b747878a7484c1b87285a1305c53216885ca72d9c3a7348f4e3d58f9679b85d273141237169c826d5823201b8b2602e8f9a3b681020d29b8a6fd809a0484bdb01a9d667459b6631488aa2f64c0b1068bf73d58f962c94bdb08c88ed2f3cfee2334a9731884320328b56172808a61481ae457494f0318a9504ec0ca2e48b56050813a24d894e0c98ad238a901d11cc23a489861611c92692e4c0ca13c8b751c0cf161c04b7f535877a52b4b77022827a07e4b7325d8ff92d8dfd23dd88112c9c2321854a9709b8141057c15e6244a8f31da04d29dd2c24d980f65134a734b2945203e94c9295ca060874a3321f8d7a2f341c714c81c528bc08a635484328b949652988425204a2f52694c62139485269cb522d3887e8118e8923fc31e23f4993567820a35f909e2d28aa67d9495f4ac93e203e938d228c95a228485321488465c548cb0458b965dc48972c58895228cbae4168f3e40aa065225c31e7e3488f305a351202e37a5de47f7722867e75247bf0a88b291edc116064819e4ca477f14685fa1e885ed1d9d33664697611a9e37a5e145d71ed87be1c9449f12792e603f9325127c0f603c95e10e3ce2a1968ff10cace3644642070ca838e7c741171a981163a782050f8da827468916745420708183e26569821125da820899b5d0f8c2060f8811510ec39610e445b33d83f302f8c8e1258f7635343ef1ea816a84b84f90f8c74e5be429f40b9a05096cb9217542070458e9e0fb8a52081911e44881160fb829e23283822eb825a2e48ade28a9a0a6568d7a4d3930e4d18e0a76783162028f3e3d08eba11d8fbe23d8e4e4cf9e822848cb638995a10a7c3ee0a7825a0458ade2e4820629493624b79a0a0c783fa4d39ef68b693468178b52272895a4cf9aca0f881d67fd8b2e40a80e6774a05247443ef0fb825a2258116509995a1d393d10fbc3ee0fc995a60a43f30fc83ee0ff887e0808bd90fcc3ee08192be65698710fbc3ee081825a4d8959a509974a0ad9f823ca904672497ce5b197ed0fbc2060fb998623243ef09683ee225998650943ef08199864d895ba56642070fb8766661820618288a60f09a0a65683f211691e2338960d081c3c2682995a12787f608197363d181e23c19f2e5ca449f68283c212781151d9c1160fb825a5fb83821d9991e5aca37a3ca98024118d7e38f89fa41597cd1d9c1161d996ae1df98821de96351dfc1161d397010fbc1160fb877e656874e547477f6078116656877e1d381151dfc77e4f443ef56688a2045825a2e48ade0fb94260fea2da8178a065fb97ce600819664688c20aa888e7e849570aa888f03991d1096c29e096978e2238a524d4488f0a7888e0e098165f69a0a06597f28de81e227588a647b49472559399223c29e096978e223958923fd87a7bd48cb2949361223d81e60547671d9811521dde622a847232758721218c38245148133238d511c0d0b254a44931248701201c9d667f47cf22d88fd1f1ce622fd47ab09791091c7cb9248146d301b91f11abc0a263b46a73a98115096ce3a096429f0a79ddd16ccb9a2bf85c216c84ff05c9a0d0a7c1163a7829d0ecce360ec429f) (ReplayFast.packedGroup 6 0x1781167479b0a4169d1506acce24409e520178116335415703380423378ce244084f60558d9212f9e52288899a06a82fa25341ab7479a8206a9d21055c15644041ab33b8c55055d0ce005894d033c1be0fb8156162804233780ce366826617d415706f83ee14c80423388222017811612fa366055825e09981aa1888f9a7859e263b6841e02f8c8a3d39c861b49c81055c1be0fb8042338a36606e81b614c805e045815609e82763d09771055cce28d98222017811612f815636481aa1888f9a7858eda10780be3228f4e6d59c86720897611c441f1079a5d06add1e7169a827469d162458b71055cd9a05581aa6a98522697415771681566a043ef0fb90aa0fb809e0738042337816a25f43ef06f85a241981723d980423378f16033a1a211d84be13181aa3028d9906fc8ce027a1ce010809e06f858a337897d06fccde0fb81be05c897f64d8011233c04233785a205c88ce02281be033804233793d63d9801261f85a23338e861479eed08dc23674648cf13e8041148cc5236486ae6aa9a9e33e8419143c50228c840d140c50e70344c73439a81107c41a6a742d302498c5054c11657e4043010815235e8509054c042054805e0458f6609bd1c68af850906ad1021408d99055dd1e3149d2236682660739b5e14c9466372415301081b1048c27670a40833908e467e98dc1010c12201080820548c0214c809272d9cd2017811606a9af20558d9a733897e1078cda5d3976a38d89da78b4157088826e63b9b5a7328156186807a260852106ac27670041534409c3a09da1fd048c082047dcb61399a69033cd7a0044083432804213384c67169d1e01781160489b0a0549771010d0b604788ce69a8092658995e7348f6631b8c02786853219d808238e8cda0528142370854a0108e427afa21a7368cea3128d2642890d23f48dce3688eba1b19cc1020d0b604788ce69a80826e78c82736801265681a9020cc0214c8c6e73480ce16282d272c8fe633c932e3399cca324890e3138081033cc6e0249962657841e252814a0508c9670080ce0d948cf04784e672d40830208bce34a411f42d811e23384ce15690ca3d999b666e809231b8c02336814237080423bf48cf04790b643284ce3d999b666e80923eb8c6e336858a5e6814237080427af8d6617d478b4cd80fa5d8411f42d811e13390ca10799b666e809231b894a052814232580ce0d99c0d107c05e0458fe64cb8cd5047c11e42d42d33eb8d922dd858a224411f04790ca0249022070411f4328fe6366932e1e284ce3eb858a14c890e4e180923d99d1e7469d167378c4e25d8cf234a909a4289e42789841e2339b5e020816a6359bb60b4811e4208a71433da827469b0a090894d432c4ce1359a8142dd0b672d84da70e50b713184ce71644cb34684ca716406302f8061427daf21359a2141fc2ba4ed505b2609771335ccd65dc504372c84d669e502f6bc9a6a0909ccd40acbba0248cda3705023252a2993fec50a8aa81b13fdc94e3fd89f227797f53fdcff65d489e25d64ff75f28ea65f14ff33318b224e54fef4bd9b553eccfb26aa4fe33a997d13f0ce0e71b86826e24e0f19f869e6f04cd73839d6e3359b2d3efcaaa6444fb369e92f668b48d728d88d53dfc8c22cd4cd725e9d6516fc5be3354e37004877a3318cda2398e0f66c897e25d9b25237cafe29f405f0178d7a383805e3649ed638d8d523318cda2378f7d3e3d22a53c4f8b4cd935a3a793613dfdb1a7454e0f383805d3dec40a7034f7785597c5132c4ca6a044971259b0908dc2366d741e707994490d9c3660d68ad13d9c42a10c85a13d0dc2a70889767094d6335881c13c3c03600981453c0cdd23ac4e0f35e8b61005c7ca0054d6302284f9357d4c253c8ea653b4d5353c94f63a794c1324dcce25d9cc9114d3361149355307d33649d8f0227aa10d2dfcbbe7f64a7346992950b2c2ca679494f35793351f2c24a08f9b291e2cc9231b8ce518fcc1e6a8823a68b450f3589b510c8c0924364153260897e745a362746405f0548cda337805e3668e367479d2266d99ba10aa362745850e2878a062c480568af863e6c2855a2608a725379a8239e8092300814a050894e74488fe0c88516388888118fdd1e3139d2202790aa18f8fad143c05e38d9d1e366a362745850e017815210a809e383804e1cc81c11ded9265dc463f0709cde14c816a6d792f63e387ca1e2415318f805e31b8d9a38d9d227478b7e1de8a1e2849e523399d16327898272d9b0a4679a8213581511dec63e1de4b7f2df94511ded4c2354877a53c463f38d805e3389e5274584ee72d84f66a084be3669d22747863e2878152143db0a26094d9054c09e42a81ca0709cde14c8152143463f7949d1633b863e6c2898253594ae3a994d118fd0aa737845a39b8c5618f899a630827e28841b335495f906ace3e5e996321d196fd001c1aa00181b1034c21e0348f0d018c06204148ff0fe88fd3c0e1565d64eff1479ebd383e2be2d8d4c2204d4ee)) (q (ReplayFast.packedGroup 6 0x47851634284320bc9eee3a18b6e395a2be0bc81b2365a0d20b289be3fd404f010811e1458d0a10c85ae013817205f822e030a2be06c40c301380c22ee826e3188d967bb828e3a18e567aea0d232683663c345af66198f108bc51666182f211d8042047851610c98528af81b225386021688d966d7822e746458f1638c6234284323378cb27afa20a11e8c427a280261f198f1145c11e0108516148c58e16b45170048516010811e36585220b2862e166a20e1dea29625e85a118bc04216bcd0a2fc45a36c29af21309ae5145c26e14585233378509145c4fa14541eb07a852274687ca6a8452309082466a0451709b893d07adb0a1f29a21057c73e040411f07a811e057842a14585221cca2bd148ce1a03084f640a451707a811e024815e10a804229c85f60318cde3368cb23009e1a051839e3878dd67d544cb3378799047c15e01081ea31e842a3378d9632c90b2627811e14244c7745897a746445b14f9a790fcdace6c98a4e6cd411f432811d005c0166a09b0a0909d19057c04207a801205784c61cc851612f8e6e31e842a13d81aa1328cea34d8476116853e72c9cfe0fc9a79116db326bc9afa1169a21145c1ea01085f602785a67fb44cb1329cb5131c5f6057801239b804207a84c625384be13d8d9600584ca40b44c702785a6812415f01081ea0048fda06c85f6131851634d8d5e0458532088852209a9c0e1868f921339e427359cb20579af1148c04235781165dc842a4f58c7a7bb8e8639581b23f68d968349e5242790ca733897a732451707a804206c8fda31e847611e809214544c710a804231e93d612081b23f6894e1488d367bb8e862db8e5635781165dc8196365a0d26ca84c63fd45233f68c7a11d847a18080926a09b0a0908d9674645174329042427853e72d44c726d8e82240a10107ac1ea33784c618381ea010801217d8262318804223e873234d81aa357811649145035d689ce5df44cb7379d221169a8106adeee06a44c707a860e17d816a35844a364c99b614d8001125c9368a341eb07a84961cc850a06c91da8af449707a938a17d804214281b239b84963658cda75c9cce73d979a1169aa1125e08639589ca42c8cda4439e8d07ac5f217d826e07a9e9209785e90b2dd1a56c9ccd07ac1ea16b826e71585f509bc4ca3469cb507ac5f611da16e44284ca3f29c3904edd227379b5e746899e07a405f32a9f51010c04209b805e13b85ce168405f09b804201785ce156405f09b8d7a09b804217385a24e1800a3eb85320278502010826e1798d92017811610b8d6630a8d7e28f8c3a04e8222004850a1de8cda7afa04e5f782ca0328b56466a2360c991710b2c4e6128413b28f9386002809e0178116010842e4cd813a08dc63e08d9a8109bc05e045804210b8d9a3278496156910213b8c6e17285220bc84c62868ce68d8826e145804244084ee3278c6e3398f760b28779145c4ee3278c6e3398b5678682824669e0e1b784650b2c04210b8c9e156910213b85c631b805e0458e8a03f93f62c8850e145851e7af8c4228f82ca119832632083750b2c2ca89f450f31b84ee11e80220299f9e2ae44c7010855a44085ca017811612c841e4cd44b313b894a024988d125c4c61cc8d9a010842e12ca2d628684961488a0e062805e04585c63a48e8e2aa8b4e1ae8d1112cd272010842e0178116366850232784c62868ce609b849642a827e2e484b28d09fbe3de9bf61379a4d12cc49601085c610b805e0458d9a1408c9e1318a1a339826e42a873227280e22ae802200e80de48784b286e851e28f8e160b28ff22358f761de93f68e38b35131c4c612580423668b9210b85ca0bca2d6143894d148c5ca0bc842e1718481131d27213185033318011131c496010805e0458d9a17282f205c8b92327842e072950e070851e2ae809a3ab8c4228f9336140841610383262ef892e7668ce5125c0423668b92327805e045842e16884ee0278fae31ba25614c92ea00284960888732286827e0998ce68af826e3dd84c64fd80fe12844c77ef8b22816a27d128da8218b8d4d125c5a2027a1ce01085a213b8d9a2e4805e04585fa4cd850210388725438ab911cc08211942fb253a2be11440cf1208011010c0ce3378041033c04211c80ce13d9101033c47202280ce7349cb6017811601084be13d8cce3389c3a2f68c520be822223b88e60219cc90bec0420be84730339a6a7349cb6017811601084be12591026bc823e15c8ce21888f9641b84722609e52732449701080ce69a9cb613e809e125816a1289cce09981c1128c24a305894d125c0ce7349cb601084be6d6889e42a9cb111ccd2e2fa8d31107ce0212543ef4299fd10bec4f6306427b0d29bdd06fcae63ed41ab61f8e85055c19683a40cf0108cde033910201084f6033804233381561568f6606a8d921cc81be00485d212041bf01080ce0558ce24409e5206a8d9206f8222017811612f84a21878f9a3dc827a5dc8e8a2609fd275e427b6889fd26cc41bf) (ReplayFast.packedGroup 6 0x53097727ba8a122d2a2da557a37a27f9785010c51606e97aa0df971239493f25db82221fa94be06583865ac8f223ca8f2e3cd90463c18732010975e43080f65e39ed64fc8af65db94be2e587ea2088a065e097067e886da65a473352f8baa4fc87327eb978d1ccc1962e58a2a1c78b3e26388be25b978276c978a65e41bb14593f6145837e1fa882614c97ae53088ca5c59772394838606596b23c88f2a3cb90063c1901a1cc978e7b589ca2848a06166863e1cf895a8ca9f2a45381ba231a0911ccd4c243087821cc473f03d99710dfc5165e985164fd85160df85071dc96890dfc5161fa94c25dc81960df863e2819ed6141978d0dfc5165dc94c2065924a1fa89d68de862e1cf978e5c18dea0df87571d696d51cfd4c206585051ccd5fa33885991c9ccca40747170c990e61ca47030e294991b7c8f62bc8bae0c58e0a2cc90fd1b4caf207891691afc1164fd46bb53c81165e9463f53881165e1462f557811650d45af35481165578e3e80e40735458071166d7625f38e9e5f245235488e7a0f444cb0e0830e13243ab0c483a9145c1163e3450f5e597625e18b2e5dc45074fd94c20ad8a265d8878233895f90eacae20ad8f1a0ea44cb2b891e60ad8f19131c7961df8059128d552045942d11cd32604592c5116d68a84c93f5114d7aa1539711113c8be23c8912254975d0f8c33e1d587525b442fb0e0952501cc07211396d908dd7ae214955d01cc07208d42878668eed08dc50654641eb192872506dc2020a1405f0fe805d03bcb8e8e740cf1d58919017cb1681c404f2f58aca48f40434cc975e27a976d00dc0ee013803603380d610b85ca17780421838c46097975628b979a2c7805e004995a8518ace39a405f0978a2e10b97560228c46114832611c4043013803603380ee177804206d995a017a14506dcc7a2fb8d3602498e6035842e0048a7288d938103bc04e00d80ce179842e01085ca17781b63f6845a1af80123fe8a723368f7607a823611d80ee03e82f908dc04200d804e17781b6033845a17986be3fe81ea0048cda3dd8d963888a7212b842e0e7877a2a383e200488aa3c08c1d07ac0123368f7636582620829fbe1de8a8e0f891d614093f603f9aa106dc04e00d85ca1798042183845a1af8012388823606d8cda3af8f763659e4e0f881ea22a933506dc236116804e00d80ce17986be172860e12b80123888a72177842e010a1da4be839e1de80120108cda3c08d9606d8c1d08dc45a013803603385e61af85ca18384ae0048e221778ffa010820a1318cda3af8f763659e4e0f888aa128847608d80fe4fd8b2214344a329c804e10b84a201044c700d820a116804e03385e61af85ca18384ae0048e2229c85de10b804287692fa128c39e1de80120108cda3c08d960b281b61409d61116c03601380ce114c0d62ae42cb06a877908dc45a6a040cf00d804e17985de337842e0108c6236590b2033422f30386b906ec38645b41b71de8c860b2889a08b41ab3df8f7500dc03601380423628d9606a894e08d8b561af801106ac04236282f206a8c620138c9e00d842e33681b6032814a2d584ca1198092022860e34285c63108daa37e41b70108d9608d804e10b8d8a0bca2be00d845106ac036013804213c8d96337823625340ef1489a8100dc4c63c485ae06a804e10b80423278c6203b995a7ae8aba3a1802200d8e260e781cd03bc0121318f12013842e8af80ed04ec15251740ef1318f1201081aa16b8fda013842e3658cda142851612a80ee2a5808a09da23617e81461c59e0e1198a6a04e81b611d811a128870230f41b73dd81b61de90f23df413b74584da72040ef3658cda3dd8b6204580ee11d8bf23428d06438877a567850103bc22206e859a65b813a0f880ee1369a5d145c2223f6850a2d58c9e12e80b63658b62045921e04ec532166813a1868f927908fb2137851516bc4c60bc81aa013842e010862e656863e16b8482171860e11e802212e86bb3088d3d16bcc0e31e84ba183803616b463f131804e0108d3a0bc842e18b8d367bb8e863279eb9116c45a688462f18b80423188d960a28c02328860d18bc04200484c60bc804e10b8e1e3368f761de81aa1428d3634e8c9e365839e0a28f028838f7e0b284da720919a7868b224e045a3045881106ac1aa1318f12013804213b8c623378ce232884760108d964388c620138c9e10b801234f84827ae8e863418e8235781165dc850314089e62749751148da7a14d9a5d06ac04234d8d3a1318f12013842e06a9271145dc8e3fb9c490a3c28e3e08289013c04e131cd8a010436714f9b290b2c4c66c2422f7559b2225e9d51047c8b622e89b9013c11e0108522145811e010804e05f822e34e85ad013c04e010811e145843234282f2030cc6206a404f010804e34e8516047822e0bc84323429eee3a1859a39580c22db98be8af81b209b85a2365a0d288382ca8a5897a5ed97725f889da3f8422f08b93d6174a2a908bc432174a1d5030c0420138d3a)))) (q (q (q (ReplayFast.packedGroup 6 0x1583aa1008a1e7d880520ee8b127e69e12337803e00b917a460917e458912605188c227380fe6ac43bb014811201094da0f09f622879a0a35e8d9a34894f25e394e25339b1a4ff8b8e25689ce66b405304483c27ed8b4e7d88a1e0109a0a015998635ea0fe2099e823668cca3898d3637b80527bb43ab0109a0a01581120f08d7a0ea91ea8af43ab04483aa010995a68294c253c94e24b494ce1b494910eac1120f081367ba8b4e2848042682805635e88267a08e2e38991ea56841376618041044c13650da05e0109a0a77794da04483a32879e126c694e253389ce70c411304481bb6078041044c042269811104dc1360ff9435052d95a010413701094360fe81122d39f25044c042536919246281120b694e9044d3764b49a0a7ba863e5338a3203d81d62cb40f34128b3a61340db03c8a7603e936d010c13604597ae036813604487ea04580420528a527d883be5e582520f3811618b85065d8414b20a88221fa8cda094814a0e881ba0ea937e3749ed62818b9a28d8b122ec8e22337832626b88de2b08d961c5950e8b485b506ed6e206e43a329196e20ea414b1fa825204584067d8964a05284a22029351052c7ea0948cda052430b412904e4068f362628b3a0ee40db04488223da81120368136095c116116414b0f38255036c04204d882a2089f8a51d8cda09480da0528b9a114414b04596824fb876a57b40db0cd8b127e29f1259081162ec8a460f382f6784814a23680d9052c14a60d98d212788c24f8411304d8042044830a0e887ea8e582520eac3aa0e081164cd8b6a5b543ab045955d0e8ca4a010430b0448136010830a04587ea7d88cda4fd81160e896ca337875257b43a304582b60ea844e0e887523379501113c11654685065af43ab04596c255283a3215a17106ec11612893525f681ba5b2437f57e87525b5430b0448136232811601096422a283be0c292b24f9819633793e24f992b227a93ee2b688c2052938e03e9fa24fa8a0668aa0aa6ac430b2a2964204597961fa8cde045849e0ad82520c2991a4b987524c2430b04584725af81960ea42570458765094c1165dc41130108b122ec8e223928dd61b086d61b6811229483266118cc27e78dfa1ca84f232784561718826336839e46785b5044c04204d82563888b1239286d61b6825236ea2ee0458cda0c293ee4f993e204489924fa430b8bb8b1238887ea3928dba0459796045a03a55742531018e222c48e4a36ea2ee0458cda337964a0c282524fb430b0528406045849e0459a366919a4a0ad84da57b42570108e222c48e4a1b08e220cd9ec1094d3e24f981124fa41375308136294804233793761dd945d03bcada03b41cb07883d23be819a094413753d92d20df94da0108b1253093760c2943621182565388a063369ed653394ea6c689ea072882204d88827849d8104dc4660c981361b6a31d072c2565388cda53389ea2819ed66c68846072947e5b8873652441cb20781ca11d819a6ce9b421eba39a8338c861bb425727581e21488efa33694ce0958cde517430b8b68a120c2405f8b6894a017437f4b4833e53680422c4844e20888262a2837e52d94c628a8ae22ea8cda52a80f623081365218e120c48a9a52c964a236840504dce223928dba04d437f0cf859a0df850e52894ea10194360e28b8e59283a2538459b3378776518450f52894ea20e8b12336850e23694e1143d4ce03d8ae246291920cf80ee2cb822a1d2949218d88720529a85113d4c211394f5132c86617e44532178a362c48bd22819eea2ec8e220cd9f123b09dee26c98a9113c33e5368042113840650da05e59294ce51b94e1113c042113876251f444f77f874a52443bf336804103cc33e03c8a75036ce222b480da45c437f39494a10c2c8fe22587d601740430ef8d5204580424cc830a45497910c2cd5204583be01093325db8a524fc87ea2918ae2287830a5d79c920df955a61d8e725a1430b0ad8116161830a0e095590dfcae228a83be35481165ea8baa5db80424cc87ea7248b0e556838285c830e11484ca4798e7620780e63c8905211d844e0df45070e083090f3ca4604582b641f43bf35481165eb8d5204580423e28a522879ed65e388ca5dc87ea4fd82b60f3859a48c96c640f83be593850e5c5881e141450f28a81160e18e52493898e143955d0efc2b65b1904a406811606783be2ce8382262955e273850f28297850f3dc9216b43bf230837f0ad871e77183bd010c04214597a5010c51601097ad055c35e8ae404314580421fa81567b59dde0fe94c25dc955e28186a506ec3822da41573818baa14580421fa81ba055850e530825a5dc97165e5976248c837e394838628a89ea55782368de8ab65ac978643d8f222818e7e77d905e35089460f3450f06e85160108b1608887ea207964e07294c21ed97725e5976248c89ea0df955e8de83822da8a265e196d60aa8a062059f9d0dfe2da23f805e28181d6039850d055d4c25dc9796055968906ec51601087ea) (ReplayFast.packedGroup 6 0x12182a2116402f012802e070899500eda7e17e85ee32987a289f803a8d6446f07886dd0a6e23e0a6863911ac6826fc43a715c9d190c3c5c216e846a14442df00e859507dd07a3c790763c9907277d83820ad830e7f9a2fa0eb414f07d998605341f707d81165c5414f045924605342db0af8df1053cbc20048cda0b6811605393362f0868e3dd856241c90260b7414f0b68bc21a3965a05342df0539732045978657d81d65d8866e5dc42db0538b2232c91a600c81f60c781165c5864e0e5886610e81760b793827a2846e12141f707d87922f0868e00c91ca00d41f72f087921a383a607d8bc2053854a4f582d90e9c14e07d8bc21e4868e094c54a00441f72f087921a381f62ba8e3a2f0838604597964f5801228a825225383a61b0977281d907211197868898e4e7c943a707d8e3a2f0803200da056094894e04597962ba8386158907641e9dd2401977242fa13e41581b20aa847d094cbc200481165e5803200d814e4da97724708d1248c85020e9953907dc1f61ae8cda1b0856241e900609441f72f0803200d814e04581f64cd425304584a20e1814e0c7825284f92325d882aa27b9d9a039892911fcdba13a43ab56a85c10e8c31e0fd9e0a2ef83aa33083a107dc79204586ba47287fa2c8968a49281f50cdc09211f425770b86fa706414f0cd814e09544cb08084c90cdcbc20cd926e0538bc21a3c11611380364e486631fe9715105c9165d3414f0538bc210586628d1868e1a986ba1d686bd1a3c6621a38ee61b5468f1af86d209446632f0801204593f64cd868e2f086611a3cb8a2f0a2ee3368b363dd82b627c80f64238b8241e90063c79ecd053c33a0538bc2004414f053868d1b5c1165e546d30ad8df233686c304597611a3c6be2f081161a3a16a8bb86611a9c1165b5468f2f082b61de8df23368f75198d6d63378752142464304587fe5c541572c281550a7c9ce0a741cb27581c918dd8462a1462b00c99090f8c7760f845b72e688dd16bc692383459b24e9e51149ce6614944eb00c990d0c8c4ea0c8454f3858f01143c03279f450700c86e9121c0321bc445b00c86e5115c0321b8445300c8829113c03220843ff00c8485002c03200243cf30487050bcc2f21a343cb1f382d90eac3262a443a36118ab10e4ca4242b438b00ca079093cb0618a41130458111015c21a015a09505dce6683d4097279932500cc0420ef8032025817600c80965eb42375eb817704594f5025cea20e2803201087ea0258236207847600494c2557838211596d605d8f3e3c983c908dd4c2025955e491924a0e2803201087ea209971608d8e52004854a2c89796331938234d8d6636689ca116844e0c586d611996d5025c38a00c80420e4881e0e5965a193973257d886611d94c24cd863e07581922788012492831e491a09a0b78096766824e5e5439300c804200494c20e493365c583860e287ea152979653e97710e4d246492838a00c80428c880110e2cea200c804200493f60e296d6337875257e438b00c804200487ea388924a49193f65308392557838a5c5881e190885a11d9f0e63783fe3c990767ab89ca336a25e8039762276863d0e2c54e0e2439353093f6491924a38880421fa833677f972643197162d483920088bfe5e597720ad8f8637c8dba3f597610e2e2ee5e5437f5b3811652243730108b610c0d43a0459561025c31e37982e65979d9a114809682641eb38a81e900fd556045943100cc03201083ce00f40330dc8e1a00f8116010837e0c08b2233780327d58cda1b6914242e918a43a43030ea803e04583720df937620794a250d838a0c38836464918a3868ee67a094ea32f830253389e6536437f053837300f814b045814900fc3a20df8cde0108b223868cda7d586da00f803245090ba49190e900cc02e00c90e900fccda3378b220c78b1a0dc837643a83f600f802e05044f36ef9d362939d41128cad65bc448370f84e269b445b530862e5e583820c0444f84590723f183861e18fb90dfd95a4fd844e0df445310d842a1bb444f33783a30e897a50ffc3820f2da725dc43a301083a20efc3ce5e743a33a98aea0f283be11d862e20794c25c583a265696d50e8dfc20c5884a77d8c3241c977227ba01a4cd83a25e143cb01083ca04594ee3a983cb0f280425e743cb0ef964e21b887e1fa8aea53097162e283860ff8e960f2863e4cd89e22f190763c996b25dc43ff01093f659a87550f3c11653b43bf14c83ab66188250e8df7a2db959d06ec9f227b974d052c04235741372c08661014cb4e360404304d8052045804249183a9010c6ba01480421fa814a06e833e0ef83a106ec3c20459f625e393f66828056045a17220b8782491848233395f9052c14a06e862d052c05204593f6052805204587550efda0a045863e4fda37a0eeca524cd43ab0109a0a015922d0e8c252014c05204dc136208429f2308ada23d829d014c0520ea900a77794da0109a0a0e841132a787461d39459014c1120f094da0109a0a)) (q (ReplayFast.packedGroup 6 0xc7813600f99c62ef801a16a869601081821138b9e0e5834e51c97320838186081843a02c812a04742070e58bbe2909fc67a787c285e41870108b9e113842600680321a5879a0d88596154896a1d98c260ca9fca76586860a1411f04d8042038801a025803e060844e5cc8a220d3821207594721e6803203982de37f81420479b9671085e686c838e2514183219844d047d60a58096222cb9615038c03e04d80e2113842600c88660e581827f28c7226a8e621f940e300f8096109801a00c8696010844e0bd88660e5926e0d385fa0388d8e1df40e31138866010834e867879a00c82826e580e21b986ed00fc44e28d81362ef84261a588660e5803e57d831e5cc8b0a08482863098e62242967a1f9403f0e5886604d83c2025842600c86960109f1e5c982062ab837e154811e8709c761f98da630a85fa00f821a0f68a22095411f01088660e59f1e0cc82065c9842616a80321a58b4a2d387e671d818217e85ee0fa834e0618d8e1e8811e0a2418301088660e59f1e025801a1e6820208683da2889c361a89bf904dc4c62c08a3611383962198bbe10980321a5818257d831e1f584ca2d387e60a1865a19781350a1c5520ed839d04dc69610e9c7604d418315485962c08a3611383962198bbe10985aa00c86960109f1e5c982062b28ace0cc81821c38b4e1f99c760bb81361ba82850bbcb020bb8d961b4470f0e58bbe1a58cb61d944c711383962198bbe00c86960108b9e16585521329f1e5c982060bd833206087663099fca1c3418376d886625a80260608ce2131470f00680321e6866a3e944cb76d855216583962198bbe10980321a595f60c78b1e083896a1d98c2635c91fa251868a2d99a7e1f940e335e88b1025c14a038804213287b21c389ee02544cb0108d8a03885965da932a1ca81b9038c04203884ca0529769132c14a25b403f010844e132803d25bcd8a272842616a80421ec8502082828a17e85f62d5885a11347b336285961cac6960108cda1dd80123958d690a3c69601087861de40e31098d8a11384ca27285aa010872a274896e216863e0829f921ec828e038496f10985fa082863d1cac0421a5844e16585521de873e83143738188729052c14a04583710b5c2d6016414b052888b222844d17fc7b222085fd1ecc5f61ec85fd253cd0a3b249471a58426828839d1e6c0321e69689223cd7a1e1479b045803251f448f78f848d1b7d70e045949d190c6421b741b70fd879a06d47f335e8d991b7d4c21fc94a114cc53222344771b7847516ec5ba11d454b14c854900bc02e11d43ab0ea847524fd86e11d422f14c822d24ec5327be44c7131847515fc53215f492f14ca205244c5323ea490314ca01d23ec5324eb452714984750f5c3d611d46cb1b28475239d9da11d45b316c8475237caee11d47cf1f38475235d19611d48cf2718475231c53256b48bb14c9fed22dc53244f489f14c8f15225c532487416f14c816d221c53244b47ab14c87a921cc53263c486f14c90850e7c39e11d485714c9a99214c5327c6483b14c98551dfc77e11d482b68484751c2c5321c242f30bc84751d5c75611d482714c8fad208c53254d481b14c8819207c53278745a7169847516ac5aa11d458b1628475147c51e11d451b146847511ec53211e459734d8475073c532073452f14c852d154cd3a11d445314c84510c3c30e11d434327388c22e38a2a03b9dba40390167bc90460d096c5151c80646fa37a0788efa15b9f2d000c002151853a14d9931151d9b6151992113cc81e13c856a15b9b466d38a4e6b543f33d7855260c83f214f9baa2939cf113cc4f2160920d154c552165920d207d8320fc85726f79d662939d7d205dd6e721856674645c32218449158c56270a9bf61599c0d16ec5ba170430f16e830d204c5ba334428716e8285131c5ba131458f16e858d030c5ba030480b16ea1d51ffc5ba4e043b316e83b10f1c5ba0f147d716e8a391f3c5ba38747cb16e8bfd1edc5ba7af443b16e84390e7c5ba0e7479b16e9f011e5c5ba7ce478716ea2bd1dfc5ba880477716ea0d11d9c5ba7b6444716e84451d5c5ba61841af16e81ad1d3c5ba7e6474716e9e891cfc5ba7bb473716e9eb91ccc5ba778471716e9de51c1c5ba310405b16e80591bec53a69546f320094c11bbcace2ab8e4a00446eb16e8ad22df83da773446b1ba869e11a46eb6df867e6de46e731c89a91a1c6e61a1994d1b9c67e1a899e11b8c67e45246df16e8cb20e746db2998b9d1b4c08e81a46974918116462468f1448fc117ac43210a899617a468316e843284a467b5a2811651f464f0c581bd16ed24a045919116bceb616e811616b463b5da811653445c310ca14d16ed44a1fb944516bc7fa574459714e9ac62939afd154c56a1549ba62939ce1047c28209a811e8684563158855e15e9c11158dbee15b9bfd155c1fe17e454b753870a15541ff08281fd144c5ae1a5867a6e144eb2c292fa87198c668744a32b78dbe0af8f3911fcce2801404b) (ReplayFast.packedGroup 6 0xac853915dc1167b597965a2882e2d0862e217a11114ec1165dc80420018a0686f9ed664e97965d8833603c4427275842503cc1962e5948e5b188c203c45274689dc60eb452310a84322d64217205821615b855e72843ff0ff9b11109cb96065872220182aa4038875102c42610244732c59f9d0d8c0da0d892be11c811603f8a75144c68e1158679143cb6e35b8735132c11611f84c913ed44a04584cb0639461131cb221ff44af1168679095c40e09595f112ae29e27ca0b511bc46e4ce44a711b933a04592d5127cd1633f8b5911fc47e61944836f59bda25e9acd11fcb121a5874d11dc0c6016446f11b93360458ea24b3446f0bb933511ad6d61d693f5117c4ee20944374fb81164dc4427484853e15a9cf1102d21214e9afd0ffdd1a15d9c650d9dcf60d99d190fac11215786fa69643e3121869a19e43db31e80a611e43c714c98b90d0caf60d043b7277846d0ecc2628e9421310b82110abc596149417721687d21cc87da05d865a1c1424f10d8daa1c1421b27588a1077c04216c41db281821a0ed418f39b818e3368515063ce6e14581160638b9a337824e517875e51f418f04594ce0b78e6e145811653a82ee27a88c20ec818e0f1863d063c95a04582ee46391864628ada2308b8e27a804232c8cde51780fa2488b2e03b8ffe40081d607881de076818a066818e4099012774862e0b99a0626190565b188fe3678d463528c4a0ab93750ecc11651f88c20bb89ea04587624dd83b20f194e20f6862e0fe88fe0c781d62cb80e676a43db2b688c227a85223ff891d0f1c0422819e1248d43b323c88f6551863d089d04a406903e40988c22e399be089866d0bbc1164b480420ec96422878a527b5899204594e2336811653a94da784837e6c6909227382ed0edcd7e0a143b339b85150bbc8a674c42e70e7830d055c2e60bb8b9a2c58a5a05599021159f9e8b9438f2d39135044d21669640db088836204580d9033c91a04480ce0f893f10e2c38a1bc947d0e2c11620396890dfc6c2533437365694910d8c49e257434f216850d0cdd77227a97610ccc1164b4432b2f48f0a2f742df04594d90b0c0fa51e40072818d7e0018285085c21674e404f0b082de0139a590b7c56615b9a5d0b0da92699855e6a9421715e9c65013c57a6a0400708282c200181863428d7e318804d061c0428d39d4d013ca063b28d99001c2c208685ca174820a0858d7e2819a0a01084321478dc6001964a2c48cda1019ed63668cde15487fe4ee840601c8666013939216b818671784ce120404f7519d1271f9cc613086e1001cdc608682de01382c217285d2082821635f8006281832a3d6a2a213e847e0e2432b101893e338845e0d799020e242ef376a0bd001da0a01c84be2818ce27b58d9a7848df6614800614598750b7c04e147843232e82de38a85d21728a020bb40076cf9d2e7259d860019d890bbc5d21728a0635f89b62d28a066268bd10b7ccce1c1404f08685ca174820a35f84320b7a2c60bb840628185520ec989a013872d0bbca0615483b264542df0b78dc60b08d7e2819ed627e925e8e286290b7cd7e8b189fa1548a063398d6e2d28bd22c5876d0b0c17e35f8a060b08d9a21c83450b0cc6e371852a3b294090a3db4a15b9b110a1c9c226f8aa684842570539449084c16a0358059083c0be3019fd1081c1ae1f841d35b3814e52141b7318894d061e29a0b786760cd94fe1a69dae144410b113832638881860428931061c01a0c98e2257380323378b2206c80421038182061859203041870c9801a57381820dd82720ff81862b482a22169f0d06ccc820b48375061c3260dc95ce006869609c84aa1d5418309d8271042c7c21958daa388832617583725738b2200c86968309e0e8b280ca0238a661e38dde016818212b8daa006869604241832de868a2598705054dc76598a30d052d8e219f98f5042c10a1c1412b1e6875e1da93f5001c24601d8c5e25e841a23b8f620459e2a00140c305480c1038c79a010840e11a40c3052944902cc46a1e6403f65098da1ad9a15006c03e00c8136006409717e871217d401b02c80e6025801a1a5879a0108d9636280e2883878633681820a38f762cd82ca57f869e72640b300f86261658096006879a00c8d96074813602c84e603040e300f8d8a01080e236c8dae04a40e336580960068696010839e3278cba03841831f38eb104dc5521a58daa11d9e8500fcd9600f411f1cc87e500fc03e025842600685aa010811e113879204d82c20608186102840e0d782220b381b26ba9c4e42584e620c41b313786163e68f927859e421069d064259b41061c01a0258d561e641831e69c6619f9d0d04dc01a0259b961e6412b3a18011030cd8a1a5804204a8cde030801104ac69601081b21e18509047c696010811e00487ce32c839e36d8e62113411f15485961a59eb21cf84a611340e371081b100fc03e053869601085520f18b6102cdc661a89d3d00fc5aa1a580e200f81b6080927900fc0e2))) (q (q (ReplayFast.packedGroup 6 0x75f8c6602184ca33695e1021c01a72282d68a480ce2f98085043c01a7b58035021c6f61264063006822212f9d1e0189c8a4408cde3338ce20b4a04e75b9d6631780860739aa6245827e0989b6e02e810e1708ed63fa88d229182d700686764bca11e1fd427f0069c29073c01a018827d068c0a2073415f09e9d6d018c01a13d9aa6057855a6cb9d1e12f822233884ee7949cd275982d275b828a24585da0189d7a0688ed10b4c01a09e426700688aa747415f0069d1e09988aa05742af006812109eca1e00d42670069d1e22a801a338a36675984ee734a35e6a99d1e12f82220fb9d7a3649d6e00d889e2458a5222193e23b18279057c01a0999d1e12f822218881a63e6867a3b68ce213d84ee8d99aa67349d6602f806e0578fdd099c01a2d6910205c9c8a74784be0888cce338a04e7598c5e02188ee15f881a6a982666db80ba0069bde0218c5e08880362878a5244c9d6e0ae8916170426700691022d682663cc42a70989c2909fc122440427300682a675f422f006822e879411b0068c72208811a253860d08bc01a0ff855e15a9ae9046c01a026882231c822e000827e09c8eca0468d02231a34e28786d909fc01a31c882208b80020268272046883a34088c68d381ce1b68a6689da1f9000c01a28f800210c8d0a1c1427331c894d095c27e05441f34e4849203841d3006912906ec01a0f841b30068c7e12b4187006809a0f841835e781ba4cd41530068561052c01a00d412f006910100cc55a006c2e200c9866006412b022816a11d411f4fd9166509410b172828900ad4565b5401b337801a00a40e319894c102cc7461928459020c0a21c2404336a851100fc0821a5804202c853208b803e31d8706342860e1049fae2a3403f02c85320208042038860e00f9fca454a34d00fd26622d803d038c1b602c40df8e582f502cc0820108b5a44080c202680a202c40c305c81cd02cc0820108aa200f90360618a1e3f98cc60938511020ccde2154047152a1aa440403f01083e100ec7c61c1402b010812a142401b006803a0118081006c03a337803200f9c7600a98c689387ba02c84520069c760c696622c88152060837502cc03a00c803e01180421038151011c03a00c803e030a24e114801a2c88cde71d966202c81b2010836a011a19223940c300f80328c0863611340b300f803a00c83a20fd8151015c5a2557403f00f8cde01580c100fc03e00e83a2020c4520424057074879900fc44e25c803a33780422c8803e0da8c822228cb200c8696114801a3718272026950e12e80562ca831a0de840e2198cc60474057006803a3378c82371827225c8b221a58dd237782d60158c2a05a85fd00fc44e00c803a33782d200f80b20d6879a397888a32c869601084a60389fc6219973210e8dfa18c812e02298ae22684aa0959c421808d96239403f00c803a33782d21e683560d7808e894814a020403b00e830a11384522c886960108cb21e58cc63368b62168873282b86961c182ae16e80423dd87320068272062877a45d850207c8b3630a83cd00eccda11387ba0c2845200682728d98032119803a791854e765403b00c845211387ba0c2801a09c87be3368b2232c87ae80b8466337879a010831e12e98ae0379f52543836e1b28d7e00e827e00f85a214087790c7c79a010850a2d88b360b282be6ee9ba21309b910c2c44e3378b221e6803201092fa0c287ae80b850a2d88cda0c79e1a1678a7a2cd82ca0af9bba68f84d26e8431f1198cde00ca1b2895430b2c88cde0c280324be80421678a7a2e7430b00c86961e580421688b6232c84521138cde1e684ea2cd82be31b8cda1cc8f7682b87060ab877a4f29785074c75e1ce96d501cc1d201c41f31e687ea0af88c20c296c5074c842045814e07497a221386dd07bc14e530400f07b800e07c42a774985726cd41af1b1a029047c1ae0474057371886657d83960a987e60158b4e23741b32c8831e06c42fb0f483860be43d31c094290b8c0420f480110b5c2e20b543d3661844d0eed4e604597910cdc116182945d0acc1162d8818e53d421f5a294c211f86ba0cd9ed65e58df661d82be0ac863e0ee87fa5c5846e4cd83d26f982f639682fe20f862e087927d11bd68a11f86ba294846d0eec47e1ae83367b597960ac863e530968a0af987637d804275d9be20bd83ba0f4c9d65dc4337682847e1ae832e5a2863e0cd979637d987611b847e1ae94c27cc903e77d9dd227284a218b838229493360f4887a83b882e350a1f20c596d5128cb167cc903e40989ca010883e5c587fa1d099fa5b58bb680f88f235089a25dc433711f86ba2e683367bd847e1ae968a1d096d6128853b682863d128ca362bf83362ed88f238c862e1e993365308382272832e625433711b96890acda0a28194c20cd838218b8a0a4cda2da0ac43375dc968a530833611bc7724fd433729484a211b42b304593f65a282b20109ed65e582f62b8853a5c587fa8629bda61d8cda0cd453b04593f615d968a) (ReplayFast.packedGroup 6 0x10430f00685210c2c01a144411300681110bcc01a0fa42e700683650b8c01a10242d700684810abc01a12742a7006958d05dc01a05d404f006804d0a8c01a0b9429b006838d081c01a081429700683f1085c01a085429300684f100bc01a00b428f00685e90a2c01a1524283006830d09fc01a0ea4017006801509ec01a107426f00688d5099c01a233423b00690e108cc01a616422b006860d083c01a1c541fb0069af107ac01a6c941cf0069a9d071c01a73c417b0069d15059c01a72041630069a5d057c01a6f5415b0069a3904fc01a6f6412b00687dd048c01a72d410b0069c59041c01a74641030069b29035c01a68840cf0069aa1032c01a69a40c70069b0902fc01a6a040bb00687e102dc01a73d40a30069a79023c01a02383a66ca408f160828d020dd3a15a9b4901fc01a6c7857274240772c5836d01bc01a1c4851101ace560a440670cc9335011c01a09b40378d3812d007d7664ca976e552974e49893e5003c266003801e4cd400f00680360038d9275e40370069d1e75b82466cb823a6db824a7159aa5003df7200680466a99d1e00d823e6cb82326db816a003809e00781c100dc01a74780360078e9a00680466a99d1e00d800e09984ee0fb9cd1011c00e13d801a01980c60118b7615640670068046003801e01984b273440670069b6e73e8cf600d800e323a35e05e404700680660119cd1019c00e00784b1011c01a00380461629b2e747803632380666db822a4894067006804601984b63e49d1e00d85d279b9d59019c01a7478c8e00d91123729d5a1749b6d011e35e0034037006800e011809e747803612f8d4200799ee67c84e61339aa673480620c88b5662385fa2c7832624d871a2b440470069d1e003842a007855a0119aa61339cd2786a35e0c88b5632785c60c981ea0c3403700680366a9804700684e6747403712f800e00780c6024814225284be00d800e007809263580c60508b1e125403700380360069b2e00784be02480c60509d1e15685ca73489420199d6500dc01e12f800e02480c607e400f0069c8a0038036011806a6a980c644084be2dd406b00684de747404700680360039c8a7478b5a440806a7348c8e1749d5a0119aa621b91b2759841a3d484b64444047006806a734827e00d80460068852440406b006800e1728b59011c01a4409d1e00d9c8a7f48eea02d40370069c8a00d84da7474037006800e00d9aa60209c8a007806e6f7807e02180763bd806a1129d7e3179d668868a62297804501dc01a00385ca7349c8a3d484b63f38d1d01bc01a01b8f522d6801a00d9aa6023800e02080c6172868273482960a89d4a1bf815a3db807678e90dd01bc01a00d9aa6003808212d80861729cd219e801a023800e01b86ce752816274740870068b5901bc01a0318696012806d01dc01a722844211280761ea9b2d020c01a0319c8a1fd869e1a59bde02382a201bc68204a85bd01ac01a722841a10f9d664bc869e250806d00dc01a747801a0038b5a32b801a4409c8a1379d6e092806a083890e2459d6631a80a204388e9003c01a7229b6e04b9d1e2d680866a9806a137808275b899e0038b263e68f92785906a477a231003c01a7479b6e05c80ce0069d6e267823202e80360409cd23b48ede3bc906a3e8800e2fe861e21185c675640830069b6e74780866a9823272284de01a80ba04b8b5a05c801e02f833e0408ed63d580b60209d66317844a1a780c902fc01a6db9d1e0219aa608c9c8a04b8b5a05c801e4af80be033c01a007834a032c9026f740bf0069d1e1378bf602dc01a03340870069d1e04b9c8a7dc808602d80ca73484c27818f6e3d580be033c41a1ab9d6502fc01a0228b5a05c801e07140870069f7204b808a2d681726db9d1e148805a0068b762e484be734889e22aa2ad01ec08a04f8ce27ec406f29a9bdd018c826162403713480be238401f0069d1e006807a6a980ce75982d2035806e22b803610b806208880866db828a02e8d9a17885ce7569cfa2d6889a1088166209861a1d58f9a0a5801d021c01a0b4807a00d82a602140d7006827a006803603580b601e9aa60339d6601b822275b8916747828a22584e60418ede3e88615033c2d204280a231a80cd042c07a00d82d202140cf0438ecd021c01a042855901ec01a01e828270a407b006808600d842e0889d6e327a20e2d59d661bd82ae6cb9102156897a01e809231ba35e78685c6172851e1c182f219d86466db8d9e0a5829a75240870068036173812215640370069cd200d9aa6021a20e759408700682d273480366a9806274780660489b2d019c01a75b897a13388aa5794037135801a01882220198036243808675982d20439e11021c01a245815d019c01a02f806e01a80667599c8a6f792fa20786c67529d1e1bf8fdd00dc01a08880be0418ede3e88ee240e80620b49d6e00d8bc227d80861668c6e759897a6cb89121859d1d021c01a088803629482d204380be0418ed63d58ed212d80627228c5a)) (q (ReplayFast.packedGroup 6 0x31b8a1222185ca0df801603280fa03a8cde32e810609c98ce14b879201f410738f86b901fc28e1c18d9e0938df601f86761bf848e58f41030198d9603140bf02f80d6181819206694ad033c0be15c80d5032c0ca048823e07e40c7033810204182420314103092823e04040cf02f80ce09180d5042c14202f84e2042414313984da058412b08585662458165037d77253088ca55780de088872210982aa1b5811601983c204a840e0ef89ee8458ad641c81f677d93f67f08b1e4c096d504ac6d628a83860458006284863e46f821a3488e521fc97ad037c00618f40bb0a2827d024d4c64fe97ee0c082b62309c6101bd4c25dc806e4fd401701980de0df400750280060248141001ca063628286082800605580160f780ba08a83b20508b4a04a89b5050ca063628286055820a00583de0ca40bb2818d8a0a1820a05580160f7832a2818d8a0a18016177800605583de7b59a0a2d28b4e2d489b62b28ac605081ae02e952d050cd8a2818b4a26d81560a180160f7820a04ae082101411304482f2058853602840170058a0636281560568bca2d288da5678405005c01605680923628a062d289b62b281562f28375005ca060568b4a35b8d8a27e8c620058ce60068a06362828605583b22d289b62b18bca001879e08a40172818d8a0a1820a2818d8a0a181560ec815a0248b522d38066001812a08a814207c8015050c12a08a801619081a5024cd8a2818b4a26d890605589fa0a19ed609a8092050835e801414313d815e06e40932818d8a0a19c56055826a2d289b624189fa05080920018229057ccde13d9df20c2415b2818bd22a981da7e48329055cbe22f78aa648f406f27a806d04fc6ba18e8ea65dc41372c1a1f606e4127337892604e411b2b98b867aa40770239eea2d38461014c80660b401f023955e023801e7d88a520199dde530847e0df838214e84265db83b65b0848a38c8d82055832d007da0a530808e0df801e0148406557863e2c58066096847e01d83ba5f683b6594872281f96c901dc0660469771014d4c211f837e294978e14e977229493ca0ad93f5007da0a11f837e0078a525e3863e0389771007c08e5579a0a18f8066530825a11f837e0079792046976d007c37e23d94c20198382096808e0ed92620079652218872204680e60c182aa01d8435007c066682847e0df801e5b09f0638c8051046c19620188c240399bd038d9d6287829e2aa8bde3508b5d023c11a0239a0a038847e0df97a65dc863e2bc8ba623d81265e592320a78d4278096d6382813660793f504dca2a0c49f761c7412708786960f2411b53080e30458372045837e02380e21d29375038da0a18f94da0fe88fe2949dde07592d253a8b2e03982262af408f03881160238e3a35740e307b979d037c0fa04e40d32148151023c87e85f811653c406f0ad80f1010c10602f891605e403f00f889e08a403f14c867200f853219c81b100fc11a0c2402701b8712010402309881d1006ccb23318cda0088696009812e08a82a634282c61ed870600f8bb22c480067f39ed6392801a0bd82fe0d4a0d900fc14a008802608a867a00f808e20087ee37194a1023c022009822a00f82a6336867a52b94aa52e89e608b8dc6038403f19e811620387fa3719715009ccb23368cde008867a1a5818a009811600f814a20387fa5e7837e5dc971605389e6371955e2b9826e0e082da365839e2e8979637486aa1ac9ca500fc116336837e5dc8cda8d98b1200f808e034811619e97960af88c205786926e440d339680de763408f7b58b9a4998d9628784fe0994027337986600981e661984f9009d4c201680260b7405b336837d009c0225308026336a3663379866016919e168806603e82c21828d966a281de6c6405b61982220739866168402719e803e0c9402300980220238cde09b8dc60c840272c480267868b122ec80221a58cda03481260bd8e5a0bf80a603781c201680320c6800604d8ad23268391034ccde008808e034826e04dc08e1a5851e33187b5034ccda2c48022023867a1a5826e1478dc6146858a3318cb21c181f228f8136287806609e80d217483e60cd41373d28016019402304d9e1a008413704d8b12009cb9a7ba8cde29f40230cc813602385a633798e60088026029813e474a3960198016295827904fc33233798e6029802604d808e3218cda2c485a61a587ce619867a0cd9f662d180d20198a1e05681ce0ae813e0b5841605741cf0bb8235056c0ce073815a03582ba25e82dd034cbb2088801609e8a06034433759080660d8815a02f83360ae4333337808e19e986604d829a5dc81f21e48bc20d185a638e92fa6398cda02985b60cc8eaa5e5923243e82be7909ad26ee90966eb433361994c20a6c18e08d41370239866337814a1688b6207c979e33698661de98e602992fa0d1867a3dd82da2cd8b0629f9e4604d8299023c03e02343272008149023c38a05240830238082003432307c81490c7c81a115404304681b1006c01a) (ReplayFast.packedGroup 6 0x1bd847e11a86b9002c00a003862e0048236023a05e000400f53082b20039492002802253b847e001a05e1ae863e536837e77783b653a80e2019401300494c1002c00a0198026005400b530800a08d802a088818e103402b00583fa00040271008001002c00200583fa18b94c21a58006661863e536800a52840232f08001005d37600394921d294c1004c18e000400f00094c26568299002c836294806607881ca6808f4640c866e0df9eea2848b4e7a0806a38b839e1c9400300099860ef800a357800e05380026568066002814a1ae8d5e47283be2ba81161a99716557884a0c58c3206089e2111863d003c0026618002004833a0028d5e04586ba05291ca0ef86a60038aea18b863e5c583162128c32274813d004d95a000400f35d9f7a2838d9a318850d002c0021a5888d000c77a0048cde1428cda0df801a0528b6216888ca00091ca0ef89e62b9811a41e9006002978600380667e4959e23c89062d2896224787ca06a400f0ef8012336837e2d8814e015811a41e900616882fa2b989e6337850a03e812624a8a8206aa2ee01c400b0df8ae627988f6356891e03f81aa09486bd000c5a22d8877a0048cda0df8cb23378cc6003801a371882a000802a10a800a1cc8d660f586ca015882e0c581be5e7400f004801a052802210c800e3428016190400f0038023004802233780862098031008c0120098022337881e3f683da79182962cd40270008011008c022004801a379814a3368cde2099e4e0b282e1008c0120068de2253800f004801a003802214a8009008c42a004801a0528cde32c858e018802237586420a040230048cde018858e006802602a80a602b8021009cc6e0048cde1428cda0df842a006847a14787b6131811e03f80260aa8eb22cd877a57f89e60ef402731b8012337850a10a801a11e851e131811e32c858e0188282141864a1d48029008de460a48b35002c42a31b8009005cc62002ccb20054003006822a00280220008086009855254384c600b83be019807a3658cde336837e03689f20b3402f08a8002002801a021802615480222c487fd009e34e08a402324b802d005c7461ed8039002c022000822a021800a3188d8a009995a661806a00f837e1a5880a1c1882e327963a17d8b4e0988bde005403f0218d8a000822a338877604e842e8bc91ca0978045009c22a00286ba0628516004800629485867d8978e009837e00dcce204e94c21e086bd009c6ba2b785160248e0618f93f60d09771002c05a008800208a80862438c623378d8a04e8026002842e8bc804609891ca7f399861689245002c0863628cb23378c62006800a00087461e187b613187061f18a3e02c803612e813689f403717d85f20808881009c01a022825e224a2f21318145008cd960214017004813e357833a1a983be193862d000c0863088c3630b839e08a80020088025000c0020ab85fa21a8035000c02600582ae308822a0218596225800212e803d000d2723378c2e00080263048a521619f6237b81b900fc02217d400330d8c2e0218c2208a8002227839d000cc2230d8c2e0ab808608a809a0098002155886a0e78037005803e021400300d801230d808630b8c220e78bb20ab822a0268c3600981fe17d80160218d0230b8c223048002225816e00f84ba0818a1e2e6866a23e840204c403702182ae08a809a30d802607f85f60058c22165889633784b9009c08608aa34e165401700582ae08a9c5617d85fa0218026165401730b8c223048c3620480866548036005859636580127b583c500dc2ae08a8036116804a12180960268c3605a81fe7634037654813a04282ae3088c1208a81f205d885a0e685f217e8186084401704e810a021801a30b8c2230d834e190839d003c12e021800e01381720108939003c08604b8172068800e021812e05c807d003c0e60038016190808604b81720208de637a8dda00d881a2a8809e0df80360c380122868d863efa0c5027c12e24582560854083039800e0058082021812e05c8cda77c831d020c37e2458216034812d01fc81a121404309d8151005c23215b82321579c9d003c0160038042104810e005800e01080822a3404300380163628042027845e42a88ba17d404305280a2287800e31880b60df894e010811208e807e245853605940b7005814a0288a1e0039ed6227a2763b18cda0f181b9028e34e00540832848149003c0168d382d23668082021800e17380463388139020c00e0058ce2209400f0b4800e005837e020809e794804215080c201f80a1020c37e005a366013800e04a804101fc1c624580b5005c14a01f8a1e005407f02f837e031807e00380ce0208042245857207a40bf01f803200580be3d240c7031807e04b8ce220740c701f9e5204b40bf0058a16052407f36581b608a8c7a00585320529ed6294859a01f837e3368ce237b83da0a5978d01fc2e6010807e24580d614f80a101fc1ea14f81c5005c06609e810200c817e04b800e02f80c6052a362))))) (ReplayFast.packedGroup 4 0x3805a002811600380020049642001863e00680165e597720078065005cb122e696563799eea0ba8a6e2969e9602e401318b800e38e80022f0800a0458eaa4228f9e5dc800618f8012019805259485461848cda1e2401300281160009772001863e0038a527d893f65e582b64f28059003c00e08d800a04586961ae80225e7800618f97720058a1e29493f67b597960ad858618b924e1dc93ca5c5867a0df80127ed818a0678b523328cb637182a2194820d005c066005800a04580225e7800e5dc8196001863e1ae823618b8382201872259484263c8900e0aa80e65e583ae8ca8a2a2b793f622f92322c58a1211c89525b588f24f140170028116008979e01986ba0058b9a5e580260dfa05e0fe8035009c00a04580225e79772001863e007c9d606580ee01b895603c40170028116008979e5dc800618f806627586ba7bd9eea4fd837e2be80f67d78ffe4099a0619b875a1e08d4207596d64188139003c00e0004013002862e04593f60e09f625e58e3e149400f003806611f86ba00281166568a5211a400f004800e002811666180de5c540130028116007400f002811600380765b5400f023805e0028116))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29870 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 35 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z821,(zp true [11,35,47] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1530,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1530,Z1530⟩,⟨bk49.1.1.2.1.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z162,(zp true [7,11] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1062,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1062,Z1062⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,29,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u87 Z334 87),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1213,(zp true [19,35,47] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2082,(zp false [30,53] [46] 0 1 (by decide)),Z2082,Z2082⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,25,37] [] 0 0 (by decide)) u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 Z1364 28),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 41 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z905,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨Z1579,(zp false [3,20] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨(R u113 Z2521 113),(zp false [17,18,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z190,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),Z190,Z190⟩,⟨Z1099,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1099,Z1099⟩,⟨(R u116 Z1879 116),(zp false [17,39] [46] 0 1 (by decide)),(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨Z2787,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z366,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z366,Z366⟩,⟨Z1281,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1281,Z1281⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u116 (zu 59 1 [58,57,51] (by decide)) 116)⟩,⟨⟨Z567,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),Z567,Z567⟩,⟨(R u28 Z1417 28),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,33,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 10 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z934,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z934,Z934⟩,⟨(R Z1621 u96 96),(zp false [5,29] [46] 0 1 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1115,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1115,Z1115⟩,⟨Z1962,(zp false [20,29] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨(R u87 Z2828 87),(zp false [30,33,39] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z397,(R (R (zp true [41,61] [16] 0 0 (by decide)) u62 62) u126 126),Z397,Z397⟩,⟨(R u28 Z1310 28),(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u28 Z1433 28),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 54 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z990,(R (R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u96 96) u126 126),Z990,Z990⟩,⟨Z1742,(zp false [9,20] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨(R u116 Z2663 116),(zp false [18,24,29] [] 0 0 (by decide)),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1147 u88 88),(zp true [19,26,47] [] 0 0 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2047,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2047,Z2047⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨Z480,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z480,Z480⟩,⟨Z1340,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1340,Z1340⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨Z724,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨Z1499,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1499,Z1499⟩,⟨Z2435,(zp false [9,24,29] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 37 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z828 u96 96),(R (R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1540,(zp true [41,59,62] [] 0 0 (by decide)),Z1540,Z1540⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z167,(zp true [7,25] [16] 0 0 (by decide)),Z167,Z167⟩,⟨Z1067,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1067,Z1067⟩,⟨Z1841,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1841,Z1841⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z343 87),(zp true [26,47] [16] 1 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2092 120),(zp false [33,57] [46] 0 1 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,26,62] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1397,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1397,Z1397⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 42 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z920,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z920,Z920⟩,⟨Z1588,(zp false [3,39] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(zp true [11,47] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1103,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1103,Z1103⟩,⟨Z1885,(zp false [17,57] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R (R Z2810 u23 23) u56 56),(zp false [29,30,33] [] 0 0 (by decide)),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1287,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1287,Z1287⟩,⟨Z2176,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z592,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z592,Z592⟩,⟨(R u28 Z1421 28),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨bk109.1.2.2.1.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 48 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z958 u23 23),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u28 Z1630 28),(zp false [5,33] [46] 0 1 (by decide)),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u116 bk113.2.1.2.1.2.2 116),(zp false [17,29,57] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.2.2 116),(R u116 bk113.2.1.2.1.2.2 116)⟩⟩,⟨⟨Z261,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z261,Z261⟩,⟨Z1129,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1129,Z1129⟩,⟨Z1967,(zp false [20,33] [40] 1 0 (by decide)),Z1967,Z1967⟩,(R u120 (R u116 (zu 55 1 [54,51,39] (by decide)) 116) 120)⟩,⟨⟨(R Z404 u88 88),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1318 28),(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1466,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1466,Z1466⟩,⟨bk45.2.1.2.1.2.2,(zp false [9,17,33] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 57 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z995,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),Z995,Z995⟩,⟨Z1755,(zp false [9,33] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨(R u116 Z2668 116),(zp false [18,29,53] [] 0 0 (by decide)),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [19,47] [16] 1 0 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1188 87),(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2051,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2051,Z2051⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z488,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z488,Z488⟩,⟨Z1350,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1350,Z1350⟩,⟨(R u107 Z2241 107),(zp false [5,9,33] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 3 0 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),Z1513,Z1513⟩,⟨(R Z2482 u128 128),(zp false [9,29,30] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 37 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z178,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z178,Z178⟩,⟨Z1076,(zp true [14,26,62] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1859,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z1859,Z1859⟩,⟨Z2734,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z353,(zp true [26,62] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R Z1227 u56 56),(zp true [19,41,47] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2097 u102 102),(zp false [3,5,29] [] 0 0 (by decide)),(R Z2097 u102 102),(R Z2097 u102 102)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,28,62] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1408 u92 92),(zp true [28,35,62] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [5,29,30] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 44 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z924,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z924,Z924⟩,⟨Z1611,(zp false [5,9] [46] 0 1 (by decide)),Z1611,Z1611⟩,⟨(R u116 bk113.1.2.2.1.1 116),(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),(R u116 bk113.1.2.2.1.1 116),(R u116 bk113.1.2.2.1.1 116)⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1107,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1107,Z1107⟩,⟨bk109.1.1.2.2.2.1,(zp false [18,29] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2816 120),(zp false [29,33,39] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z381,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z381,Z381⟩,⟨Z1301,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1301,Z1301⟩,⟨Z2198,(zp false [3,17,39] [] 0 0 (by decide)),Z2198,Z2198⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z604,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z604,Z604⟩,⟨(R u28 Z1425 28),(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 53 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u87 Z968 87),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u64 (R u28 Z1638 28) 64),(zp false [6,17] [46] 0 1 (by decide)),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨bk113.2.1.1.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z268,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z268,Z268⟩,⟨Z1139,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1139,Z1139⟩,⟨Z2017,(zp false [20,53] [46] 0 1 (by decide)),Z2017,Z2017⟩,bk49.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u28 Z1322 28),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1477,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z1477,Z1477⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,18,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u28 Z1003 28),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1779 u102 102),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 (R u116 Z2673 116) 120),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩⟩,⟨⟨Z309,(zp true [21,41] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R u87 Z1192 87),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2058,(zp false [24,57] [40] 1 0 (by decide)),Z2058,Z2058⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z500,(zp true [7,14,62] [] 0 0 (by decide)),Z500,Z500⟩,⟨(R Z1354 u92 92),(zp true [26,35,62] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 3 5 (by decide))⟩,⟨⟨Z772,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z772,Z772⟩,⟨Z1517,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1517,Z1517⟩,⟨(R Z2486 u128 128),(zp false [9,29,57] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1573,(zp false [3,6] [46] 0 1 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z184,(zp true [11,26] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1095,(zp true [14,28,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1870,(zp false [17,29] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨(R (R Z2760 u56 56) u62 62),(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z359,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z359,Z359⟩,⟨Z1275,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1275,Z1275⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,6,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1412,(zp true [28,38,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,29,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 47 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z930,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z930,Z930⟩,⟨(R u87 Z1615 87),(zp false [5,20] [40] 1 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1111,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1111,Z1111⟩,⟨Z1947,(zp false [18,57] [46] 0 1 (by decide)),Z1947,Z1947⟩,⟨(R u120 (R u87 Z2820 87) 120),(zp false [29,39,54] [] 0 0 (by decide)),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z388,(R (R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u102 102) u126 126),Z388,Z388⟩,⟨Z1306,(zp true [25,26,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2203,(zp false [3,18,39] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨(R Z614 u92 92),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u28 Z1429 28),(R (R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u96 96) u102 102) u126 126),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨bk109.1.2.1.1.2,(zp false [6,29,54] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 54 0 (by decide)),Z87,Z87⟩,⟨(R u87 Z981 87),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u120 (R u116 Z2659 116) 120),(zp false [18,20,29] [] 0 0 (by decide)),(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩⟩,⟨⟨Z273,(zp true [14,47] [32] 0 1 (by decide)),Z273,Z273⟩,⟨(R Z1143 u88 88),(zp true [19,25,41] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2041,Z2041⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z471,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z471,Z471⟩,⟨Z1326,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1326,Z1326⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨(R Z694 u16 16),(zp true [11,25,26] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1494,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),Z1494,Z1494⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨Z158,(m.conC 6 (by decide)),Z158,Z158⟩,⟨(R u116 Z1025 116),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1784,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),Z1784,Z1784⟩,⟨bk49.2.1.2.2.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z325 u23 23),(zp true [25,59] [32] 0 1 (by decide)),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2067,(zp false [29,53] [46] 0 1 (by decide)),Z2067,Z2067⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨(R Z507 u78 78),(zp true [7,19,62] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1359 u92 92),(zp true [26,38,62] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨Z776,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z776,Z776⟩,⟨Z1521,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1521,Z1521⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 35 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R (R Z824 u78 78) u96 96),(zp true [11,35,59] [] 0 0 (by decide)),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1531,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1531,Z1531⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z164,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z164,Z164⟩,⟨(R Z1063 u23 23),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,33,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z335,(zp true [26,35] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1215,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1215,Z1215⟩,⟨(R u120 Z2083 120),(zp false [30,57] [46] 0 1 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z512,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z512,Z512⟩,⟨(R u28 Z1365 28),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 41 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z906,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1582,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1582,Z1582⟩,⟨Z2522,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z191,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),Z191,Z191⟩,⟨Z1100,(zp true [14,28,62] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R u116 Z1880 116),(zp false [17,53] [46] 0 1 (by decide)),(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨Z2801,(zp false [24,29,30] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨Z369,(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u96 96) u126 126),Z369,Z369⟩,⟨Z1283,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1283,Z1283⟩,⟨Z2155,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(R u116 (zu 59 1 [57,51,43] (by decide)) 116)⟩,⟨⟨(R u28 Z573 28),(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u28 Z1418 28),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 47 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z936,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z936,Z936⟩,⟨(R u28 Z1626 28),(zp false [5,30] [40] 0 0 (by decide)),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨bk113.1.2.1.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z244,(R (R (R (zp true [13,61] [16] 0 0 (by decide)) u62 62) u78 78) u126 126),Z244,Z244⟩,⟨Z1126,(zp true [14,38,62] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1964,(zp false [20,29] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R u87 Z2833 87),(zp false [30,33,57] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u28 Z1311 28),(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [11,19,25] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u28 Z1434 28),(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨bk45.2.2.1.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 9 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u28 Z991 28),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1743,(zp false [9,20] [46] 0 1 (by decide)),Z1743,Z1743⟩,⟨(R u120 (R u116 Z2665 116) 120),(zp false [18,29,30] [] 0 0 (by decide)),(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩⟩,⟨⟨(R Z296 u102 102),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1185 87),(zp true [19,26,59] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2048,Z2048⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨Z483,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z483,Z483⟩,⟨Z1341,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1341,Z1341⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1503,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1503,Z1503⟩,⟨(R Z2457 u16 16),(zp false [9,24,30] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 37 2 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R Z1541 u62 62),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z172,(zp true [7,26] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R u87 Z1070 87),(zp true [14,26,28] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1850,(zp false [17,18] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z345 87),(zp true [26,47] [32] 0 1 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1224 u23 23) u56 56),(zp true [19,38,47] [] 0 0 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2093,(zp false [39,57] [46] 0 1 (by decide)),Z2093,Z2093⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,28,47] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1403,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1403,Z1403⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 42 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z921,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z921,Z921⟩,⟨Z1591,(zp false [3,39] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1104,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1104,Z1104⟩,⟨Z1890,(zp false [18,20] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2811 u23 23) u56 56),(zp false [29,30,39] [] 0 0 (by decide)),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [35,38] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1292,(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1292,Z1292⟩,⟨Z2177,(zp false [3,17,20] [] 0 0 (by decide)),Z2177,Z2177⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z593,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z593,Z593⟩,⟨(R u28 Z1422 28),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨bk109.2.1.1.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 48 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z959 u23 23),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u64 (R u28 Z1632 28) 64),(zp false [5,54] [46] 0 1 (by decide)),(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,⟨(R u116 bk113.2.1.2.2.1 116),(zp false [17,30,57] [] 0 0 (by decide)),(R u116 bk113.2.1.2.2.1 116),(R u116 bk113.2.1.2.2.1 116)⟩⟩,⟨⟨Z262,(zp true [14,19] [16] 1 0 (by decide)),Z262,Z262⟩,⟨Z1130,(zp true [14,59,62] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1969,(zp false [20,33] [46] 0 1 (by decide)),Z1969,Z1969⟩,(R u120 (R u116 (zu 55 1 [53,51,39] (by decide)) 116) 120)⟩,⟨⟨Z406,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z406,Z406⟩,⟨(R u28 Z1319 28),(R (zp true [25,37,62] [] 0 0 (by decide)) u102 102),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,19,41] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1467,(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1467,Z1467⟩,⟨bk45.2.1.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 57 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u28 Z997 28),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1756,(zp false [9,33] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨(R u116 Z2669 116),(zp false [18,29,54] [] 0 0 (by decide)),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z300,(zp true [19,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R u87 Z1189 87),(zp true [19,28,47] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2053,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2053,Z2053⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z489,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1351,(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1351,Z1351⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,9,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zb 3 1 (by decide))⟩,⟨⟨Z750,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z750,Z750⟩,⟨Z1514,(R (R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1514,Z1514⟩,⟨Z2483,(zp false [9,29,33] [] 0 0 (by decide)),Z2483,Z2483⟩,(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z179,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z179,Z179⟩,⟨Z1077,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1077,Z1077⟩,⟨(R Z1862 u52 52),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z354,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z354,Z354⟩,⟨Z1254,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨Z2102,(zp false [3,5,33] [] 0 0 (by decide)),Z2102,Z2102⟩,bk107.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1409 u92 92),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.1.2.2.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 44 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z926,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨(R u87 Z1612 87),(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u116 bk113.1.2.2.1.2.1 116),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R u116 bk113.1.2.2.1.2.1 116),(R u116 bk113.1.2.2.1.2.1 116)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1108,(zp true [14,35,59] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨bk109.1.2.1.1.1,(zp false [18,30] [46] 0 1 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u120 (R u87 Z2817 87) 120),(zp false [29,33,53] [] 0 0 (by decide)),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z383,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z383,Z383⟩,⟨Z1302,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1302,Z1302⟩,⟨Z2200,(zp false [3,17,53] [] 0 0 (by decide)),Z2200,Z2200⟩,bk109.2.2.1.2.1⟩,⟨⟨Z609,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z609,Z609⟩,⟨(R u28 Z1426 28),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨bk109.1.2.2.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 53 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u87 Z969 87),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 Z1640 64),(zp false [6,20] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z270,(zp true [14,35] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1140,(zp true [19,25,26] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z2018,(zp false [20,54] [40] 1 0 (by decide)),Z2018,Z2018⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z455,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z455,Z455⟩,⟨(R u28 Z1323 28),(zp true [25,47,62] [] 0 0 (by decide)),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,29,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z688,(zp true [11,19,62] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1489,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1489,Z1489⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 1 (by decide)),Z141,Z141⟩,⟨(R u28 Z1006 28),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z1780 u102 102),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u116 Z2678 116),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z321 u23 23),(zp true [21,41] [32] 0 1 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),(R (R (zp true [19,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2060,(zp false [29,30] [46] 0 1 (by decide)),Z2060,Z2060⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z501,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z501,Z501⟩,⟨(R Z1355 u92 92),(R (R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨Z773,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z773,Z773⟩,⟨Z1518,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1518,Z1518⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1575,(zp false [3,9] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z185,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z185,Z185⟩,⟨Z1096,(zp true [14,28,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R u116 Z1873 116),(zp false [17,29] [46] 0 1 (by decide)),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u120 Z2764 120),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z360,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z360,Z360⟩,⟨Z1276,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1276,Z1276⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u28 Z1414 28),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 47 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z931,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z931,Z931⟩,⟨(R u87 Z1616 87),(zp false [5,20] [46] 0 1 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.2.2.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1112,(R (R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1112,Z1112⟩,⟨Z1955,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1955,Z1955⟩,⟨(R u120 Z2821 120),(zp false [29,39,57] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z390,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z390,Z390⟩,⟨Z1307,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1307,Z1307⟩,⟨Z2204,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z2204,Z2204⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨(R Z615 u92 92),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1430 28),(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u102 102),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨bk109.2.1.2.1.1,(zp false [6,39,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 54 1 (by decide)),Z88,Z88⟩,⟨Z982,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z982,Z982⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u120 (R u116 Z2660 116) 120),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩⟩,⟨⟨Z276,(zp true [14,59] [16] 0 0 (by decide)),Z276,Z276⟩,⟨(R Z1144 u88 88),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2043,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2043,Z2043⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z472,(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),Z472,Z472⟩,⟨Z1327,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1327,Z1327⟩,⟨bk107.1.2.2.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(m.conC 1 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1495,(R (R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1495,Z1495⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 62 4 (by decide)),Z159,Z159⟩,⟨(R u116 Z1031 116),(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z328,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z328,Z328⟩,⟨(R (R u87 Z1197 87) u88 88),(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2075 u56 56),(zp false [29,54] [46] 0 1 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z508 u78 78),(zp true [7,21,25] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1360,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z808,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z808,Z808⟩,⟨Z1522,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1522,Z1522⟩,⟨bk49.1.1.1.1.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,(zb 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 35 3 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1533,(zp true [41,47,62] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨(R u49 Z2505 49),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z165,(zp true [7,14] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R Z1064 u23 23),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1833,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),Z1833,Z1833⟩,⟨bk113.2.2.1.1.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u87 Z336 87),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1218,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1218,Z1218⟩,⟨Z2084,(zp false [33,39] [46] 0 1 (by decide)),Z2084,Z2084⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1371,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1371,Z1371⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 41 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z907,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z907,Z907⟩,⟨Z1584,(zp false [3,30] [40] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z192,(zp true [11,38] [16] 1 0 (by decide)),Z192,Z192⟩,⟨Z1101,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1101,Z1101⟩,⟨(R u116 Z1882 116),(zp false [17,54] [46] 0 1 (by decide)),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨Z2804,(zp false [24,29,53] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z372,(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u96 96) u126 126),Z372,Z372⟩,⟨Z1284,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1284,Z1284⟩,⟨Z2172,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2172,Z2172⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R u28 Z579 28),(zp true [7,38,59] [] 0 0 (by decide)),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1419 28),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨bk109.1.2.2.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 48 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z956,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z956,Z956⟩,⟨Z1627,(zp false [5,30] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨bk49.2.1.1.1.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z247,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z247,Z247⟩,⟨Z1127,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1127,Z1127⟩,⟨Z1965,(zp false [20,30] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R u120 (R u116 Z2867 116) 120),(zp false [30,39,57] [] 0 0 (by decide)),(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (zp true [41,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1315,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1315,Z1315⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,19,26] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u28 Z1435 28),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨bk45.2.1.2.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 57 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z992,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z992,Z992⟩,⟨Z1744,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1744,Z1744⟩,⟨(R u120 (R u116 Z2666 116) 120),(zp false [18,29,33] [] 0 0 (by decide)),(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [19,35] [16] 1 0 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1186 87),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2049,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z2049,Z2049⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z484,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z484,Z484⟩,⟨Z1342,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1342,Z1342⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z747 u16 16),(zp true [11,26,47] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1509,Z1509⟩,⟨Z2474,(zp false [9,24,39] [] 0 0 (by decide)),Z2474,Z2474⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 37 3 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1545 u62 62),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z173,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),Z173,Z173⟩,⟨(R u87 Z1071 87),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1852,(zp false [17,20] [40] 1 0 (by decide)),Z1852,Z1852⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z346 87),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1225 u23 23) u56 56),(zp true [19,38,59] [] 0 0 (by decide)),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2094 120),(zp false [53,54] [46] 0 1 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,28,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1404,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1404,Z1404⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 42 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z922,Z922⟩,⟨(R u87 Z1609 87),(zp false [3,53] [46] 0 1 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1105,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1105,Z1105⟩,⟨bk45.1.1.2.2.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2812 u23 23) u56 56),(zp false [29,30,53] [] 0 0 (by decide)),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1293,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1293,Z1293⟩,⟨Z2178,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2178,Z2178⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z596,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z596,Z596⟩,⟨(R u28 Z1423 28),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 53 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z960,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z960,Z960⟩,⟨(R u64 Z1634 64),(zp false [5,57] [46] 0 1 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u116 bk113.2.1.2.1.2.1 116),(zp false [17,33,39] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.2.1 116),(R u116 bk113.2.1.2.1.2.1 116)⟩⟩,⟨⟨Z263,(zp true [14,26] [16] 1 0 (by decide)),Z263,Z263⟩,⟨Z1131,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1131,Z1131⟩,⟨Z1996,(zp false [20,39] [40] 1 0 (by decide)),Z1996,Z1996⟩,(R (R u120 (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u28 Z1320 28),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u43 Z2225 43),(zp false [3,29,30] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,19,47] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1468,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1468,Z1468⟩,⟨bk109.2.2.1.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u28 Z1000 28),(R (R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u102 102) u126 126),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1772,(zp false [9,39] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨(R u120 (R u116 Z2671 116) 120),(zp false [18,29,57] [] 0 0 (by decide)),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩⟩,⟨⟨Z304,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),Z304,Z304⟩,⟨(R u87 Z1190 87),(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,(zp false [24,33] [46] 0 1 (by decide)),Z2054,Z2054⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z495,(zp true [7,14,59] [] 0 0 (by decide)),Z495,Z495⟩,⟨Z1352,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1352,Z1352⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨Z755,(zp true [11,28,47] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1515,(R (R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1515,Z1515⟩,⟨(R Z2484 u128 128),(zp false [9,29,39] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(zp false [20] [40,46] 1 0 (by decide)),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z181,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z181,Z181⟩,⟨(R u87 Z1083 87),(zp true [14,28,35] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1863 u52 52),(zp false [17,24] [40] 1 0 (by decide)),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R Z2757 u56 56),(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z356,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z356,Z356⟩,⟨Z1255,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1255,Z1255⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,5,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u96 96) u102 102),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1410 u92 92),(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 44 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z927,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z927,Z927⟩,⟨(R u87 Z1613 87),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u116 bk113.1.2.1.2.2.2 116),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R u116 bk113.1.2.1.2.2.2 116),(R u116 bk113.1.2.1.2.2.2 116)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1109,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1109,Z1109⟩,⟨(R Z1939 u102 102),(zp false [18,33] [46] 0 1 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2818 120),(zp false [29,33,54] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z384,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z384,Z384⟩,⟨Z1304,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1304,Z1304⟩,⟨Z2201,(zp false [3,18,29] [] 0 0 (by decide)),Z2201,Z2201⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u28 Z1427 28),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u102 102),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨bk109.1.2.1.2.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u87 Z979 87),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 (R u28 Z1643 28) 64),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z271,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z271,Z271⟩,⟨Z1141,(zp true [19,25,28] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z2020,(zp false [20,57] [40] 1 0 (by decide)),Z2020,Z2020⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z459,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),Z459,Z459⟩,⟨Z1324,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1324,Z1324⟩,⟨bk107.2.1.1.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u64 (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u56 56) u62 62) 64)⟩,⟨⟨(R Z692 u16 16),(zp true [11,21,26] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1490,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1490,Z1490⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,20,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z148,(m.conC 7 (by decide)),Z148,Z148⟩,⟨Z1018,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1018,Z1018⟩,⟨Z1781,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1781,Z1781⟩,⟨Z2681,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z323 u23 23),(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2062,(zp false [29,39] [46] 0 1 (by decide)),Z2062,Z2062⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z505,(zp true [7,19,47] [] 0 0 (by decide)),Z505,Z505⟩,⟨(R Z1356 u92 92),(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 5 1 (by decide))⟩,⟨⟨Z774,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z774,Z774⟩,⟨Z1519,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),Z1519,Z1519⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 39 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z883,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨Z1576,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1576,Z1576⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z188,(zp true [11,35] [16] 1 0 (by decide)),Z188,Z188⟩,⟨Z1097,(zp true [14,28,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R u116 Z1875 116),(zp false [17,30] [46] 0 1 (by decide)),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u120 Z2773 120),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z363,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),Z363,Z363⟩,⟨Z1278,(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,9,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u28 Z1415 28),(zp true [28,38,62] [] 0 0 (by decide)),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨bk45.1.2.1.2.1,(zp false [5,30,39] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 47 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z932,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z932,Z932⟩,⟨Z1617,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1617,Z1617⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1113,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1113,Z1113⟩,⟨Z1956,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1956,Z1956⟩,⟨(R u120 (R u87 Z2822 87) 120),(zp false [29,53,54] [] 0 0 (by decide)),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z392,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z392,Z392⟩,⟨(R u28 Z1308 28),(R (zp true [25,28,37] [] 0 0 (by decide)) u102 102),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2205,(zp false [3,20,29] [] 0 0 (by decide)),Z2205,Z2205⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R Z616 u92 92),(zp true [11,14,26] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u28 Z1431 28),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2328 109),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 54 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z986,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z986,Z986⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [9,17] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u120 (R u116 Z2661 116) 120),(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩⟩,⟨⟨Z285,(zp true [14,59] [32] 0 0 (by decide)),Z285,Z285⟩,⟨(R Z1145 u88 88),(zp true [19,26,28] [] 0 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2044,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2044,Z2044⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z475,(zp true [7,11,59] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1338,(zp true [26,28,62] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨Z696,(zp true [11,25,41] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1497,(zp true [35,38,47] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 63 0 (by decide)),Z160,Z160⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [14,19,26] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [15,29] [40] 0 0 (by decide)) u16 16),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.2.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z329 87),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2080,(zp false [29,57] [40] 1 0 (by decide)),Z2080,Z2080⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨Z509,(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),Z509,Z509⟩,⟨(R u28 Z1361 28),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨bk43.2.2.1.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 7 0 (by decide))⟩,⟨⟨Z810,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z810,Z810⟩,⟨Z1525,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1525,Z1525⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 37 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R Z827 u78 78) u96 96),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1536,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1536,Z1536⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z166,(zp true [7,19] [16] 1 0 (by decide)),Z166,Z166⟩,⟨(R Z1065 u23 23),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1837,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1837,Z1837⟩,⟨bk113.2.2.2.1.1,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u87 Z340 87),(zp true [26,41] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1222 u23 23),(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 Z2085 120),(zp false [33,53] [46] 0 1 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,bk43.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1386,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z1386,Z1386⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 41 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z908,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z1585,(zp false [3,30] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z193,(zp true [11,41] [32] 0 1 (by decide)),Z193,Z193⟩,⟨Z1102,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1102,Z1102⟩,⟨(R u116 Z1883 116),(zp false [17,57] [40] 1 0 (by decide)),(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R (R Z2809 u23 23) u56 56),(zp false [24,29,57] [] 0 0 (by decide)),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1286,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1286,Z1286⟩,⟨Z2175,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1420 28),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨bk109.2.1.1.1.1,(zp false [5,53,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 48 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z957 u23 23),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u64 Z1629 64),(zp false [5,30] [46] 0 1 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z260,(R (R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78) u126 126),Z260,Z260⟩,⟨Z1128,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1128,Z1128⟩,⟨Z1966,(zp false [20,30] [46] 0 1 (by decide)),Z1966,Z1966⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120)⟩,⟨⟨(R Z403 u88 88),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1316,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1316,Z1316⟩,⟨bk43.1.2.2.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u28 Z1437 28),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨bk45.2.1.2.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 57 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u28 Z994 28),(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1754,(zp false [9,30] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨(R u120 (R u116 Z2667 116) 120),(zp false [18,29,39] [] 0 0 (by decide)),(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [19,35] [32] 0 1 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1187 87),(zp true [19,26,62] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2050,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z2050,Z2050⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨Z485,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z485,Z485⟩,⟨Z1343,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1343,Z1343⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,9,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z748 u16 16),(zp true [11,26,59] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1510,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1510,Z1510⟩,⟨Z2479,(zp false [9,24,57] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 37 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1550,(zp true [47,59,62] [] 0 0 (by decide)),Z1550,Z1550⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z176,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z176,Z176⟩,⟨(R u87 Z1072 87),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1858 u52 52),(zp false [17,20] [46] 0 1 (by decide)),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨Z2731,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z348,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z348,Z348⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2095 120),(zp false [53,57] [46] 0 1 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1407 u92 92),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,24,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 42 5 (by decide)),Z35,Z35⟩,⟨Z923,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z923,Z923⟩,⟨Z1610,(zp false [5,6] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1106,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1106,Z1106⟩,⟨bk109.1.1.2.2.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2815 120),(zp false [29,30,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z380,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z380,Z380⟩,⟨Z1299,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1299,Z1299⟩,⟨Z2195,(zp false [3,17,29] [] 0 0 (by decide)),Z2195,Z2195⟩,bk109.2.2.2.2.1⟩,⟨⟨Z602,(zp true [7,59,62] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R u28 Z1424 28),(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 53 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u87 Z967 87),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u28 Z1636 28),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u116 bk113.2.1.2.1.1 116),(zp false [17,33,53] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.1 116),(R u116 bk113.2.1.2.1.1 116)⟩⟩,⟨⟨Z267,(zp true [14,26] [32] 0 1 (by decide)),Z267,Z267⟩,⟨Z1138,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1138,Z1138⟩,⟨Z2006,(zp false [20,53] [40] 1 0 (by decide)),Z2006,Z2006⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u28 Z1321 28),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,19,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1471,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1471,Z1471⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(zp false [9,18,29] [] 0 0 (by decide)),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 8 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1001,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1001,Z1001⟩,⟨(R Z1778 u102 102),(zp false [9,53] [46] 0 1 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 (R u116 Z2672 116) 120),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩⟩,⟨⟨Z307,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),Z307,Z307⟩,⟨(R u87 Z1191 87),(zp true [19,28,62] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2056,(zp false [24,53] [46] 0 1 (by decide)),Z2056,Z2056⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z499,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨Z1353,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1353,Z1353⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨Z758,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z758,Z758⟩,⟨Z1516,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),Z1516,Z1516⟩,⟨(R Z2485 u128 128),(zp false [9,29,53] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 38 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1572,(zp false [3,5] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z182,(zp true [11,14] [32] 0 1 (by decide)),Z182,Z182⟩,⟨Z1093,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1093,Z1093⟩,⟨(R u116 Z1869 116),(zp false [17,24] [46] 0 1 (by decide)),(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R (R Z2758 u56 56) u62 62),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z357,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z357,Z357⟩,⟨Z1260,(zp true [19,47,62] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,6,29] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1411 u92 92),(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.1.2.2.1.1,(zp false [5,29,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z929,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1614,(zp false [5,17] [46] 0 1 (by decide)),Z1614,Z1614⟩,⟨(R u116 bk113.1.2.1.2.2.1 116),(zp false [17,24,29] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.1 116),(R u116 bk113.1.2.1.2.2.1 116)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1110,(zp true [14,35,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1944,(zp false [18,53] [46] 0 1 (by decide)),Z1944,Z1944⟩,⟨(R u120 Z2819 120),(zp false [29,39,53] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z386,(R (R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u102 102) u126 126),Z386,Z386⟩,⟨Z1305,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),Z1305,Z1305⟩,⟨Z2202,(zp false [3,18,30] [] 0 0 (by decide)),Z2202,Z2202⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z613,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨(R u28 Z1428 28),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨bk109.1.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u87 Z980 87),(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [6,29] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z272,(zp true [14,41] [32] 0 1 (by decide)),Z272,Z272⟩,⟨(R Z1142 u88 88),(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2021,(zp false [20,57] [46] 0 1 (by decide)),Z2021,Z2021⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z463,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z463,Z463⟩,⟨Z1325,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1325,Z1325⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1493,(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1493,Z1493⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,20,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z151,(zb 62 0 (by decide)),Z151,Z151⟩,⟨(R u116 Z1019 116),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1782 u102 102),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z324 u23 23),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2064,(zp false [29,53] [40] 1 0 (by decide)),Z2064,Z2064⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1357 u92 92),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,17,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 5 4 (by decide))⟩,⟨⟨Z775,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z775,Z775⟩,⟨Z1520,(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1520,Z1520⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z904,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨Z1578,(zp false [3,17] [46] 0 1 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z189,(zp true [11,35] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1098,(zp true [14,28,59] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1876,(zp false [17,33] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨(R (R Z2785 u102 102) u126 126),(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z365,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z365,Z365⟩,⟨Z1279,(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),Z1279,Z1279⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,9,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u64 (R u28 (zu 59 0 [57,63,27] (by decide)) 28) 64)⟩,⟨⟨Z565,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z565,Z565⟩,⟨(R u28 Z1416 28),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u45 Z2312 45),(zp false [5,30,57] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 47 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z933,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z933,Z933⟩,⟨(R u87 Z1618 87),(zp false [5,24] [46] 0 1 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.2.1.1.1.1,(zp false [17,29,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1114,(zp true [14,38,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1959,(zp false [20,24] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨(R u120 (R u87 Z2823 87) 120),(zp false [29,53,57] [] 0 0 (by decide)),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z394,(zp true [41,59] [32] 0 1 (by decide)),Z394,Z394⟩,⟨(R u28 Z1309 28),(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2206,(zp false [3,20,39] [] 0 0 (by decide)),Z2206,Z2206⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z617 u92 92),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u28 Z1432 28),(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨Z2329,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z989,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z989,Z989⟩,⟨Z1731,(zp false [9,18] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨(R u116 Z2662 116),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1146,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1146,Z1146⟩,⟨Z2046,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2046,Z2046⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z478,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z478,Z478⟩,⟨Z1339,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1339,Z1339⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z697 u16 16),(zp true [11,25,59] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1498,(zp true [35,38,59] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 63 3 (by decide)),Z161,Z161⟩,⟨Z1042,(zp true [14,19,28] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u87 Z332 87),(zp true [26,28] [32] 0 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2081 120),(zp false [30,33] [46] 0 1 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1362 28),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,20,33] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 7 1 (by decide))⟩,⟨⟨Z812,(zp true [11,35,41] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1527,(zp true [38,59,62] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 35 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
