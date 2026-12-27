import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s31937 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 131952670539816) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 14161313828) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 1310768) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 10603487262) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 9297978767246163886132) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 846770199574429734) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 17046683683) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211743) (lf 113262583201856) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 134149814779916) (lf 778271) (lf 778271)) (node (lf 8523833459) (lf 104466221613104) (lf 8523833459) (lf 8523833459))) (node (node (lf 8412490009117514285188) (lf 7600878300367170224158) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259986953) (lf 1008911876090396736) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 855765297221992468) (lf 16040911047) (lf 16040911047)) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 7449485355) (lf 1134999473396285480) (lf 7449485355) (lf 7449485355)) (node (lf 53331750395977) (lf 1728568) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856897103) (lf 15570567272) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13892706443) (lf 864783498371137576) (lf 13892706443) (lf 13892706443)) (node (lf 1098977826827436180) (lf 8265006135112823734324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729161) (lf 738667307924226060) (lf 729161) (lf 729161)) (node (lf 112434676557187077582389300) (lf 801734195516145706) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 221195) (lf 1135017070347386952) (lf 221195) (lf 221195)) (node (lf 139650863194270) (lf 13690896460) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976446263456) (lf 8707610878401625505806) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105067245757) (lf 16375513136) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31338833174565) (lf 864777995511398430) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 1135017065582329928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 1062930883168108564) (lf 132506789404841) (lf 132506789404841)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3375473) (lf 1006706695) (lf 1006706695)) (node (lf 4362477613) (lf 7600878308063751618604) (lf 4362477613) (lf 4362477613)) (node (lf 14027432137) (lf 1062937482117349384) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788374758) (lf 801730896981262372) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 87970460827784) (lf 12214255651) (lf 87970460827784) (lf 87970460827784)) (node (lf 1107986125593821334) (lf 9298167918430513791028) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608356753915930) (lf 8707628891700623392780) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 1062942977796014122) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282391) (lf 1135039060579942512) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953551008) (lf 17046683732) (lf 12953551008) (lf 12953551008)) (node (lf 1990819) (lf 747685509006147604) (lf 1990819) (lf 1990819)) (node (lf 14093884494345342271550) (lf 1062953972912341048) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57728186064937) (lf 8265069173412979130398) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162629) (lf 1144052852273938516) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 9003074038853966594068) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522871))) (node (node (node (lf 9740205152082650513412) (lf 3375485) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133602945163411) (lf 8855364991469339918380) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 9127198728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 936838887815708708) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 434197) (lf 1335380) (lf 434197) (lf 434197)) (node (lf 8120639541) (lf 8265006136212335362102) (lf 8120639541) (lf 8120639541)) (node (lf 6510321749) (lf 1071933684510556172) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393785) (lf 9003074050948594499626) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1351843) (lf 8855211861385427648542) (lf 1351843) (lf 1351843)) (node (lf 918844288368394372) (lf 9150485886046581620800) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443613413) (lf 747678905225494548) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 15973449838) (lf 3350935) (lf 3350935))) (node (node (lf 1053936882281627786) (lf 7084360464600666636328) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629957) (lf 1071979316391034894) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 11141382182) (lf 68726792478797) (lf 68726792478797)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 7527136365566029725736) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297862) (lf 122608164356138) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057627309) (lf 130852622024760) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167751181) (lf 878307491057238046) (lf 5167751181) (lf 5167751181)) (node (lf 103915996995733) (lf 112162266251316) (lf 103915996995733) (lf 103915996995733)) (node (lf 1630359) (lf 846758103201513484) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 1044926379994775590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 819742003734659206) (lf 900827140743299136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956063) (lf 136352327729216) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 81373390077966) (lf 1826975) (lf 1826975)) (node (lf 16980599019) (lf 129754989428784) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691323431) (lf 109961766567966) (lf 3691323431) (lf 3691323431)) (node (lf 57729796874249) (lf 1144019866924777536) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 9932505108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473693))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 4228259855) (lf 9371954888128416448552) (lf 4228259855) (lf 4228259855)) (node (lf 114912858317001) (lf 1728700) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438324303) (lf 747687701318516772) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113810124955787) (lf 810742501865848876) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307680295) (lf 9371810779537410097204) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 7010501415318493364236) (lf 16711885001) (lf 16711885001)) (node (lf 136905641320629) (lf 1062942977795948586) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 156132396138508) (lf 1135019269370642508) (lf 156132396138508) (lf 156132396138508)) (node (lf 35738356228145) (lf 138552156323916) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 93468018163726) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 11945836594) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26940786663433) (lf 9298023791147809767454) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 9372081006510169096264) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803301) (lf 855787293226024980) (lf 136905372803301) (lf 136905372803301)) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 7583834161) (lf 105564659515436) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353737) (lf 846766899026231304) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983758) (lf 936838887815643172) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114359947853960) (lf 100061195714595) (lf 114359947853960) (lf 114359947853960)) (node (lf 3825655861) (lf 112162400469046) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 76969572433932) (lf 2056413) (lf 2056413)) (node (lf 8523800679) (lf 882808892466692138) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140627843104918) (lf 756691604454309918) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 139653010145376) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 936836693356052500) (lf 7852597349) (lf 7852597349)) (node (lf 140204310388927) (lf 15972810808) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 92919941079177) (lf 1134993975838146590) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947140) (lf 9372081032898448162936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960523) (lf 765702107344224292) (lf 7449960523) (lf 7449960523)) (lf 3375425))) (node (node (node (lf 13490004101) (lf 3506557) (lf 13490004101) (lf 13490004101)) (node (lf 1089970077883973778) (lf 1144008871808499756) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974937) (lf 882808890184990728) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 11006312484) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 98966046916740) (lf 15033720928) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120639529) (lf 8265060179407863906358) (lf 8120639529) (lf 8120639529)) (node (lf 6241820749) (lf 1062952875548573708) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466033208) (lf 103366038798384) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 918839882737614912) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 8707610881700160389140) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 8560226103384309628990) (lf 3211529) (lf 3211529))) (node (node (lf 26941055131685) (lf 9371756729744811786280) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 122606553661476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 103365502828586) (lf 68726792233005) (lf 68726792233005)) (lf 3539273)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 9150449844055423057960) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8781650092016033906830) (lf 122607492284464) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 1540256) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11610988677) (lf 927831144039825438) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573461) (lf 131953475846196) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 81373255860236) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 1044926379994841126) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1261056275651919880) (lf 1008913531800387648) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523341855) (lf 113263120072776) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 1062937482520002574) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072701) (lf 1062953972912341040) (lf 2072701) (lf 2072701))) (node (node (lf 127005875314855) (lf 123155906297886) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 9150666030031676768320) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 8707664924895688933396) (lf 66528037642281) (lf 66528037642281)) (lf 3408159))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 2886000655) (lf 810742496564248620) (lf 2886000655) (lf 2886000655)) (node (lf 123709085573321) (lf 846753704886501384) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 765702099828031524) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026924173) (lf 819754099167117364) (lf 14026924173) (lf 14026924173)) (node (lf 105015642841255) (lf 9371864822732938641460) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007709) (lf 747674507178983436) (lf 1007709) (lf 1007709)) (node (lf 136905641205941) (lf 801734195918815274) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1279072873453092876) (lf 138549404860500) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 175926223028272) (lf 131955220676686) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 846774596010393614) (lf 1876131) (lf 1876131)) (node (lf 1139548161054572732) (lf 8707718984583891894322) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 57727112241161) (lf 8855337962174994251806) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 9298167931624653324364) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 1098981673104474132) (lf 136904835899561) (lf 136904835899561)) (lf 3277107))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333661736) (lf 11543412780) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 696403) (lf 747672308692598792) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 11006246948) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 131953610063926) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728715) (lf 1098955282677366796) (lf 1728715) (lf 1728715)) (node (lf 16712130791) (lf 1098981674580869162) (lf 16712130791) (lf 16712130791))) (node (node (lf 12953329823) (lf 9371702681051725103134) (lf 12953329823) (lf 12953329823)) (node (lf 46734143692805) (lf 138555109113976) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 6272631656766815633428) (lf 7315693637) (lf 7315693637)) (node (lf 1148553160883421374) (lf 936856487249707076) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 92919873962120) (lf 9298167906335885885470) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827939109294114897932) (lf 1004392886252634124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 855774099891798052) (lf 16846282987) (lf 16846282987)) (lf 3506497))) (node (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 9372026947921477763116) (lf 31339638579221) (lf 31339638579221)) (node (lf 974871) (lf 7231979435594699227144) (lf 974871) (lf 974871)) (node (lf 132507124990184) (lf 1098981674178215972) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12080816260) (lf 16107462768) (lf 12080816260) (lf 12080816260)) (node (lf 139101174472877) (lf 1144014369366638646) (lf 139101174472877) (lf 139101174472877)) (node (lf 761933) (lf 8707718963693170966540) (lf 761933) (lf 761933)) (node (lf 1121531563521933528) (lf 12616925232) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99517413531813) (lf 8855247890182446678046) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503794375) (lf 9298077853035035983936) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 765693304271880212) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 127556503011396) (lf 3244301) (lf 3244301))) (node (node (lf 59926403964965) (lf 8264961092519480180776) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 1004396186398179364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824868412175078228012) (lf 1062942981286101034) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490125)))) (node (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 8265060171711282511912) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843434573) (lf 1728560) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 1044949473497514064) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 7379562419573154644020) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 103364831576076) (lf 6510288969) (lf 6510288969)) (node (lf 66528306045013) (lf 12617826342) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1261056277933621256) (lf 1135014321366990912) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 140200551833759) (lf 136352864600136) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764496) (lf 747675606690611214) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436586065690716) (lf 15570108464) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8486322021408760414342) (lf 139648580960286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 9372062987713613070400) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487591464) (lf 855765297222058004) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 4228177935) (lf 9371756731943835041836) (lf 4228177935) (lf 4228177935)) (node (lf 15101206735) (lf 6124985639985762959368) (lf 15101206735) (lf 15101206735)) (node (lf 140203907735759) (lf 7010528450110397169700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805682313) (lf 878307492533633076) (lf 10805682313) (lf 10805682313)) (node (lf 135802505322663) (lf 1116991671688134708) (lf 135802505322663) (lf 135802505322663)) (node (lf 679963) (lf 6567806579146423091212) (lf 679963) (lf 679963)) (node (lf 1135043461982863540) (lf 9002812842170206535722) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10551960982613777399830) (lf 1135030259721961507) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115624304800) (lf 15033172052) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990891) (lf 855787292823371790) (lf 1990891) (lf 1990891)) (node (lf 2089087) (lf 129754989428792) (lf 2089087) (lf 2089087))) (node (node (lf 31338833158153) (lf 9150503881753393463326) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 1117015860944044116) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 7674728321559367811092) (lf 136904835670185) (lf 136904835670185)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 11289920812058490978322) (lf 138550008840236) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728659) (lf 846770197561163784) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 9002812838871671652388) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 13691805772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 7379562420672666271798) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 97865930522636) (lf 1663131) (lf 1663131)) (node (lf 17114783975) (lf 104465013653546) (lf 17114783975) (lf 17114783975))) (node (node (lf 123158188531870) (lf 7379472335485979164702) (lf 123158188531870) (lf 123158188531870)) (node (lf 97926681115943859833552900) (lf 7600959383852160712768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 846766899831537684) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 1071971073140834384) (lf 3252619) (lf 3252619))) (node (node (lf 127554691563656) (lf 9372062969021915398174) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306155323589) (lf 14161117196) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 11007164452) (lf 15772246187) (lf 15772246187)) (lf 3227973))) (node (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 7600878312461798129716) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 6124958620587021942796) (lf 1777863) (lf 1777863)) (node (lf 132506990739664) (lf 9003074047650059616292) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 188423) (lf 16912449571) (lf 188423) (lf 188423)) (node (lf 138551351550124) (lf 9298276005921082507318) (lf 138551351550124) (lf 138551351550124)) (node (lf 16980353229) (lf 114358605185036) (lf 16980353229) (lf 16980353229)) (node (lf 136905708339416) (lf 129749620293680) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 125906229469349) (lf 100066161770526) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 8855365002464456196160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 93468420816916) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 129757942218856) (lf 3375385) (lf 3375385))) (node (node (lf 59926672416781) (lf 112161460944936) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 950363985986175012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 12617777200) (lf 139104127639757) (lf 139104127639757)) (lf 3457359))))) (node (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 103915460059277) (lf 136350717116456) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532717255) (lf 14966620196) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057823917) (lf 11946688562) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476885643) (lf 10940039198) (lf 11476885643) (lf 11476885643)) (node (lf 11363716797751741530132) (lf 9371765743541136310324) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728663) (lf 666609713886167052) (lf 1728663) (lf 1728663)) (node (lf 16846348531) (lf 93469628776486) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671546503) (lf 17046986878) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956087) (lf 12885590080) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 666610813397794830) (lf 1843423) (lf 1843423)) (node (lf 8523833451) (lf 107764756545584) (lf 8523833451) (lf 8523833451))) (node (node (lf 8412526037914533249156) (lf 819741999237611550) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 1080969471202066496) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1062930883168043028) (lf 16040911015) (lf 16040911015)) (lf 3375389))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 4228259879) (lf 1144006672785244200) (lf 4228259879) (lf 4228259879)) (node (lf 62127843418185) (lf 1826872) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574799) (lf 15839002732) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671480967) (lf 878307491728326696) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319459988) (lf 8855301945472603127860) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 991321) (lf 6567779557548658819084) (lf 991321) (lf 991321)) (node (lf 112434528969722038816768052) (lf 93462246850602) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671579283) (lf 1144024269602144328) (lf 10671579283) (lf 10671579283)) (node (lf 1144019871287656606) (lf 123158993305676) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 843877) (lf 91268994875406) (lf 843877) (lf 843877)) (node (lf 139105067180221) (lf 103366038847538) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 22542605918217) (lf 8265006123018195828766) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 8855446071655795523656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915977) (lf 1071938082557067284) (lf 136904835915977) (lf 136904835915977)) (lf 3424553))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 7583703085) (lf 819749695819005996) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353741) (lf 10738532360) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796814) (lf 90163711967268) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 114358739894408) (lf 12215148598) (lf 114358739894408) (lf 114358739894408)) (node (lf 1107989974220062870) (lf 9371954894725486215220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 9002776796880513089548) (lf 1827037) (lf 1827037)) (node (lf 8523817079) (lf 1098971775351849002) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014166282383) (lf 6715371534432717832222) (lf 105014166282383) (lf 105014166282383)) (node (lf 565315) (lf 131956428636256) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 765699907515662356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457101795695841518534718) (lf 12751192120) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727649128457) (lf 9150512888952648220702) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 9372081019704308629600) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 129752305074196) (lf 1925227) (lf 1925227)) (lf 3211577))) (node (node (node (lf 11342520455) (lf 3391869) (lf 11342520455) (lf 11342520455)) (node (lf 819754100241744018) (lf 9150512896649229615148) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 102762974708232082422267924) (lf 7010564463514253410312) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488242360368) (lf 1044925280483213348) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 696341) (lf 688195) (lf 696341) (lf 696341)) (node (lf 4362543145) (lf 9150449851752004452406) (lf 4362543145) (lf 4362543145)) (node (lf 6510321741) (lf 9395699724) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077753) (lf 129753781469226) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1368227) (lf 9150359766565317345310) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 9298059838636526469184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 747678905762365460) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 16376103028) (lf 3514795) (lf 3514795))) (node (node (lf 1053936882281627786) (lf 8264952085320225423400) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 1004392886789505044) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 93469226172458) (lf 68727060930637) (lf 68727060930637)) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 7600923341861002149928) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 1071979318270083114) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590605) (lf 1310776) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 900809546275553310) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859460787) (lf 113261777895476) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023575) (lf 7010429357724455305228) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 1071947978161651750) (lf 2007157) (lf 2007157))) (node (node (lf 3825393673) (lf 918841539252813888) (lf 3825393673) (lf 3825393673)) (node (lf 4228309023) (lf 138551351017536) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 747685508603494414) (lf 1843297) (lf 1843297)) (node (lf 17114816755) (lf 130854501072944) (lf 17114816755) (lf 17114816755))) (node (node (lf 3691307015) (lf 112160789856286) (lf 3691307015) (lf 3691307015)) (node (lf 99135754527527676485877828) (lf 8855446067257749012544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 801722101290909716) (lf 1908841) (lf 1908841)) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 7449600049) (lf 9372062974519473537064) (lf 7449600049) (lf 7449600049)) (node (lf 123709085573325) (lf 1827004) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735147) (lf 747687701855387684) (lf 8523735147) (lf 8523735147))) (node (node (lf 927828394254614662) (lf 11544059948) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407855638) (lf 900818887158333492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354476007624) (lf 8707601870102859120652) (lf 136354476007624) (lf 136354476007624)) (node (lf 139104664576181) (lf 1071950177184907306) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1279072873453092876) (lf 113260637093966) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1441187619047669808) (lf 139651667968076) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 78069084061710) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 1071960077353467954) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727649128487) (lf 9371810767442782191646) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 1008918473160163404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388489) (lf 882808890990297108) (lf 132506789388489) (lf 132506789388489)) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 62125695672361) (lf 109962706092076) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206729) (lf 8560027915313891016712) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 1044925280483147812) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 100061195821110) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 113261912113206) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810587) (lf 103363488645132) (lf 1810587) (lf 1810587)) (node (lf 8523800631) (lf 936852087995236394) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140627843104910) (lf 8264898036627138740254) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 136355548954736) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1044923084413141012) (lf 7047258181) (lf 7047258181)) (node (lf 1148555360443678942) (lf 16375513144) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 128104447402149) (lf 1144001175227105310) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344237589254090412032012) (lf 116007603929096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 90170691289124) (lf 16040960235) (lf 16040960235)) (lf 3408193))) (node (node (node (lf 13490266249) (lf 3539325) (lf 13490266249) (lf 13490266249)) (node (lf 1089971177395601554) (lf 9150593961442522431532) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 936852085713534984) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 882808892064038948) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10000416900) (lf 15033172035) (lf 10000416900) (lf 10000416900)) (node (lf 94300641436780481776877608) (lf 1008906378532257846) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8389369941) (lf 1098981672567603212) (lf 8389369941) (lf 8389369941)) (node (lf 113643491687329514818043960) (lf 855781789896425520) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88255274378863047984037892) (lf 7084360459103108497438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 8265060184905422045248) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 8781397857995132813332) (lf 15369543845) (lf 15369543845)) (node (lf 3227913) (lf 9003074061943710777406) (lf 3227913) (lf 3227913))) (node (node (lf 26941055131661) (lf 100066832859176) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 122606956314666) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630956) (lf 882798996190953514) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 9298023796645367906344) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 14965735472) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 12751994942) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758472325) (lf 89620801552414) (lf 13758472325) (lf 13758472325)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385289) (lf 738678309214519308) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867109) (lf 11140530214) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1261056277933637652) (lf 1080971125838446656) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115691372703) (lf 13422461000) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 1071944681774759950) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675347548) (lf 1098982770468175920) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 819747502366670982) (lf 131951999451166) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 9298239982621621616704) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 9002812830075578630164) (lf 62129453998121) (lf 62129453998121)) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 4228210703) (lf 8264952087519248678956) (lf 4228210703) (lf 4228210703)) (node (lf 132505178595529) (lf 6124958618387998687240) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 6567806592340562624548) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805698697) (lf 819754092724666420) (lf 10805698697) (lf 10805698697)) (node (lf 105015642841239) (lf 927840484922605620) (lf 105015642841239) (lf 105015642841239)) (node (lf 761883) (lf 8781397853597086302220) (lf 761883) (lf 761883)) (node (lf 139104664461493) (lf 846774597889441834) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 156136825323532) (lf 138551552344148) (lf 156136825323532) (lf 156136825323532)) (node (lf 1441187619047669808) (lf 136353267253326) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 7010564466812788293646) (lf 1925351) (lf 1925351)) (node (lf 1139548160517701820) (lf 129754318340146) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 31339370061861) (lf 9150485867354883948574) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772262603) (lf 9371954907919625748556) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 12617678868) (lf 136905372803273) (lf 136905372803273)) (lf 3326259))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 846767998537875464) (lf 679955) (lf 679955)) (node (lf 62129856716849) (lf 801730897383931940) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (node (lf 3825655849) (lf 136351656640566) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 9395634188) (lf 2056403) (lf 2056403)) (node (lf 16712130743) (lf 12617859114) (lf 16712130743) (lf 16712130743))) (node (node (lf 15100813471) (lf 6641602572536254922782) (lf 15100813471) (lf 15100813471)) (node (lf 46734412128261) (lf 139654620758136) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 738671705970737172) (lf 7315693605) (lf 7315693605)) (node (lf 9408965512754617893054) (lf 1044942878306795588) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127554691580068) (lf 9371954882630858309662) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306155323595) (lf 122608164110348) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 1044925284241702948) (lf 16040943819) (lf 16040943819)) (lf 3522881))) (node (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 9372062976718496792620) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038938879508502) (lf 8560145008904202862600) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587536) (lf 12617809956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (node (lf 139100905971885) (lf 9150593966940080570422) (lf 139100905971885) (lf 139100905971885)) (node (lf 1024093) (lf 9002866868873060663308) (lf 1024093) (lf 1024093)) (node (lf 136905708437736) (lf 104457765847088) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 95119098552453) (lf 9150395795362336374814) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512007) (lf 9371864829330008408128) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 7010528441314304147476) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453))) (node (node (lf 59926403964941) (lf 9150404808059149271080) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 116009482977316) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1098971778305130538) (lf 139104396091627) (lf 139104396091627)) (lf 3359055)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 3288686631) (lf 8265069178910537269288) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412361) (lf 1826864) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007367613317292) (lf 1071971071261786192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43432789794823) (lf 810740302842593320) (lf 43432789794823) (lf 43432789794823)) (node (lf 846776247694688404) (lf 7527136372163099492404) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967257) (lf 1062937482385784844) (lf 8120967257) (lf 8120967257)) (node (lf 66528305913909) (lf 104464745218086) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 105565935550622) (lf 138551887888456) (lf 105565935550622) (lf 105565935550622)) (node (lf 8302034753247350751392) (lf 747675607227482126) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088513050675347548) (lf 1099008059235991600) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1035927981061849222) (lf 7379562407478526738462) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 9372081002112122585152) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205353373736) (lf 882786895388934164) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 7449403407) (lf 100067101294636) (lf 7449403407) (lf 7449403407)) (node (lf 16174948559) (lf 666607515399782408) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485263) (lf 8707628904894762926116) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026907785) (lf 1008913530995081268) (lf 14026907785) (lf 14026907785)) (node (lf 855784546461073558) (lf 1144013269855010868) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007691) (lf 765688906225369100) (lf 1007691) (lf 1007691)) (node (lf 1117027414004498612) (lf 97867943788586) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10551960982613777399822) (lf 1135030259721961539) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953567420) (lf 16107044948) (lf 12953567420) (lf 12953567420)) (node (lf 1925315) (lf 12617629710) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902529118) (lf 130854501072952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57728185999397) (lf 9298077834343338311710) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 1144037459110920276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 107762072190996) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408183))) (node (node (node (lf 2751537159) (lf 3539321) (lf 2751537159) (lf 2751537159)) (node (lf 100617462112403) (lf 139649520484396) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135043605) (lf 74770549178376) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 97867541135396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 13825761358) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 7527136373262611120182) (lf 4362543157) (lf 4362543157)) (node (lf 2056347) (lf 103363488710668) (lf 2056347) (lf 2056347)) (node (lf 17114783927) (lf 107763548586026) (lf 17114783927) (lf 17114783927))) (node (node (lf 303139) (lf 7527046288075924013086) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 900825484228100160) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 8707601874500905631764) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 13960183888) (lf 3285391) (lf 3285391))) (node (node (lf 1400875) (lf 94569274638376) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 14966423564) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 765703206855852070) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260741))) (node (node (node (lf 13624254603) (lf 1597475) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 819754093865517108) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023641) (lf 639588116658765836) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 129753378816036) (lf 7852679219) (lf 7852679219))) (node (node (lf 450583) (lf 16912769148) (lf 450583) (lf 450583)) (node (lf 138551150149804) (lf 9372080996614564446262) (lf 138551150149804) (lf 138551150149804)) (node (lf 794719) (lf 8707908114877520871436) (lf 794719) (lf 794719)) (node (lf 136905574121688) (lf 130849266139184) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 99517413499013) (lf 7084369466302363254814) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 9150512907644345892928) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 801722100888240148) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 130857453863016) (lf 3408153) (lf 3408153))) (node (node (lf 59926403915789) (lf 113260972589096) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 1004407181514620964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 127554087092272) (lf 139104127639725) (lf 139104127639725)) (lf 3490127))))) (node (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 138549740404776) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717199) (lf 1004396186532397094) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091597) (lf 127554087092280) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624500363) (lf 13087522846) (lf 13624500363) (lf 13624500363)) (node (lf 11363716797751741415444) (lf 105565196386356) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1827015) (lf 6567707499954620760076) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 91263223595046) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224791) (lf 17046683715) (lf 12282224791) (lf 12282224791)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 666610813934665742) (lf 1827023) (lf 1827023)) (node (lf 17114833147) (lf 114361826410544) (lf 17114833147) (lf 17114833147))) (node (node (lf 8412526040113556504708) (lf 8264961087021922041886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 1116998268757901376) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1071938082557001748) (lf 16577781927) (lf 16577781927)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 3288653839) (lf 8855446054063609479208) (lf 3288653839) (lf 3288653839)) (node (lf 62128917192781) (lf 116011631607876) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523751535) (lf 15973220462) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892706439) (lf 92369916166184) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 9150449850652492824628) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 738667308461096972) (lf 15101272265) (lf 15101272265)) (node (lf 112434676543674628493180980) (lf 103365501911082) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671579275) (lf 1008918479804039244) (lf 10671579275) (lf 10671579275)) (node (lf 139650796011678) (lf 131955086458956) (lf 139650796011678) (lf 139650796011678)) (node (lf 942183) (lf 765690005736996878) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 1062947375842525234) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727112241189) (lf 8855301933377975222302) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 9371954905720602493000) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915945) (lf 1098959680723943444) (lf 136904835915945) (lf 136904835915945)) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 4362477609) (lf 8264961094718503436332) (lf 4362477609) (lf 4362477609)) (node (lf 15101206733) (lf 6125057697579801018376) (lf 15101206733) (lf 15101206733)) (node (lf 1144046262788374734) (lf 103365099257892) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114359947870348) (lf 12214362166) (lf 114359947870348) (lf 114359947870348)) (node (lf 9076653868811560468630) (lf 105565330604086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 93467883945996) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 11408965674) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014031999119) (lf 92369580261406) (lf 105014031999119) (lf 105014031999119)) (node (lf 581699) (lf 136354475212896) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 87970862727188) (lf 1876069) (lf 1876069)) (node (lf 140204578889967) (lf 15570108472) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57728185999369) (lf 9298086841542593069086) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 9298276037806919712880) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 130851816718356) (lf 7449976939) (lf 7449976939)) (lf 3227961))) (node (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 1089971177462849698) (lf 1080958476085788716) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 778329) (lf 1044909887320424456) (lf 778329) (lf 778329)) (node (lf 13577312604388730732592) (lf 1062939679261130788) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5704687637) (lf 1597524) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023593) (lf 9298023804341949300790) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389402717) (lf 882808890453426188) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164312) (lf 134151828045866) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400995) (lf 9371720695450234617886) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 9371846814931498893376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 7010510426915794632724) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 7674728344649111994430) (lf 3547567) (lf 3547567))) (node (node (lf 128654337392778) (lf 9150395800859894513704) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306960629901) (lf 116008409235476) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 801734202898137130) (lf 68727060930605) (lf 68727060930605)) (lf 3424585)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 8265006128515753967656) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297806) (lf 14161362986) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590573) (lf 129754989854828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 900827138461597726) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 12080283700) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 8707529812508821061644) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867123) (lf 11140464678) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3825377289) (lf 107215269298240) (lf 3825377289) (lf 3825377289)) (node (lf 8523341879) (lf 139650862661696) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 765699907113009166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816747) (lf 134153036005424) (lf 17114816747) (lf 17114816747))) (node (node (lf 88859811120682653817520134) (lf 113260301500446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135164195684672269221896) (lf 9298167925027583557696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642341) (lf 846774596413046804) (lf 66528037642341) (lf 66528037642341)) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 7449485327) (lf 6715425585324827770924) (lf 7449485327) (lf 7449485327)) (node (lf 132505178595533) (lf 6124949611188743929864) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735143) (lf 7674593222366639472676) (lf 8523735143) (lf 8523735143))) (node (node (lf 9597722761) (lf 13087637548) (lf 9597722761) (lf 9597722761)) (node (lf 93696104703966975552176150) (lf 8265042163909842763828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 9002749775282748817420) (lf 778333) (lf 778333)) (node (lf 139104933028069) (lf 1098971775351783466) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 156136825372692) (lf 123156241842260) (lf 156136825372692) (lf 156136825372692)) (node (lf 1441187619047669808) (lf 13825114190) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 103363622862862) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 1098981675117740082) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31338833174537) (lf 900806792530427934) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 1117004865827668044) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 936852086518841364) (lf 132506789388457) (lf 132506789388457)) (lf 3162419))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446957) (lf 112161729380396) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948553) (lf 90169080578056) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 1062939679261065252) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422773267) (lf 12885426211) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558569) (lf 12214501430) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 855760899175481356) (lf 2056415) (lf 2056415)) (node (lf 16712130803) (lf 1062952877561839658) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140627843072142) (lf 9150341752166807830558) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1062937482922655764) (lf 7047258149) (lf 7047258149)) (node (lf 1148555360443547838) (lf 1062953978281427006) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 128104447402121) (lf 8855446048566051340318) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 116011094310920) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 90170691354660) (lf 16846266603) (lf 16846266603)) (lf 3440961))) (node (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482805) (lf 9371954890327439704108) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 1044938476770623496) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 936852087592583204) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12080816274) (lf 15033983072) (lf 12080816274) (lf 12080816274)) (node (lf 106115557138605) (lf 1116992771199762486) (lf 106115557138605) (lf 106115557138605)) (node (lf 761941) (lf 12617613324) (lf 761941) (lf 761941)) (node (lf 13872496543862660726840) (lf 1062947375842476080) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88255274414891845003001860) (lf 810734799982854174) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 8855355995265201438784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 765693303735009300) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 129755123646526) (lf 3293449) (lf 3293449))) (node (node (lf 59926672416811) (lf 7084369471799921393704) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 14966587440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 936842191719497770) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391821)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 9371810772940340330536) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523156041) (lf 14966816816) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 936856485370658884) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758734477) (lf 107212987596830) (lf 13758734477) (lf 13758734477)) (node (lf 134702859460773) (lf 138550545711156) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901717) (lf 765699906978791436) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867093) (lf 855787294433984550) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028832359645192) (lf 1116999922857476160) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 140200686117047) (lf 123158724870216) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709890961569) (lf 10738581518) (lf 123709890961569) (lf 123709890961569)) (node (lf 1711436586065756268) (lf 12751192112) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1035927981128999074) (lf 136350046027806) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035271) (lf 9372026958916594040896) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 97866467393556) (lf 66527500509225) (lf 66527500509225)) (lf 3473695))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 7449600043) (lf 8855247897879028072492) (lf 7449600043) (lf 7449600043)) (node (lf 14027448521) (lf 639585917098639368) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735783) (lf 765702100364902436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14026924169) (lf 12080930868) (lf 14026924169) (lf 14026924169)) (node (lf 135802505322675) (lf 9298086853637220974644) (lf 135802505322675) (lf 135802505322675)) (node (lf 680011) (lf 91268860657676) (lf 680011) (lf 680011)) (node (lf 1135043461982863588) (lf 7010564482205951082538) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1302559) (lf 1080987068958376032) (lf 1302559) (lf 1302559)) (node (lf 175926222979120) (lf 138552290541646) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990887) (lf 855761998687174670) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 134152364916786) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26940786647049) (lf 9298059819944828796958) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980235) (lf 1008919572671791182) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 8707718968091217477652) (lf 136905372803241) (lf 136905372803241)) (lf 3506485))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 11289920813158069854242) (lf 131952938975276) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1728707) (lf 7010510420318724866056) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 846774597486788644) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 138550679928886) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728667) (lf 7010564465713276665868) (lf 1728667) (lf 1728667)) (node (lf 17114783987) (lf 8707718980185845383210) (lf 17114783987) (lf 17114783987))) (node (node (lf 123708011454623) (lf 6715389548831227346974) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 139654889193596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 6567779561946705330196) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 13154877508) (lf 3162371) (lf 3162371))) (node (node (lf 1044928033423917192) (lf 9298239963929923944478) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 950363984375562252) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 1062939682751217700) (lf 16040943787) (lf 16040943787)) (lf 3547567))) (node (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 104462731952136) (lf 1777875) (lf 1777875)) (node (lf 132507124990160) (lf 8707718976887310499876) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 188435) (lf 16107724912) (lf 188435) (lf 188435)) (node (lf 105565801316524) (lf 9298167919530025418806) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101305037) (lf 104463000387596) (lf 15101305037) (lf 15101305037)) (node (lf 136905708437720) (lf 114354578456624) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 125905692598437) (lf 9297969747952281223198) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503843527) (lf 927847081992372288) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 8707628896098669903892) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 129756331606096) (lf 3326221) (lf 3326221))) (node (node (lf 26941055082509) (lf 9371765736944066543656) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 122606552743972) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 11409817642) (lf 132507057873101) (lf 132507057873101)) (lf 3408207)))) (node (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259883) (lf 9150512894450206359592) (lf 4228259883) (lf 4228259883)) (node (lf 62127843434569) (lf 1062972119552196658) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 13959954512) (lf 1957999) (lf 1957999))) (node (node (lf 5301854223) (lf 11275624488) (lf 5301854223) (lf 5301854223)) (node (lf 1098981675319574692) (lf 7600923348458071916596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794713) (lf 10738565132) (lf 794713) (lf 794713)) (node (lf 68727329300565) (lf 8781713119864653971494) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 253979) (lf 109962102210632) (lf 253979) (lf 253979)) (node (lf 139650863194294) (lf 139651399532616) (lf 139650863194294) (lf 139650863194294)) (node (lf 1013431976714764448) (lf 846767998940528654) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1711436585663037532) (lf 15838576688) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1384489) (lf 7527136360068471586846) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 9298086864632337252424) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 936830091722686484) (lf 136905372803303) (lf 136905372803303)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 7449600015) (lf 7379517379178834346028) (lf 7449600015) (lf 7449600015)) (node (lf 123709085556937) (lf 765699906710355976) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452495) (lf 9002776810074652622884) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027071629) (lf 1080971125033140276) (lf 14027071629) (lf 14027071629)) (node (lf 1107989974220161190) (lf 8855446060660679245876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 614427) (lf 846770197829599244) (lf 614427) (lf 614427)) (node (lf 1135041812513980596) (lf 103365501976618) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960982613777367054) (lf 1135030264486920288) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624304800) (lf 16643981396) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925283) (lf 8781713106670514438158) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902398014) (lf 134153036005432) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112224777) (lf 9371864810638310735902) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1135039055815114836) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 8707800032884510294036) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424567))) (node (node (node (lf 4899020807) (lf 3187075) (lf 4899020807) (lf 4899020807)) (node (lf 133602945179827) (lf 900814489111822380) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400632900) (lf 103363220209672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 103365099323428) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 172051) (lf 13826023502) (lf 172051) (lf 172051)) (node (lf 66524816023605) (lf 7600923349557583544374) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956932425629850) (lf 855760899175546892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577781943) (lf 114360618450986) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 7600833264370896437278) (lf 319523) (lf 319523)) (node (lf 125907571875973) (lf 8265042170506912530496) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 9002749779680795328532) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 15570796648) (lf 3293443) (lf 3293443))) (node (node (lf 94569476931722) (lf 6715425583125804515368) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306960662733) (lf 1004396184921784334) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 91270202916902) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 10403045515) (lf 756694358199435294) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864357) (lf 8264961099116549947444) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777815) (lf 8781289767206029213708) (lf 1777815) (lf 1777815)) (node (lf 16577896691) (lf 134151425392676) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 16912449603) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 109964048269376) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 127552744914956) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 134148203675696) (lf 2056315) (lf 2056315))) (node (node (lf 6641602578041397330052) (lf 7379517371482252951582) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 9298086860234290741312) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 81367618945044) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 134155988795496) (lf 3424537) (lf 3424537))) (node (node (lf 103915460059301) (lf 11274977320) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644899552838074382) (lf 1062965521542905892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307900154029) (lf 129753110380592) (lf 130307900154029) (lf 130307900154029)) (lf 3539279))))) (node (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 139649252048936) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 122606955397162) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091565) (lf 129753110380600) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 864780749256523806) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 109963242962996) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023623) (lf 666609714423037964) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 936839987327270950) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 17047249022) (lf 12282159239) (lf 12282159239)) (node (lf 8523358271) (lf 131954281152576) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 8781316789903305113614) (lf 2089183) (lf 2089183)) (node (lf 16980599027) (lf 127555966140464) (lf 16980599027) (lf 16980599027))) (node (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1135012667535818816) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1098959680723877908) (lf 15503777959) (lf 15503777959)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 7449485351) (lf 9150593959243499175976) (lf 7449485351) (lf 7449485351)) (node (lf 62128917192777) (lf 127557510332520) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 16375873652) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892837519) (lf 1135014319756378152) (lf 13892837519) (lf 13892837519)) (node (lf 31339772796967) (lf 9298023803242437673012) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950553) (lf 846766899294666764) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028083) (lf 855777391849898026) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86871821664394) (lf 1080976073842098252) (lf 86871821664394) (lf 86871821664394)) (node (lf 1581121) (lf 136353133035596) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 846770197963816974) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 1098976173398360114) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31339370061863) (lf 9150449838557864919070) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 9298239987019668127816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 9932570644) (lf 128108608430249) (lf 128108608430249)) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3506545) (lf 4765048839) (lf 4765048839)) (node (lf 7583703081) (lf 9150404810258172526636) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 738665108900970504) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788341966) (lf 855774093315014692) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114359947870344) (lf 13087719478) (lf 114359947870344) (lf 114359947870344)) (node (lf 35737953558581) (lf 109963377180726) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 801717702841729036) (lf 1810635) (lf 1810635)) (node (lf 8523800691) (lf 855787294702420010) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191075032088930599054) (lf 7084306415907579953182) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 138553498501216) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 87970862792724) (lf 7315726437) (lf 7315726437)) (node (lf 140204578824383) (lf 15838576696) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 89464347826477860678582308) (lf 1116979577060229150) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 59928551661581) (lf 9372081028500401651824) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 134150351650836) (lf 7315742763) (lf 7315742763)) (lf 3350935))) (node (node (node (lf 11342520453) (lf 3441021) (lf 11342520453) (lf 11342520453)) (node (lf 8929043885775664726162) (lf 1116987273641623596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729159) (lf 9127264264) (lf 729159) (lf 729159)) (node (lf 132507192107241) (lf 1098968476816965668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5704687637) (lf 15033172003) (lf 5704687637) (lf 5704687637)) (node (lf 8120705081) (lf 9371810780636921724982) (lf 8120705081) (lf 8120705081)) (node (lf 794717) (lf 1044938477039058956) (lf 794717) (lf 794717)) (node (lf 13872496543863466164280) (lf 97860293378096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1466531) (lf 6715425577628246376478) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 7600977398250670227520) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 7231871355800711905300) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 8560172060188781084734) (lf 3178761) (lf 3178761))) (node (node (lf 1417261) (lf 9297969753449839362088) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 122605479002132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 93469226237994) (lf 62129722466349) (lf 62129722466349)) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 846771849111306380) (lf 8855301938875533361192) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092566125265038) (lf 14966669354) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127393965) (lf 130854501482606) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472331) (lf 918823944785068062) (lf 13758472331) (lf 13758472331)) (node (lf 134702322573477) (lf 123157382692916) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 9002677717688710758412) (lf 1777753) (lf 1777753)) (node (lf 66528306159701) (lf 936839987327336486) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1261038683465875464) (lf 1008911880586788928) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 69823216672799) (lf 112163608428616) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 87970460073998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1144052860663513322) (lf 1540144) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 100616656707719) (lf 10603888670) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 9371954901322555981888) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 7010564470111323176980) (lf 66528037642313) (lf 66528037642313)) (lf 3359007))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 4228210727) (lf 98967589650476) (lf 4228210727) (lf 4228210727)) (node (lf 14027448525) (lf 630578717843881992) (lf 14027448525) (lf 14027448525)) (node (lf 8523735119) (lf 8560036937906308562980) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805698701) (lf 819754091852234787) (lf 10805698701) (lf 10805698701)) (node (lf 93696104730989123407757334) (lf 8265060178308352278580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 90169349013516) (lf 761931) (lf 761931)) (node (lf 139104933028021) (lf 11408900138) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 156136825372684) (lf 123158389325908) (lf 156136825372684) (lf 156136825372684)) (node (lf 175926223028280) (lf 123159127523406) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 9529851918) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703804) (lf 12617924658) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57728185999399) (lf 8265042151815214858270) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 1144026463994544204) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 1044938477575929876) (lf 136904835899593) (lf 136904835899593)) (lf 3227955))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 113261241024556) (lf 62126769446953) (lf 62126769446953)) (node (lf 16175079633) (lf 747672308155727880) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946225) (lf 1098968476816900132) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 82814444134824463330082835) (lf 12886237248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543159) (lf 123157516910646) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 1062926485121531916) (lf 1826971) (lf 1826971)) (node (lf 17114800375) (lf 1071960076816597034) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140077751713934) (lf 9297915704756752678942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 139654083887216) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 10738630676) (lf 7852630117) (lf 7852630117)) (node (lf 1148555359906676926) (lf 12752224318) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 128104447385737) (lf 9150593953745941037086) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939107644646129676) (lf 950349690724188172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 103365100175396) (lf 15906726059) (lf 15906726059)) (lf 3473729))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 31339638579237) (lf 9150666019036560490540) (lf 31339638579237) (lf 31339638579237)) (node (lf 581655) (lf 12617580552) (lf 581655) (lf 581655)) (node (lf 1085498367919587536) (lf 1062952877159186468) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 98966046916740) (lf 16107044899) (lf 98966046916740) (lf 98966046916740)) (node (lf 139101174472885) (lf 1135007169977679926) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389369933) (lf 7231979437793722482700) (lf 8389369933) (lf 8389369933)) (node (lf 13872496542763149099064) (lf 11945787440) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88255274414894044026257412) (lf 8264952079822667284510) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893181639) (lf 9150503900445091135552) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 6567806583544469602324) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 114362363281476) (lf 3195149) (lf 3195149))) (node (node (lf 24741897609229) (lf 819747496795750440) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1310803) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630434348) (lf 1044928582776586282) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3457357)))) (node (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 8265042157312772997160) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 130856849883184) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 13154648132) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828891447050372) (lf 1008895937332641822) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460757) (lf 139650057355316) (lf 134702859460757) (lf 134702859460757)) (node (lf 729173) (lf 87970325856268) (lf 729173) (lf 729173)) (node (lf 68727597867061) (lf 882808892198256678) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1261056277933637640) (lf 1135012670153392192) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 140200686117023) (lf 131954818023496) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622460577) (lf 90169483231246) (lf 123709622460577) (lf 123709622460577)) (node (lf 1711436586065756252) (lf 13153894448) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1035920284480454790) (lf 138549069316126) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147913) (lf 9298276011418640646208) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 103364025581588) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 7449436175) (lf 9150395803058917769260) (lf 7449436175) (lf 7449436175)) (node (lf 132506252353743) (lf 639585917635510280) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 846770199440212004) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14027071631) (lf 13087703092) (lf 14027071631) (lf 14027071631)) (node (lf 105015642742935) (lf 1008905279020630068) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007699) (lf 765688905688498188) (lf 1007699) (lf 1007699)) (node (lf 9298276040563618513076) (lf 8707664936990316838954) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960965571011592206) (lf 1117015865977405536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691421857) (lf 139651802185806) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892547) (lf 9529917454) (lf 1892547) (lf 1892547)) (node (lf 1139544861982818492) (lf 107764756545592) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 57727649128485) (lf 8265060166213724373022) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772278987) (lf 9372081009808703979598) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 104463537258516) (lf 132506789159081) (lf 132506789159081)) (lf 3522869))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 136350985551916) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990867) (lf 8560036922513145774088) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 8707664933691781955620) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013756563) (lf 13691543628) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 139650191573046) (lf 8120639543) (lf 8120639543)) (node (lf 2056395) (lf 8707664920497642422284) (lf 2056395) (lf 2056395)) (node (lf 16577880247) (lf 9002866885365735079978) (lf 16577880247) (lf 16577880247))) (node (node (lf 15101075617) (lf 94568603549726) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 7527172407557188288576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 738671706507608084) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 1044949475376562256) (lf 3227907) (lf 3227907))) (node (node (lf 127554691580040) (lf 9298275992726942973982) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886871693) (lf 1004407179904008204) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 1098968479770247204) (lf 16846250155) (lf 16846250155)) (lf 3195205))) (node (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412517) (lf 7084369478396991160372) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827033) (lf 114358336749576) (lf 1827033) (lf 1827033)) (node (lf 132507124957392) (lf 104464611000356) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 253975) (lf 16644595832) (lf 253975) (lf 253975)) (node (lf 138551351550132) (lf 9371954895824997842998) (lf 138551351550132) (lf 138551351550132)) (node (lf 16980386013) (lf 107761535320076) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 127550328602672) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99517145063557) (lf 9371756724247253647390) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893165191) (lf 8265069192104676802624) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 9002776801278559600660) (lf 16040927463) (lf 16040927463)) (node (lf 3391763) (lf 130855843250256) (lf 3391763) (lf 3391763))) (node (node (lf 59926672416805) (lf 105564391079976) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 122608164306980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 10737877040) (lf 132507057873069) (lf 132507057873069)) (lf 3440975)))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 3288686607) (lf 1008898681950863400) (lf 3288686607) (lf 3288686607)) (node (lf 62128917192783) (lf 129757338239032) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929871) (lf 1062977066146562152) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671480971) (lf 13087604776) (lf 10671480971) (lf 10671480971)) (node (lf 1098981675319574676) (lf 864790090139303988) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120901705) (lf 6272631652368769122316) (lf 8120901705) (lf 8120901705)) (node (lf 68727329169461) (lf 129753513033766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221203) (lf 1008916280780783688) (lf 221203) (lf 221203)) (node (lf 1144019871287656606) (lf 113263388508236) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714698912) (lf 7010510423617259749390) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067245805) (lf 15972810800) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 26940786663461) (lf 7600923336363444011038) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668971721) (lf 1008916274136907848) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 1044916484390191124) (lf 132506789404873) (lf 132506789404873)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 3288703017) (lf 7527091331768779194412) (lf 3288703017) (lf 3288703017)) (node (lf 132505178579145) (lf 87970057486344) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017742) (lf 93469494558756) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14027071625) (lf 1116991674574110772) (lf 14027071625) (lf 14027071625)) (node (lf 1107989974220161174) (lf 9150593965840568942644) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007643) (lf 7010528436916257636364) (lf 1007643) (lf 1007643)) (node (lf 1135043461982748852) (lf 855777391849963562) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 86441664369572064459407374) (lf 1144037463741677664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953567392) (lf 16912449620) (lf 12953567392) (lf 12953567392)) (node (lf 1990851) (lf 738678309751390228) (lf 1990851) (lf 1990851)) (node (lf 14093884496544365527102) (lf 1540152) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31339370061833) (lf 927828390294700062) (lf 31339370061833) (lf 31339370061833)) (node (lf 42336231399437) (lf 1144050653250650196) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 114359142055956) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506487))) (node (node (node (lf 4899282953) (lf 3219847) (lf 4899282953) (lf 4899282953)) (node (lf 133602810945683) (lf 9150503889449974857772) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762089264516544363790356) (lf 1044909887320358920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992432) (lf 855774093315080228) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 172037) (lf 688163) (lf 172037) (lf 172037)) (node (lf 3825639465) (lf 864791189650931766) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 1062926485121597452) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 127554758180906) (lf 2039929) (lf 2039929))) (node (node (lf 417827) (lf 774706002963824670) (lf 417827) (lf 417827)) (node (lf 1026932878649893058) (lf 8855337980866691924032) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241445) (lf 90169885884436) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 15839232108) (lf 3326211) (lf 3326211))) (node (node (lf 128654404575394) (lf 98967321215016) (lf 128654404575394) (lf 128654404575394)) (node (lf 130306155323533) (lf 122605076348942) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930667) (lf 1071947981517602854) (lf 68727060930667) (lf 68727060930667)) (lf 3293511))) (node (node (node (lf 11476787339) (lf 774708756708950046) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 9150404814656219037748) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728711) (lf 6051198665889813790732) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 765703199876530214) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546515) (lf 16913031292) (lf 10671546515) (lf 10671546515)) (node (lf 4362592311) (lf 112163071557696) (lf 4362592311) (lf 4362592311)) (node (lf 1040479) (lf 129751768203276) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 458800) (lf 8523849851) (lf 8523849851))) (node (node (lf 8412526040113757855906) (lf 7527091324072197799966) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 9371873836529263165504) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 103364025516052) (lf 16577847527) (lf 16577847527)) (node (lf 3490073) (lf 134156257230956) (lf 3490073) (lf 3490073))) (node (node (lf 95119232770189) (lf 123156577386536) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967755) (lf 1062972118612672548) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091621) (lf 130852622024752) (lf 139104396091621) (lf 139104396091621)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p31937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc384872ca1cf157c0bf416b8a120c4c84b816b02460072868c6ff21a23e1a872c4e720f1438e83c80f7105204e43ccc7d50f31438627a84450a35437e26d8730a1bb215c3de50db89ce127483c811321b3208486bc8570ef943562f18f7ea1a71b443668542a1a33e5c83e5035a06a04e2867c86510c61c62866c6ff20e942ce18390b2a0eb0c0c83a907ea06340c443650b389fe139c85950cb8c721022864c507062e052426d874ca13342643c750c78e1a1c2c2a150c5806a430e07490c18026025a845c4570e161a223cbc79721160cc285fc2371e1542f6053840aa177021c06050b9904e209285bc4f92033172c3339018a16b035413150b3893a423c28850b1825a42be3c2877aa15b047407b902b02713e767ce8112a15713dc39850478b52411a426c5770ab22132854c61d0cc5429e7978e7304de3cfa852c2491e1d428e35486b10a8542861248332a13b1b3c28386a70d5a1c1484e509f81c6413e228904ea13b1d2c84dc6310c6a150a82ac4ff20a94266437881ca12f14241899095820a052282ac511103a21bc3c7886d20a9415e2799056a127049404f8146a1130b6c844505b892e114482d47c18faa1f02848cf8b211f0cbc846c8252117209c3e8508988a2125c07b80e502261de43bd886f10ca1e3c400813909661182843c4a90b661be2842c81d210721bc436508189f21814399507f89fe1b2c181873ca0fb13fc365830f0e79415e1849056a0f716cc33b5079893a144283bc73d20eb21b443790738f920cba838c6250e7d41462819050a0df0924198506d86de0ea2835cfab0e2d41a64328862a0cf219c4018460a0cb201c41388690e2d418e1c887e3900221943f150618e2e3eac7c5480390ae200a82fc4ed08a212442308fb71f15417627f86ff205a1cf4431886510e1416e230811320b32004432877aa0af13fc37f902d10c621943c8887120ab04e4238873ca0a720044328790a0a3129c81f504f88c2413640188570f0e04b2825c5770e95412638b85111f573eac43150478d9e141c2ce85430e1a18c43a550458d4e1ab42a15043904e1e5a820c6d30de91e164328784a07f13dc28e503d89161bd281dc6e9207320944138858a06f0c042569035865e40ce3c7903190de1f22817c5070d9e1d32816c6ff0e2d40ae09690298f1e21bc3c1416b824a0522015c02b02d5409e17384a3022d161e03c8fdc8b0b161c2c2848ca04b175432050238db61d32810c035012d407e42c901d904e1dfa80dc5590b7940662ac861483c7059403c820303c53fc62e78079040a078a3cdcff10f353ff62be8ffca02f020c26e5015895212321f8c5830baa0fc40cd50138b9e077a148c1670521145e23c847b0a2d40462bb8640852303541488fdea01f1b4c806c4a90b721bda805c07f03c11f7640d87dca013025c803c3d707ca1372802c5790a850dce1b9801c86af0d0c22d8356a007059c29985390336003c135500182ce0034009819b0a6a09aa7ddc55b0b7d213633385be8bd7171c2a985ea8ec300f47dd46fb8ec22132379c6f308f61bea419c84f10653ffe2e586129ffb01440cd476f90be1dba3aac75500013fee2eb84dc9ff31cac3918f8286cf0d1c1f18366906f058401d829303091eb642e87ac8ecb1d943c047378a4e20dc42e882a8e5f1cbc26487369fef0d1c1b3484b80aa123241fc5770b7d1f6e3ed883f10953fd60b08037040e05f27f9c051032d3fc642f87a6905b0584416461b82c2186a41ec76110791e8642e87a09fdf058401f856b03050d662a78343004e0f1c1ac869f0be13fb608382c29fd705842b48681030a001c13347b18b9e07823adc75b0f613fa60b082870c353f9e1a3803f0ad60d8a7f2c347007e15ac1b243f1801a07821f5c3f1098e0faa3b9c81b0ee51f6642787d89fc7058401f856b03011e76427879c9fc3176404281e29fbf1a04134482d8ad21a04134800703091d663ac882d0a4d3f762ea81e08c37098c13280070a5a061230bc6170a56186a7edc86f0f1d3f66340828f0d753dee7bd86e31e913f5e2a186370c293f5603f85cf03c93f4e2c185cb0c913f4636186ed1f9f0ccc7e6c85510ae1f3228bc5030a2e1d2c26b84088fcf21143f34fcb8a061294225851a9f930044001856706c9312e0d5819f18953ea628184a70a390e6e2828fa887270e6c1c9848c9f8f17543214fc58bae07827e1cfb90c7d3f067c9814f1f7f049400e4fbd86e20dcc0cd43ab875611e41d24fbb868e159c1b34fb98ba6174426e4fb7903e166e43288008b33166c29185989f6b13b422f8fb382563ec640188570f0d3ebe273812b0a1e3eb63c28fab90ca207a3fdc3af07951d8e3b187fa9f4f129428184311f4e131c28c44298a0a0dbc1d8842908153ea61b7840e9f4f0dbc2818431081510f6281843d09ea14627d2c3b107cd3e8e34382689f43313c62d81af18bd191e2ea81e48c8b191c29986449f3f045c7cec78f10de1de27cdc6db06413e6639e8f978f2e209c43b4f958106078a7c9c0ff0246053a7c8c55b0b7517e62fc860b0a8512b6280811d09593e3e2fd860d0a853e3625182d70dd112b61808f8688cb114423284ad08c13e2e27d849109c214427c4cf8915c60b245524f8985b60b3c53f4f8781fa04e27c2c49d0a193e0e03b807b09b914f629e852b007606127c0c15b02d5) (ReplayFast.packedGroup 6 0xe2a3bec4fb20f22094410882710ae21643be8fa0a1cb13ec872517789461a54893911b0dd5452e04f80a30039449e25184f3224d3e8625182e900be16548da478f90de1e3c865486389e6460a288c4fb0a21201e08e90ca895b0c447cc43a58d861bfc279869710c61c5a16cc8071f420b642538a5285b30b6425687051f4240bc28382fd100e29244ed8a55049e0b8c52983a509ee146419587cd10ae1df48a54fa185b229247d089daa20b140407b81389f430b8c52b8a550b22093c25183350f9a215c42a877d0dda11c48828a50900f12b438282d91492276c403902f05fa0b8c7d0515d81c629927d0c4fb14aa093c7d050e7884e198a455c16121cd201e40382e514ad201e27d8a5714aa43fc1279162895b0b6452489db100e12b452489db05b222aa8adc4a100be3e7a455c8ab14aa294c12782e30a0613dc28c83350f9a215c3be83a52297043c02f844b149522ae27d8a5b05c6452a403c2e314ae295452d824f0b22201a400c7090e0e150a1c6c42f07cd0b664ed8a4905b20e34256c4a9094e12b452947e590ae1f923f4d1770de51e3686c810e8eff17fc8ad42d98efe0e3452489db0b66467c17a8a2f05b23cfa3c0c77d10ae1f34197477f9492276c8d584ad89f6292c171805f21ca208442b877d021e0e960718a50871b29244ed915d074a0e3425284ad14a50e364ed8a4922ba0e94382847b08ee1d2c24782e30c7222ac52588ad14a2293c02f877f01c60dac526810f082a0d3c3c0838d0faa1fa23bfc70509f246ba1d2c48f08f21dfc25283a488bf1f543c643a585c6295c52d8a5314a21b0c273845101c63e2c40f8825104221944138857100221643be845f0dda043c1a6858b00b211341d2477f85c6123c52b8a5b14961b0c02f85950dda294442c80e3104e1dfc087515d9492276c8cd91b314a646c4256ca570e0a12b4811915ca36346cc52984fb05c646c452b51b789ee43ea8dad189022d456e2f98542895b13ec38290ff103a21bc3c782e50a0e255c2568a3b0db6456c3a6515d89f60b9487f8825104e1f448ae8a3aa36713dc88851b1a1fe209441387d1229e296a8d7c60521021cb417a91ad8d561acc84d519b93b629248cd91ab94a6463e28184f7231d21b6376885110de13fc436873ca353140c81f519ba3521c148cd8a4a859b0b348ae519b8932141c27d8a5705ca43fc2ca881d104a21bc413878f10b21bb48cd86c108e228ec3a6902305fa255c08e8138a35346a452547af909e1eba8d4c49909f6295c52d82e521fe165436191a7a0721bb28d2c6050e5d468e36991a18d5e1bd2838c4ff20e1415682a846b08d23e628cfc6af0de543ee281815321f5467628386390e961d3c36d831aa17b14241b784352179466e16a91998d8a1bb2811c5090632408a8cbc5090c72029c3a5848721e54656049801ca327114422f51918a06463e2278518a31b13b48c5c0e320b5448e2809122a31311c437647bd8f26215c3de9148a16f42dc397504f89da413a8c3c1610539461637c857b0919460e073904ea3031b3c37a517f869e0e2a8bec0e70259440e14e9103053d1d76000881b0eb945ee273811d21c714048714fdd82ca3f728bcc0f7022545de333872ea2b70bf48ad4f878a020c3c7c3517588a2036c230510380760602865c50122053f461b790ca900f128c1838fd08fe7209c40347b190de1fca08cc1650f61043e08c846b021d45ce1869148a2e3420c420516f8de2422c823516d897e12c4096516b822645a686b87cca2cf11ac23482aea2cb114424a80e70d3613b42305163905245863e98334a2bf0c0c197515d848a0bfc195515b848a451a8acc66310872114421503d88fa40f28abc4f90c0a1cb28aac4dd0e5a43a430283baa2a703ec86d515189f21cb28a3c4fb228d453e12283070665453608d812ca29709141838fa0a227125c8824fa1a22643920e2ce89038a3e828a2c2e5228945260c482ae873710cc1cd5147a22643fa8a2c2450665450e07d82ad0362045a8a0c4f90e6944fe071812ca27b03dc18290358a0240d289dc6c30dfe0c1c83b48638dd20af615e8862a27341a43e5513789e6038487690af02253e6627f8f98a26b446c374507789fe41da893c45101c6449a899c697209140ee24d8f8b0d3640ea842c4fb09ca1bfc842511d89d64472898c0e709da1a6c82742bd90ca214a15dc2bb09160af2897c78b104e21a288ec6ff0d86114424a8695223944b627680e301ee416a7cccf99027144ae36d91098a0e4422894c451224f1a54230512589e6128c34a909ea24704e4819d033066544868188330a12b132c2619094a23f140c87d511d88c220044038865104e214c43888690dca1cec3268712a237166c429505d8d864172824c4fb0936139482447b990de1ee288cc8530dd1445e8418850901721bc4058472a22b1b5436c8542a2274234199507d897e41f2888c5030892129428c47d38faa1f4a887c8750ff321143fc510d8c0a111c1f6510b81c61a5482d51098e0a1d32883c2ff065d44160718112a1a3140418790d0a2070c2c7c3510185de0d0287fc49b09ce144287ec6230cb9421639e90850a2143ee227851ea1f3127c2c786eca1ef13fc18890708a1b1264213850ca1eb029c21450f38876103a878c4f508861462877c5a921d2150a876c0e1025943ae2378110a1d3)) (q (ReplayFast.packedGroup 6 0x43ae2da86f287230e441c7845b21d549be27580e50d3e1182936c1050db60c6415f526b89ae0fba934c08707dd499e36d83190ea5499634586f4a4c71fe43ca51758d1645d2930c6ff0e75497e170811324bb11c4374525b89ae0fb41f3803906c9496627b8518a4af41640875255a2ca1a6c89a52538dae0974344525189761cea83ecfdb210641f47c3524f897a0f3a1d2c4a305c20e92926c6ff24971b0c39d501fa47a407c8cc5249802603a2923c3910fc71f8c22e4fdd80fe3f72922d23d203e3e32921c6c30e7949063178740880b3ee420283baa3330b5c8cc523f86de102a91ec0fb05ae045a91dc36b07ed48e603a8096a027041c8095237a08604f291ac4a70a313ece27980e31f66449a919c31122f548c607b811d026d48be27086951f163ede7db845ca45b139c288811d245720747ed8136a4531cec2388110a44f166c40f8510a44b443c1fa43c9869e464c1e492238fde2012910d1930b36487e40f850e904b13a41a78825232548761fa865d0ec71d8c423521b81fe007290cc6c3242f1bfc39e5215a2da1c5a8cec4a90b720e9e8ce83a6a427219c38b521180b20442907c36b07f51afe27b851e8d731afc29686b8a233125c34a84eb08c2416c2cd847122313e0625385208f373e043cd8250a41b143c7db8460a41703fc06c520990161ffa903c5830335481617e814ea4071c143a750ff89e2038c889834f21fd48063ae8810a3ff4414821887723fb18943a051fb8dc211ca8fcc6db0e9947de2528518a3eb19341fa5189a1ae20342519189222547ce25180e3224e416408851f18166019c42a4fed831e3fb28f7c079012d47ae8f586e4895b1b0c37f84aca3db00fc2b58184a3d711b41c551e98c72479e382874aa3cb0ebc1fa51e3851a072c16051e18f0a20aa8efc4e723b5467624386f6a307121c37c51738eae022a8afc3b10815450e312830d0e8143fe82c919287a70f4c26e50f389ea1462877c62307e943b637f90f6a1b715741af50ad82f205dc7fb509f85fa40ba3abc7570ee142267d78676a0c31b4c37b4f8585a63e12809c10100393f5e20c85e31fa30f241fa87b10fd53f0616991429f6b16748774faf8b963f5a625d197233921be276918282d704140b5486589ca418242fc4fb21b5217628090ac90af13b484f48558a123f02427c4511f69211627d8fae90731b2c8b948318a024222417c2d122bd20ae27990ec904f10cc7e845578a0a43ca015c5570055206e279902c903313ec87f481782ca404a1f8c16507e11f560d48c4a8277140409d451389f6144a12bc15f04ad09560af825484b3057c12c435586860d52231c45108c505be0ad816e87ef13f41fb446188a2118222ec45108b91cf627f873c827f140409f41378a0204da09ec50102791cfe27f873e8e7713fc39d474389fe1d0a1fec4fd07f90fee27e83fa87eb13f41fa43f989fa0fe20b6c15b02d91ede3ea87b68eef209c3bb478b904e1e2a3abc84f0ead1dae427876a8f8b213c3e247d790be1f5a40ac85f10711fbe42287ee8fbf215c3ef47a390ae1e8a406c85710a91f8643287e0819f219406747ed90ca1fb23e3c86f10191d7e3e3875e86db206c1b6476d90361db2409c85d10251d5642e87548a4f20bc29348139056149a408c8310a4d130640c84c0901f205c260480d902613023f0c815098111ce40884728fbf20342394777901e11ca1b6c7df06d91d7e3f0836c819f1ddc06740018ebe00023abc757000106360ae818c8a1b13ec28651dd81fa04e62808138a3b71274287c4fb0a1d47660ef853903ba475e00982688e8313fc3a04f8d8d8a3e32825c5072095438628190e0a3ab055c88f50b582ce42d281fc507207d3ff60b18ffca01705948054ff382c63fca2c3c1650b0d3f560b28fd49fb315a47ec4fdf82ce3f7a416c28f10593fae1478fea9f7b058c7de51d38b063f1a7e2c1651f893e8e0b38fa28c8f0594323418582c206120c1c16103050d7e1a3835e86cb0d1c1b2468988ae1a227cac1651f29036622c80d882ff05840bf418182c206020bec16102f906660b181988337058c0cd41dd82ca077228fc5030a3d1476281851c8a37140c28d45198a0614620cbc163032d06560b181948327058c0c943bb86960eea1b0c34706c10d8e1a383628817141420545218a0614821bcc34906f107960b281e483bf05940ef41e182ca0782206c505081910262828408881f141420744118a0a10423a9c5070ea51d2e283874a8e9f141c3a7426982ce09a2135c16704d5099e0b3826684c7059c131426582ce09920a6c5090299051e2848146829314240a4414b8a12052a3a6c5070e991d462838750a05f1c1481751d1862a44aa845c6d521153fc60b28ff09fc305947f0443d894a10f27c9c5091f25473e2c586f2a39b1c343858635208e428c379414f8a12053a8e5c2fd22093e1607d849d09f6045c86c8f84a3930ec41f651c7895247162d986f0a3870c6484a51c180b204528dfc0fb055d412e36c904aa37b1c1481151bb8be644528dcc5790b8146d61869084a36309fc1408e5ca127142484951af85a603ec82d50678d3e419a8a9c4fb05a6454a431c69f10c546ae08e90d08fe321a441387f0a0cf11442799066a3371fcc43450f18d161bca83cc50321e1419e38b80e720cd3e8636786f50df21aa482348258fc6) (ReplayFast.packedGroup 6 0x3a840fb8e329aab394c6c98e5904fe35526c9c27d04f6364a729cf271b160a047295131892a44c29f3c0a70c854f962b2817ea7c700d407753e18012002c88a52a189e2022409841338b064a82094c129096604ca9efc49b0a214f761fc84af0a1d4f6e03380c8a7b31d3c3a886d9218d4f5e271850ea7ab0c5c8a553d389c6109428753d1906a165a9e7c679080219c29e6c16302c207529e5c52b0c854f263459038a78f066c36c85830ea54bee97d851082bf0bf48bd415d82ba057c156534fa69e207a9e2c4a302254f0e25d83f4a7833e3c39953bf84ca1a1c342874ca77b11342db83a8a22f1bfc37491170e753e4e7c98103029e215426c83770815040e244810308164eee1dc801ca773103c206848909b2053a9dbc1e10baa173c33a4ddf844a377a9d2c5330b754896317836b075e48943a1514ba74a452a7fdc1e11fc23fea8a5d14b1f7f4e940a6814b02063efa9dad1150ea14ece033806300394d3601b934ca5074a0c88953b1893a14423c7c11d0f1e3e2a9d7c4d707cd4eb603f8646a5d70f9c26b9156a3bb4bac8ee50399f1a40e487253ab86ee029420553a98a721aea9b4c06b26d14e9e3659084a74b048c07f8148a7471a7c82f522789c2489a9d0c01d2417048c905521b81c2486a9cfc01303c14e7624884e70f223f6c3c2859b103a04ac8c983c30a1d4e6e2cb806127331db441a5397824613729cac0fb10bd4e4e20b9391875e0fe29c7c211271b08649c5c07903c94e2625180f701c2044c3bd859b270f45945665255892a49529c2c6070e654e0e3118740a43713b482d51f58206486a877c423075e0dac87743c988460ebc8fa83c8a6df13d49b74a7f95f21a7c53f538181c6125c08e8f9ca6ff10e428f5273a4e61474864c47b08fa4322962d2c50dd949ce26584c9062e49cc9bec3170e994cf627a933ca2ef1b148bb537b889601ac25283a8a6f312942258520a6ef1a54713537581c6353a9b9c58f1c41462e27680fb23154dc608e9104a6df111428f536d869e385a904c36b24114c0e0729302a0cb14e430a43d189d20d3c1e84f9d81fa3e748ee47b5a0ca1182141c4610f6a0a0a9b5c5e90e314da62db9367889a0eaa9b2c47d0a394d8e3038218a6c34d849b293631d494d960f481f519794d8e0f78ccaa6c3391471b81eb194d4d7e29a86baa6bb00ec9adc56903094d661888978a6af0c2c186899886fb11441be87ff1012166c405876510a604541c086ea88cb181c108446381ee3e74882437d88a211942319357022a1de43b2880b10b60df29abc37f070e202c42886ea873f12c42884395873e0e5424653558af615e4246535389c211829a8c49d17714d3e3f683cca44713a41e6922308c14c4e2ad9312a69b15941058184a69714242838324a69303ec0895347869e464a9a2d19b20594d0e36186c515ed4d0600281e0a60713ac98147fb869e1fea99fc4370a3d1f063e088788f6b1fcc3da533d8886147a99dc36f08660ea299cd2f707414cde070885ea66b1acc39752fd81c24bf292dd1b309ee110c302925b21013e963028fa4a6671e140975331a1ae444a997c6d3210d4cb62ce86f2a1334264977532b89f218141f340f181c6369a076c0f1000e03b2994c2ef145d4c9e071885ea64b12a42d983a0a60703ec34f9302a39b1b3c3a691cd0ea14c8e2be819aa397472c19d5321888e030a98fc6c3263b0c448ff530d9492055c986531b894e410298cc49307914c5e07082e110bd4c5607082c910bd4c4e2ac872ea61f038c98753118dfe419a986d30d149205444ab478f8f1e2072987c2d722314c365288a5326170474984c0e309da439440f878502594c1e7d690e4a60b04748658fdb103a4392981c2c920b54c062638518a0770b8481d52ff85de0cea97ec2c902254bee83e881ca5f310b420652f780663fda97ac34b09b94bce04e813686fb0df437552f185fa0cea977c4e10a1d4bb631c8408a5d742647c551b58d9646d2974c58b0cc54b9e2bb90c6a5cb1d343a891810df21c3438585770ab6150a971d0c70e954b8601b8184a5bf1b0c37452dd8ac2172c2a152db90221f741aa52d98b721be296bc82121ae20743dc80fb0226045c06d8059053e075c129818705594b560da8efea5a73c5c22d8d88a5a318f431d8542a58f1d2c3a6861d05fa4b1c1fd4f87823a3e1a967c11d02714b361bc848ca597039c6d943d188ba488c1e847fb89d21fec911845ca593117488dd11b0dc94b1e3fe879902754b163bb8858a587159c1af52c1a56a4afe7d68510a57b216495dd0b90a214ae61b78408a42b1e148349214a56f12ec1e652b5823a04b2959c6390e9546ee2ff91baa5630ebc3e352af8c0a4ab62238678a55716d48cf52a986d64792953c5b50df14a96270849108420d3c9105227a44e1182951c3650ac60fb2950c051033549ae93587349f4b10b47d2529f8d9e1be294ec383070e31da94dd0990a1d1cde39b85f0a5331c1494bc6cf0e954a563659216a52716c42a152918ad63fda947c7f910454a3620b91e4a5170bf4944c61d0ea54a1e2e58614a50b12942248520a50743648ef528181f60b5c889527f8632052293ec7f910ea1d0293dc5770c85418e1a784e920c6464a89ad13508c149e68cd8712a4ef13fc07d86cb0eee21dc39d527587ea443c39d527389160522938c433247d))) (q (q (ReplayFast.packedGroup 6 0x49162519244a03f128c80f50638926418a412c49310491bae25186ea98170c0c605535985da0cea8a1c6cb22854836270920ca6a309fca1252b589464d4291ed3590e724d5a917c491245d466625191988ebf128c91e445389ce4ad2067c453019d0d161a2875e86db0d141b65057823a415aa49c2ef2911406e2bb901aa83f014ca0f53ff80f24ffaa48c07f03b949fe2539180a4df041493f4827892e49ba0adc507104d00ae0ad802aa23b13fc88e522189221384910527382aa49ca9aec29926b9523e27b9234a21713cc885548d8c464f0c39f52c181ce4b029ddc40f081a0ddc9dd46658a1a109c41188430cc91b6636c86d5218e426c3a7440588360dac1fa408189ba02042024fd1875e3f427ebc3af09de3f5a375c6c505ae1baaa45c863097e419a960c4e109224b021fbc3af07ed3cde79c8cdb078e3cdaa44c6af0e5d521e0cb82c08f6b1a7c3da548590e241a43895479869614ec1a48537087251e2a41c347069613d422283e6a9030d1c1a485370a5e129422583a1074601ac2de547f85da0d02a3ec2fd067d466e8cd8714a8f71bfc47f54798c821022a3bcd551b4a09bc6ae54758c8210429f0c09900b203023eac4db0e6506f69f08934834706f40d187d51c5e06d462b547388e204e2a38c2f1068151be0058017012e4cae223932aa8db51ac76081f71d4551ae0f481f11df14cae1a3834b26554d3e2718417075e4d3c97754678876519aa34ccc919be07b465d546786960d2497654658c0e0bcc39741a3837a317c72581a31d114c961a383492649426684c8138a8c70414161546182e20762a2fc2e7278951760b8829ca0771b0c81d43b981420ee420545cda83618442e6874aa5cb1e14834916d0e350f261b584f109420d3c0719193104a1ffc3d883c8a4f313ac93c8460a52718742c58670a48316949494857892e215a82ac5770ba2150a38ec4a70d9e4b9238ac71509621c7260bc5e50cc1301e08e905497bf1e6443c92408b2f12c425f90e2846f165c6038c17046e2f7a5fbcc1517ee30221b3c0390ac60d9aa2dd35715ad5166282850928af000c00280aaa0630ccc8188740a8ab05940f0853b00392fde0f48bf6a717002404b4beb806e4e2a5f4cbeb17d12fb603c81dc97d72fb40f48beaa8a7157c01b8180a8a3304c0fc8c1ea89f15f40ca544d8cf609625edcc1b17b607ac607544b8abe073ca24c031030106660e68198a88f1db43cf54458a661852a21c3af0dfe50223d7c7af04a951061699380a87f26841a7899a833315f40268198a87b2e6c3178b7ca877160c0ca543980a2064aa1bc311161950b62be942c97bb01340cb459797ba165aa1ac04d286715f40cb5431817e19daa17d17b12a150b60cb80110a85415637f905498170c3c4c34c058c9219c20c6c04303192f8635787348b2f302c10f8be08adf15bc2cb4bdd8a0a14241108227045a30145ee805100ea02aaa15c11d09ce04aaa14c6f90dea167485152ef89224bbaa13c5831fe5509613d8e7086c73f9c1b1803303b10e661cc8fe6a84718bc39f43f786d6106c1fb54218c4e107c1fc541f89161d2c3a68583056e066a133c68104cd507613d82711c813c96792827b04e2395a792ce6504ea3c92a0dc5cb0c2150666a78dd904f6382aa0bc63706ea1022a0ac39d0aba00cc1b243a789520e9a1e8c49307a1504e2ac85610de1504624c841b0a1d503e24c8512a81b10ec339540b820a0c4c0a8814ca813107c31194070e7611a4236850f251e0fd2a03c87510ee1fe485c83f508ce143a93ec62321de1b2c93e4e45999639140fd8f08a71b4e340ef54058b621bdaa01c5cf0aca080430a5401881202ac06153ff83fe00dc04b4f9d85ae3e729fec0b9017e0fa2627c0e322a5311e0f2820e988b210c41141bd837a06dc0d581c3188906f662381bd034a313a729d3fd1e1d311e7298c46a7fb39cc0fa8ceca7f700bc03653f9854603541354e37a7f238dc65e81f1194d38de0f98e36a7f333a473781ef1d994fd6002801301d54fce001800f01d5406e333901aa7d7005c0058096a7c324dc2c7891ea77f049c26e538b8aca06029c4c5d527154836248920ca133124484c53338ad205fa75fc69b27d539fe98985bc9c6f07ec71b4cdd867640bc17793f319ba2a4a72fd3330f2133769c482c927e64e2419f82f1205e295c66e8ef302a20c2c4ca4cdda2121c143a782ef05e233748e893bf1cfe4e2266ed3f51d7e33740f1c5d503c5337666e81f503f2397c9f08f40a7ef4a6c09b53f3a7120b5c9f9938923a20bbc9df82f10e0a1d3c7a18e7f843a39fa9f0c5cb0aca4f840c24e7f9e4e3ac41548e7f026608a469253f583d207b40f58e5f1e824d3466e53f3a712474417782f105ae4efc382874f1dce3bcc1548e85026634ac1198f271d453bbe7778eff04e609c41378f211b124d7472853ed8f0a04a29c4d3f327da0cfc8e8815112f20b849c453f3a05e4744569521f8f0a487a9f8c16102ca38fa9f7c0e31b114fb68e882ef14e94fae8b280e710121edc1424e799c7a39e40f68e4ea7d3394465781f91cf5469e71181f31be93e567058f6d84de376273bcf9509b933d676c8f1503d207b40f58e771eda4d3467a4f278baa077a72cc2431c01394e0d88e289c67126c2c891a70a21364e6c98e331dda07a472b4e3383da07c47204d939d6e) (ReplayFast.packedGroup 6 0x21628f1c1d723c60742873c58f21cd4a361b5940f103a1ec494647d1a5761f4295ec6c310da1bb425892bc90db1b0c436476386d610743b1502785ce03dc24f85010d8652cc1848f9910a21de488284b70dda409caa48792ab3b494c2fc8734873f420c85c839e858b059c0b182c4ab371f2c3c2916ca23f13dc88f5599a07e11ec88455978b22093c331559585fa44aaac9c70522ad559e07b9566ab2313243a6558f8c1208628a4c3110275432e07e830b22911ef607e830b0f7a432aac6c03501d53ece7d9957116153ece08e80f71f6655c458154db8f624e427d9cfb323e6449c04380590ffe3f6ca6d8136ab1742bc8bc42bd8dfe1b0c15e44ad81ee12b2aaac4c92aa944be279912eab1355c4ac48b04a25f17a4abd912f0e31457e217915eab13047487280f7103a3f6c09b917b04523802ac3c31116c9561616b8e0aab07560c213841b1661560e588841f162d560618a833eaaff1774a3481f303f23a8a7cfc0f71f3e04da78dc06b0b6e3c6c9b450e389ca438a332c2430cc91f9e34a87e6aafb111c064554596365514594439f873e490a951d2a307d11ece6f082251a291bee3d986fb0d49204e4098848aaf713c4044812eaaf3111c1f555779c421b8c7054a718bc629c2abacf83077555ce1268334aae30b9c70547978f2e04e295bc5170c7210dc26384c90812121c3a5486b8f12117c3f7886b256d4aa620a92a8896720742598f98a25313ac89444b3896614428b0c4e50a211d8e331876307f5448e18282492245216e8b0885aa4bb11ac92e556f849a305aab6c32705ee3842ab5c09d07ed55a62268678aacf04741828138aacb093c19a5563889e14823f3c4230fcd558624a869b2ac144f608e82e72279558608e886eaabf0b94719555d860229d2aadc30f158911761a7845c8fcf13a41a7858f0fcd117624a84e908b955662b1835e8fcf127c3f355578e0a555618d874c8eb70dbc21a875aa5931acc3558542a3d71254964517f884645fa196c24106591f9e22e88050b361f9c42991ea9f9f3f3c37455538bb20eeaaa8c58f2331553e2948642aa9b11b48f2554b894a0dbc21883a286e70d241b9554987021f7a53bc2e105ae29da99cc43106de129499c906caa8f158c2ac83a0aa8b0d3c59f55438f9a0cca2f0c5e1240138662f383cc9c2b385486d8e188a2f18e421b933f0a2e1462aa0d09b0e9554fe36d874aaa7b10e49d5553b8b6e19caa9ccb070b1e2bf2a9bc1e91ce554d637f8b0caa671b1416886e8aa6315642dd54ff82e253faa97c2491e2954b634a871680c7018c00e552b86224862a58cfdb210652c2a94c6c509461f243e687b9101a435c1558f8d04f2044aa93c58f0846198aa92c70527094e4620c809d2721018e809818f00c60294a91c37700ad04fe20c809d027e498c9c85521960a0c245a446b78a62150435b411780be045aa8fc6030ad2084a791ce5d1e4609d46cb441183360dd42c18410aa3b160c0eb551b8a5e14dc2dd54758a6e0d2429d834b28e954662ca8aaca26b125489a551786162bdaa8ad0830e814a4601f9290aa2719a43a5551185c20b5c5404e7fa09639faa87c03b0305543601d94deaa1705c415153f9a7f20a72a84c52b0a5a1c3aa83c0d504d1064e0c9819500a61612a82c8512a07420c8a15501810a0792832c52d20c953fe031818f03a153f60b08165041d53ee2f38e22a9f305c410c5129892a44a2a7bc565030553d62e781e494e317a453854f388f611f415f4e1f8cfe1c3a620cc412896387aa78c31523f153be7038c419a9a043462054ed85760b0c0808268a9d753ac10854bd83a652f40ec54eb8a564e32a74c26f1b21539e15a82b30919539636d875088ef11dc26e54bf8d0252faa71c6972989538620b93d6a6cf01649b354df8aca0612a5cc6c3062252e2a6ec5690305536e04c80c0a9b30c445a454d788761032293c2ab055e09642ba8526a9ab0b5c362880d21ba3e34155868b04a60a7aa69c7050e651c26108870927194f4611f8df686db0db49e854d1847e3c3aa67c3710b11533634a869714f5532e18a833a8bef17dc2a154c985fa3372a63c41716f1531624d85111042203486b925ea987029c0a554c186de0ee27dbc421069e3edc28754bf8ad21adaa5ec04d03354ea629593a8a977058414d54b98b2e1cf2a5bc5690e6952d631393910ec61982818c2490d8618941839030a723189c9c8506d894a10c48365073861241cca59cfdb210652ca95bc71909624ada839c2e720e552ce18494b1a48612fc88254af9fb6420c09d84bf24851c4e25182e70dd90af637282bd0e2552b62d085ad218d52ae36286c315cd52a6a5486970d2a2a7aa54caa70d362e1aa53c1e10a560612a52c34908aa1232a51c5e70cc142b6046809100393c6e85681d89cf339e478d81f703d23b8278dcf1b03e23ab2a50c52b0a661702a4fc16702c60b023f1c48108ae1f8613482c08eb70ea41d1855d1fed1bbe22884e90fc10e2e3f1838a8a4f1d6c29346e78dce11a4377549da21e4e42a4dc2a305361a041355365829605342659364a47f10d491f54998bc6163c21183af06d64872944c6fd2511146e0a6814b08fa132c28d549789fe420c40584b72485525621c851b08f211f4205942d89b2051a9a3c4e9268d50960b1942ca5f7139c97d51178d86445a97ec0fb25f9)) (q (ReplayFast.packedGroup 6 0xe761ce96309a17342c6ff8ddf1a25342e685822d04763772685cd0f044e342a6c6cd8d1ab239c413c8e549b1b3cb46c682771b613cb614082751e59511e011944700c158e608295fd2c6f136c0a75635861221729a4c2cf269158ce0a99378ac6315742e051f7889647dab17c30d24f958b618b8cdcac57048c0a350cf8bc613cc37f90ef219e1fd292bd25720054d4e21c9352ac531c14040874a9b2b365413d82751e5136566d3826f1b29589e13a8e02ac4b39cc6d982751e5d588e63783871ea9034e0698126a457047491591daac43191c33a561f8d761cba8eec11d23b9587608e86c50f79586e0b0816303a1511ea23802a976313c42798bb0a7ef1e1440f91daa43f047424d84e727ed37de24d84e7243e114a6e9c1531f9514966fb8dd284af1e843d6818d0a4a095ab0cd4f7042a05f2b0bc0312c2b157c0c1423f831208fc74256138d020992a87c2992a1d5846020960f803e0182b06c07f03c9582e8b280e71012338622f8128994f3384653438f88d611bc1c7560982a64a12b03c4a108de042c1c755fb8f62420cafd560589d65792374c4a305ce1ba2737c6392531165e84187b10c5e165c39d4e63850e07f4afa82690026529a722c1fd03b93816038808a809b01340e4806c9bf7390c73181ab1c55374e6e58dcd0382374a6abcd5704f2399a670cce11c8a07d46744ce183f607dc6654ca79cde329c7224c7b98f608b46704df79bee06dc0d98e049bef37ec0dd8df6a59b161496650ab8e0a42aab01c6cb055d175e2eb81dea913038442e484785e65222257c841108e1ec485c91db0a2612bc23383f4a56313f427192b0ac03371c7a5827b1cf957fe18391fca1430bfc85055fd8db61d4aafdc3fb07f211b49285353814e4d4c0a984c70996102cafcc489028d57de40e908310521f4c3dc82e70d8603ec18182af0e82089c199510f827a04ec2378471097a12fc1fe910f0e8557d6003800503fa078429c8268abe70e1c1aa55f18402537a3cbc11d0f2d57be2278f80a017173c80555ed81c6118aaf5c4e70a2157a634a9048abcf041c15f55e581c62172af1c31b205d578684e9592aa0316bc2d190c6a7bb1e549ee87f908ce0feaa4ac5b10df14d4e0a99494a68f12449a9500389264d1a2ecc5d92a0140061589001200607928aad2f522a90df6250837c872312841c8525f8946497a972c4f325c93bbe1368eeea44b1054912410381fe040a923c493248d43fe24b90fe879310641e455df8cee0f6433855dd8766176aaedc28f0d021af28c1c4792305576634f8b3cab9f0c4431295ceab7f160c81240fd81fa56faaebc0e5241957563008678aba7107cab755d18b06190aae7c81d28e73f6c841873f0e8212fca394ca783f2329aae6c6d10df11ed627284910f69572e40e91da8ebb49040ec469d8dfe1c6230fc5b503b10d461a18351080a1d74310861f0d39572640986a0ab8f11b4a4655bb813a56ea91bd42310ee027491b55c586ea102aae1c2d31071570625486f6ab7f1b2c7cc54058bca1c627c2c05f1f09204685194048d3b1a4434e8810ab7b159c1f3554d8622508aa58c0f70279165e20b954c873f126c1cf44b38b2e03dc24d86c3296212caa60c435298156e62d595b8ab770c1409e55b98b3e150a891c0f722454bd622a92f4ab6f18e497c5515aa2a2072adac52f0a7e1aeaa5dc167297556ce21795b187621032ad2c60f0e6953367d5871895035334577869b150110b61d8842d07d94be61d892f8ab470ba471955998db60c543a853dd8f2a3f6c3fc881d27b94bb621d92ecab1302f433c558786ea155a886c4f92219542e27392bf2855446e88d8460a9b70bd48ff54c7884a531a9f0d4db10394c7e845909aa1971b1416a90caa3ff1c1484051ad8e0a564c8d6874a8a0314049b79588a3f7038c23050bb810e04a27d9c0e308a53856307809505e653e25b4c009003203a2280cfb32176447c08e95710a022da45b9931f16d92da685d95711f66447c27b8fcb0a022da45818b07069e108c2c78e15079210e45804b69823a2d945af86c316d12fbe187938096d32d94ac391fe8a03128c07b8fb309ee3f2c88f811d2ae21404382903f2b32147c5f7847b05fa10e43a591050c3a1e443c987950f32166c86b87f927c22d5c5b48b6709da038c889836b23f611829f0c4a327c24aa45ba80e3268d4f865af939116b147e6179950a98971c1462550bb894603dc08e957123f242ec5b58b8101c60d3c9a3884f0ffe20240438fdb0eca04dc9f08110a17755c4251811d01ee439440e8fdb026e026441090d7103e1e14ad780f70222016485d51f9a3f255c458280f7023a439440e881f1fb61e1409b809915fa01acad790bba17650aa8fcd1f92ae2128cad295a32b5f038c58155a381ee047442f952108c51bbe1df86eea3f33ecc38295712b5e0bf48fc95a2ab5f03dc08e910522f61e4c5068b8121ae0ba488955a3ab46382aad6c42321de188c1d7836b0fee49d425b87de8db31b643a655ab89c2039434d94c4a5174e445ba46c18d824a2aad4c427084a2d5a2b1c5631fed569e17082e913c1569617489f6ab470ba416b89ecab4341dcacfd59b065d552606a803b01dd3e4682595311f221cb28a0c5dd228152ce126833090631a6c418540f8c4e198a95dc1d703a216b40c2485988f2102a1cfc851073e) (q (ReplayFast.packedGroup 6 0x9244ed8a3512c637945334a35894e5b148d18961146a03dc16d90349bc729645248de305de5b2698683409bc729240ab8de32d694d960a99364ad8b129c953c6d3254d4d969b2911f14a94d96b6293652d9229229b2c15506264d92b64d64302a65b1e8288a56ad8b189432587392d8a292412481531c015b1627b81550a3e100471256c389b20f9ab60c00503095afe18a86db25ce1d32b5ec4a7254d40d608e90348fd71fac1e656bb89ea10ac28f5121a2421cfa860c035218203aa707c6251c1d5ae61739118ad6f4de4525511d81c64472b5ac0ed1a9d5ace0a995eea44b1b2c1869224ad63113ca4756ad85b603948bc52f7894e11242d990870de6121c97b566d860a5812af6c3052185539618c94e4abcb202c3ff845caa9f172caa79286ab8725844b1858f12b1551e0b1816103a55406276913ea5ef0e84b36856725ed50d6a0f92cd90964b321c5c493069e10541b5838aa72f0b3c8c55029823a215a09cc11d08a640a409c4fa588b24e5a77ac09306c93a3e16081cd28693a1e27c8fa49cc31b442ce86f89c931b4436692dc9c5b38b477a8e8f033e3982716ce871c92069c7164e87834206cc74352dd8cf24b7433b5399a15e04429bfc0fb2b854cce0a8833ea58f42bc889413f827e106423792c68a97008c2a545db8c62176a97ac5ab2ba90426008801b02125292973c6cf0952540437c41b79d2206dc74251bb8d9e37fc973874ca26f0c2c7e141938a0e50ec0c984d3252d00f601e8360a187047424b95eca0c7127497e4fc389e652226f9c14d0296122c26d937c9bdf005c00d812725e910ce21992b89bdb017c07190629bd74f94999872e9bc703846f14de982ae4dfa6f3c15124dd379627695e49bc7038c5184ddb823a03dc89b4dc9882619da6a1d5470cf1118e08e84629a1b1cb42ff91ba90630bf44188a5b0632255a64cc62f2d21145e28b863909924a5a64bc5590cce184a61ec041070e01849cc859886af13743828fc2805300a40f68e00805300a461e8c991b9217740f391a7192e00dc6f48d0d02fa0a4c1ab4d0d83ce32646e485dd234e325c01b8de31bd25aa46f98029187a067468688370526157c2b58def1bd60e1c32b8d430fba20d4b5685989a87008c2a583bd218534360148c3d06af350c0868de6805332646e485dd03ce512c6f78547234e378c64b8de9005207246ed8225015a3432014c1e700625aa46f991a7192e512c6f78fe302fa37ac1368287052637946a18de70cf600a43718357070602ec6f6544d8196513264cc1f11be9325664a8c98ad5f007c1e1854aad5b1b8c6f34c959c1a07cc6f44c93ad5a32540f48c92ad5b07d40f58dc8ad57327470081eb1be93e8e1438fa2ad530a549ad4c97992e326c0f68c94ad4f189c712552981f654a288cc0e322311dce3b9808a88631294218930125715a9625486d325b15a46b489002ad4749bc26d9266a7030c041679380a2df1b3c8b756a18e0e494a9b5c4f326d55046a08862f103a1ec48419251a4a21012b4fc0e323255a760ac8500ad370c248bd569984820cd2a8ad51521c95a5e044934ead2b010407c8110ad271a5491356918ffe5a3e3d892a8ad1b055c7d447f18fe21c62b45c15106815a260a88338a9c713cc07094e2a60f4c1c229568789da47ea909c803097e484ab42c4bf025d5a0e27680e302555a062dc966cacff129c0aa8520acfb05548d447fb893e1a543fd567b90320b948b15679848245cab3bc5d30775550e86b9542aceb12a437c455d8aba1bc2b39c487074559c626c84cb08820d6cb37c09307d1472e08e91caa4d713e4307926aacdb12a41d4440188021912a87c5692a1d59ae36795911f5157ce0b381630575152e2a595f2acd31b0c3a056678ab21842b1ed63d0cdd43de18890f71f2e4b3ab32d361041e292292bc2e301c6017c92b478d8f1a1442b31c69b05c244d273bcfe10b9e39da847d08f21c941d61689074acc30c0456955d9abb22d42b2dc9d72cb5597e22b8268acb7596c4ba49d7acbe275c34f89c6acbf1a5c34d89c8acbb0c1417f8978acb71a544b65575aaea1372b2cd6591b9538c60f98e30acb3378c0f78c96a95352a45cb8b850d3e2a92530c6250c5e2982aa0c309023a1bfc83b8471206940562eb8f270e9516f62df85bd0da64052a05c0a7281546c67b186e31eb939fe3828e7e9e7b365c8d88f3ca66b17fc99a517d89da45f28ddd1bb2a81595e3d8908323ca11b439d56558da60afa532c5e90bc62992b29c2d50f7950162799404aca310948ed564f81da36cab26c2f1067541c637f9070ac970b1c1975649a1ca540ea81881c9027181c42346a38fa20cc2315c3070a9f1bfc272849d27ae1444842881d103e20a436486c7210641a43e9873f0e321c5c197862b0a9e0b6c40986a28f2f0c143cb564785e65492883c2d1220d591637f95bcac870b9c81856418d960c0cad0563f80aa065ab1ed0470e164a5a8e0c0db238158ee31294728af31cc437986f50af22002b18c0fb05ae044aadec2cf20e94f5e36182e720ed496e7af8e7303e23b4a221c4430c0a13dc399872f24b6135cade52db8c02150a958c6b11e5b15643794e71882e4f5c958881c9cab0d0c96d4dff8d9e1d426efc57d1fe53776a80875286cb15741b247db83ce18521abc45b06ae1f6c3514d1383ce0772687c60907d5) (ReplayFast.packedGroup 6 0x18fe46e8739082e002c29d801b0a6e234c317925128f6485c47288b71d4e2354aff80ef0c7e5b8a947d5fb2b95479620b84e308d211b4287928f23c9476e12688d9288623d446e841709c622149f091daa887221446e88f7049a57fc46c88d50932538440e87b12ad5503e3c292e981c2114a753c49925521ec4753525189c60ebca0396570e762074234850ea1e3210c9744dbf89520e826d6c09d0c5e0c449ee910e9a93138ca21424d849a23da43dc5b521e10d4631186cb0e75093646e800b003609341a895ff088e235420d91df01d6239440f80e30f0a3524229815111090d4646e800b003623d420f835111aa11040758dbf11c90d4646e88f50c4e139c872881d103e23943d8878501c6101425e812c849b127443d850b11ba002c00d88d32dd21b4cb4980eb11ca038c9288dad11ea107c2889327244e488440e881f1042208c17182db0d161ec43c290d71086227c45b8111201a235402e838706a223fc70a88ad049a503a1a8c0e3083e488489f84bd023e0d426d6c3472bfe343c995844711aa0be420d8daca4a3038c1a380f7110a461c25488d50836494447a8d0f2656111c17c8daca4a303dc44291870952235420d91df103e1e1440e90830f62038c910920d01ea03e4238887b24a2241c18c902f11fe44fc25e835182420d42928c62324a15ba646382cf01f64c9c47256e785fa4b3ab72c09d229136fe0718dbeadc7039c6e256e1859e4c9ab6fc0e326915b6607196d8adbb0d1c1a5844509ea0fa252ec30d14b947868f0881ea5e703dc08e92f2adb70b3c17f908ea27f139c89f4e3385d238caac2c5072b095b663118dc4ab1713dc281958a925f1a5449756d7812a184aac2d62d2b09487e20d809d243d5b561899332ada70c4c19f56d1868e10541a780e31b715b3e0a9936ead9b3b4c78781ed1ebd343e22380951a1d5b1e2858158ac730c64b1c56378632408c0829636895f12bc33152d989524b627dbc60f2925399e2488fb69aaf0c5c9994d559cce355413982771aad3a9e40e94e09c8f3a9c7238e3903d632a294dd29b259d5a4e27384ed125d042625385030d9e53c408455e3864e578ab17c6cf2aa94c962249324ac2f129c83c55ff889a4c92af6c319205d576e345927eaacb0b8cab253158da64c52ae1c49b2d25562e93995858e0a37baa3bc2ed29f1399e6aa947704e209d4733551389da4c8e1889488a62b140c25394a4a4fb073cb0b521782a244028c3c6d30a120414a524c078622301a266c4d3099a123272fc11d09ce0cfc17e8e5f22093a9e8c381f503de3a9a8c3cccd03d232fa8aec69520511f5626587d4a243189c5bf4ddb89460b846ed5103ab1604a22fbc6030bed436601d829302f93f5e1b5834f1fad38ce2738e3308e2217a686c5692bb532ee0fe8287294d1fae27e83af0f8e1faa537ccc9194a07a465d43cb8fde0f2a427c0e3109d298e07d82d7278a43649ef4a61a2c211a490b4a5f859203846a34a5d893a4e9a523c0690301290e8c3910294833c946d04a3f806201b251ec6f30d9a1af24b2c1d1264607624afc0fb2629257616790a092b30924890487f8b6a19e2418ca5910fe20c40a990512d6e4d4c27b8dd3236e46a423d895912ba1c149398f910e964dbc524954f059e1cb439982f5052e369c7a2858f22b925768db935302a65adc9b78a55149e296cb178a4c92b34144b5b8a6f14c6299c1e4936f14bd21d643a89558ff24aa24a9c7cd214120c64188a3a90ff29040ab8a591062255443f895314924e045284953949213dc4a98a47291e47dc2228439147e28f24a9c2e72d9921fe52c883112aa292427b887f15a2464424784a71486254c07182e72cba118a43fca5514922964418895509ee4644253895310fe29849c08a6890ff296427b883110fd255652c84f712aa47dc4ac4955948220c44aa815714920b3c07d8a5912ba259452e8d0d12c6523c222895b21fe257a686c96106f6255452482cf09ee1b7c2c78f911e89297652c8a41106225540ab895d12ca28d627b887f90fe46424aeca4906f613dc4ae89612322129c52e896292bb0c0c51a8963291e111421c895b24fa2572520c83114b213dcb5b905106f6447c520896312aa2584ae1849f0d8a4dbc4ad8d0d12ca13fcb5b851f087203ecad6895c9a1b414427b8f911c412906b63911f2d6e13dc2808de926de56145688a3f9482290c1e48a3e946b1b1416890f910a2420caff4953948e4e04533487f88f6555a418ca59146a296c382953f2a26254c31a863109ee408c2818def2bda21fc418902725923432af6ca59146a296c8e895131492294478cc2e72bd9254e52a91d11492092427b89530b1e1b7c1bd8f191f231c147c84953a3ee292a418ca59146a296c382902323a22924895951312be20c44a956cd823a448aa89d6cd2a2629cc25389650da61bd4345902914d1544e52b87052a7e1b6c8e884f7291e129c8d182f521561ccc3569513088a4a1ab66d1bd14e65b2e0a99050ad43129c8d1566381da369a9e1c36b083a188c9e1924aab93038427696629bc703846f1536585b60b9c51b41a183423bda813c6ab2d41378e36182dd2b4128d652c93651bc628d4530c4f723ee29764ab82e7023a57b48138a5c946b29646f1830726ca1ce451a8a57291e10e42278a610c8a3c7a81ad6872d3e1554ae44a35848a))))) (q (q (q (ReplayFast.packedGroup 6 0x7b465e88371901332e7848ccb03e63a9271dd57f28d207ac7604cc1aafe3be2655ccab03ea07e40f58e3a9957327c65581e91981327e0f681f7193d2ff60fa81f917f941c617189e49eeb14a429586409edf121c3a4840899ef131c20443c1878233dc7b783c51ee50f061e08f75078633fa1e0c3c1078e33e279ec31b2a7e0c826accf3d26a2356413e8db08be320f42f84f9b9f360c6a802c6d72009374606a80ea8a27144c27294cc94df29bc6e88e4303d638d26e8c1f503de3a8a649cc932cb1372e6e88dcb065237322aec35f2586157222ec69508b9405627694889f7f05449ea4ef789ce48aa24dc49b25793a7699591ac9d23124484a4e89894658c2733c4f30d39392e09a96c6871713a41c545db8e1a176a6f9c3171be538be24b969e9c571b6c80a4e29a65657826fdc4e31ccd120e22c8482997734f465d4df784f2513264bc5cb192d350624b9686809b00c40264d3d850e57d25d8c4e717613486a3a824c97d751e4126420b84162faa042c0852aa5347ea33824c8a4f11bc2934d1789f25672685c0fb29a932ce27f95ac994b4744a6d4c85892a446a63ec2cb2a51319620c94b48fc71b0ca4b448389061f8a62fc4e92631316e04a958e98af01ac9de4c5185ce569a46ac4f727090716184955a83834d2c0cd8053109506ee29485350d7906de0ee8f2703be003446a8533033506c6273929a835f0a2c06b8fde83574b4c79041a59cca07e465241a1834206940e281c1037e315a0d2c1a118a23a140e18e90834306840d281a9035631920d2c1a118b606c477b41a1834e06bc0d68c5e833f06840cf8dfb034e06bc72541a1834206dc0d981bb1d1106867158e29038238ba0cfc19f034a068263cc4f905f524be295934091b3524446c48dd990e323c1398c8491b3052c292c12503b902a605494911e4e342a0fec1fd1d3a08b469041fd844e089469e416b82d6089c1128c7c82d732cc1168c78815307f446a93ad1bc202a472882251a2d02a646c88d505da0bc40fe8647275a18740b2800d000a004c00b812502d6098c7df8147062e02a423e848b03a6149437c962713ba27a44f389e505ae128cabb911691b323546a093ad1b12089468440a98aee17540b283170c8e19248128005002e0494054866b0206051a46ace011bc2089c7124757860e41c202ec08b00ba1d5a28dc153088a146a04dc071013645ca45ec92f1279227e07b90f688ab14ec29788bc87ef125422884fd06d657921abc47b23cd09361ab88d31a3e093417388e52d72430c9c088ff05fa0c24463912b120d0d5e1fb88ed06ae347c12688dd01ee115490f88d488ab03dc1a39369113e0ba46fb841711b24cac22a4df7a506239222ac8ff221623921fbc35711ba002c00d83f711aa055c9b7844f11ca236407596d086af0934913835702ae11521abc24d11ea489c46a88dd083a0d5c06d8d1f1bee23b2913c24d0dbe520468f824d11ba23b424d95eb103a3f6c9794357849a0d5c476849b1a3e57ac40e8fdb25e6237222ac8f50dbe2354a8d937286af239412686df0a7e14bc1ab88ff0d6a371a1abc0170036347c09a812711ca140c47a88dd0696115429b84f72b160d5cb6c89069a3f347c47688e501c6002c00d80eb110a054c6a74dc78d2a038c6e351db8d2a445a69ac7f710e64f0a68fc8851a6a347a8c7c6c501f6202a86fc0e1298934d6126849b1a6a239484ac0e3244d34d647280e311ca3e2c41090d7049a1a5447f869b116e0bbc24d9631118e1a2c69a90df1a6534d61898151212934ce0a890969a3f221447288d311ba093468f849b05ce139c288882121ae2074841869511fe444c9408471118e46f44698929120d347e126849b05ce139c2888821101a49748c688e4928357dc40c49298c5e0c1c3a0492781660e8a47bc62f24990fde0ab9284849b0fdc1268884917b520cb6b96dc8983055caf7426b82ae4de2126c26b11ee093446e88d3117a241cb4688e509da125c228811d09fa13dc27a88ff28f6236443183af116e130422f815728fe55ec45648bd849a23dc13588d307ee0426084830189925a32135c24d11ee09ac1808907262a03cc36984a7068e002c00d80eb11ca038c45392cf05fa1d34264851923ee36ec22288d5069e2362453c49709da1e442cd95db23f50c0647b824d04d6129c18489291a3e0c044a0948f2346111445e892709e25222180d3252d8a113c180948f1242229c92b89329a3f093447b826b11ba1bfc184931501e648da494c8dd0612093447b826b262a03ccadd8623094e0d1c1a583490f2a1e643fc887927061cfc23686ff291a104c20c841d291e24a449090e109ea4ff41d1426b84d6231a180d617094e463c494426b802214dc0cd801707ee02ac180832711ba14fc00d809d04d60c6c6998d1f054e34d2126c24d11d90fde1fb824d23b623da8f2d3310f99476e47688d91d4f13d431fc1531f510fde12688f711ba23b4b59815311ea4de447283c911a9093647b824d23b6236431f83f692bb12744ae908d27a50fde46e890707ee355c46943f7893a105c271850f10521f4c1fb88d5095257fc8c388f512ba231a1fbc49d082e138c28788290fa620743d8928d07ee187404c9639118e0b3c19782fd1bfd18fe46e88f7049a476c46c863f0c5e105c27183af280e47943a08303118e461c254928d11a9) (ReplayFast.packedGroup 6 0x42418088f111ea06ec08992731326376c7e1906716950c06264833d2d1a0c040dd81130c7e2b3c9818b388c7f2be459c89910d3e40a219ec301022606ec8468ddb067a355c4c8433d89924752180c1bb02261bf4899833d06022cf219ec1bb02260384180833d131e03dc22981390f060bf47ed8dff25e618e4596433d91c2239419e430181c213cc26b86fd09921a7c41393032bae40a440488030826117c43381290e36021c2ee83c507da262c57c8ac88377371c1808a8f02122a4445a88b7151a06ec19e8968837722d438588b7208e1c1408e80f71be637fc31f82fd13be4264875841303764b726f9c11d01c622dc45a870b0c3a426c31c8a8b013a4bcc9ee939d08265754544463f9bfe566417e944114e904260848eb3150a18fc4b48a8d01da038c0a88d4e8f6b473c331463f9f7e3acc0848a8509925a340848a8f023a4c24546410982263acc31f8109023a20ac3c38803104e2c0a084c63f02263f0c0898fbf0c7e1ed47c28df3026a0424833c2fd0e3937ce89b88c28f6b18fc3da88e9258223823dac63f0f6a23b496088e48f6b1ed431f811325823efc08e84f325ce2c4c8f0850c8f6b044c31f811d10561e1c4018827167118fe3da863f20ce37cc47492731105419e4769273110937ce3da8df31f7e044c37e92e7162a2ce425090669be718fc7df84c924e63ea47c2897901c20b246f983370e3937ce0768d968c7f1ed47df8eb30992261c31f8b048f6b37cc0898eb30dfa03843da8b029be73efc26d91df062e37fc0a8926f1be6384c9d681331bea08bc6f051df82261bf407087b5131d3efe08984f31d661bf47df8b09150a1a5c38b88690fe645945814fbf9f7e371a8b7c1510291371e0898705152603b435c8dc715193efe0898fbf09e61bf484690a58d2e1c5c4348867203a2034070925ea11b2d149398995023a20ac3c38803104e2cf27dfc4db1f7e0384872881f10421e1486b845320c626546f38ad29f7f1bf48994f858e161c1498d855b0d79106e20d8f849e5702541f7433d8e162be413283171bfe426c386870509b605447df814b21920cf4b06916f05f60244a8f4d31892e419a57cc4db1bcd275e17080e50d3636921fdcf2b1dd208841168d3082273acc3828b0b07f6477c089908d13ae1274070870505fa0c544cb846305922b524ebc7051bfe429438280e110be03dc4cb43fb8e0a0fec5a38157022656648ef908d0e0a13247d4851d01da1ae423d848f0ea20bf44eb82e105922be24ebc0e108c6275c6d251df9d661c1458592731d66423408992510e0a2c2c872882121ae418cacc8ad48e8b1a6c5a843fb9d661c1458541138e0a044c5a38eb3161649cc4cb88fb11fe1d1c84683fb0e3a2d421fdd561167d0fe617093c482271d1c8468eb30e0a136c1fc92cb1d6642341fc87450c96044c12687470c3a1c1426d8b0b166a477c1fd8413246d477e04e899702a2052a3a2c1130e8a1d1c385870d0e0a2cd45a6841f23be208486b906315aa5744a7641138e8e1c1426d8113259703cc07b814f132d044e31c87450e8e1c2c38284db09ae23fc47d8b4d25a2044c0a78997247e2c6c21391df281e207a089c49d01c211f4244840b0826477c41090d702260b8416f8b51292a281291bc41b082e1c2c38288fb169a2c6c59492f521350fee126849d01c21c148ef881d104223ec5858b350f62435c1fd906302260dac56a82e116365afc5a843f98132187438284db246e4b2c8ef881d10422c2c59a8fdb0f62435c1fd83f920c611bc25e8ad5026e379c4cb52cba596104c126870b0e0a4d2c47d8b352136106c20b8b1b25ea2ca29a5c70516994b2e382841f166948de3828099093a029c4cb80f7245942961708b50a11b1c1454a4eb38e0a4b2c54a92cb214a3acc91b934b25963acc91b90a50e0a0c9c17b8a7d211a43929a5ca8f059e423a852c705064e0bdc852929b85ce3cfa91bc2ff14e942969658a931d664b2c382832705ee1324253929b246e429294dc4c9094e3ea43678a7505fe134c2838f4f253605040a1934b26a148de26484a70a323acc9658705064e0bdc38684451e1e48dc7b0929b2aba25a291bc64b0c9e19447af96671eb942968c88a909d67136c75981050632053c382832705ee1c34b0693731e9d4236846832f246e0cc2759d0a51d664b2c37e8a9312d204749c187912209429696590a4a70713cc83487170d2a2a329c0c1591c213ace75992cb214a3acc17e8dff0e0a0c9c17b84db020a0bf40a793ad26e73b4c10e8f0ea14b0c144b44eb38e0a0c9c17b8f4f1d664b2c382832705ee132418c8159094e46448528a90a6a33d8469d823b1d314d2e2c281c08ab71b3c253927f0ab61be2998c2711b654c962c08378a6330b6c6cb531596d25892969c1331d314b2e382832705ee0b6c79f52bd8df2129c0ac52378e1a0ca494d8f61044208b491b8ed2a5371d1c7a7528d8aca15846ac52518e0a2d1a759c7052ad934c6698960d1d6548de0f2807f1a7524be22c965e86c303b4965435f86c224bc1af45518aa2171632785c5078e17b2915c1e71e4d489e2c18197243f003432351ad83a6067c4ed456383922f72019c0330ac5446e05d8212a22f1a7c34b8a66946328dc34a8a30a21700b423f847500da02ec1d050f788ae1164145826897972f940868bca88ef11d423b509583ce)) (q (ReplayFast.packedGroup 6 0x2f5664181ed191928be6c38c8f03da4d346e0453d8a7a034c19b82f105de322c6608cb7145e2f545eb8f4319e209c49f08cd49983322c19b882d106e33c46798cc1199933ce6798f4299e3322c7a18cf119e73b5c13f8d7299e333045eb4837906e14b4a834ccd83d607cc6c087f11e21330666081eb1de609fc7894cc19e8609fc7898cf303da4d347b54cb79e863ad4139827127aa3b5a645c1df03ba308629596c08a7b054417782f1066e034c15d8c2101c20b8477f8da7043a14f40ef8ec498430c444ca4c1ba81e34f40c24c0f9c763302600c13b02ae0544567897901c24c1a5fccd7d1af6320c13993e11b0d2f569ae87f11dd607b45ea4bd79b02322c0f6934d1b692f567988f4104e63daa517c1eb03e63bac3938f1082770bbc53a80d31daa0cdc17882ef05762a4c54b813b02ae2a3a09dc4e727be20747ed815112d204741889473027608b478a42bb945e4f0c15d882d046928be36986f30df220b423e9654846b1b4c81e82c281a70bc41778c21145e08d40698bd717f207d45ea4bd7866e0bc41778bed19e92f56069833705e2391c5ea8ccd17ae4dca069c23505e23004069845b17da3b8c0fb8e3e88b707a40f68e7a81a7300411a8c21043a0bc440b87270e560bbc6068c0f1dca034c6bc83671db6116c5464c01846a0bc49908c01102e300e0f481f5198908d611a82ef066e306c67a4235980608d40ec8c1b017207ba11accb718363b546678eaf046a3c7a0f7c1ef1ca1333e2e586672021306e65b87230e560bc460d4cb79e3a356c6788e509943333c65081fb1c61328665081f1196d356e6ad8e349c7b0c3453a4e359ca23abc6cac1f11e39356e1788bec995b51b46ad4bff995a07ac71e40d7800e035c8044bf197fe07b45f84d5b9c6a07b47324c1fa6a207b46ad4c1d81aa4f8a608c1e928da07dc13e8ec11dc12f467738c1117a129060fb8f2529d229022b3cd950ace357a609c1f719ae09bc66f4c11982207dc60e826f183d3046609826f18213b9ea288ee717fe07e45fa4ee784de07ec60e4e7581da3552668c70723ae3f12610c2f1064e4c341778c2098070bc41778c0313b6277c610c0e101da3624a218d5f0e4e07dc6e14c039806308417780ed27de2a32610c2ef1806055c0a88a8f12d204746688a8c98070b7c178815702a2308473a4c0185e2308c9908c0118064dca73aca5312ae4b045284cd1893a03dc071913f0f0e435c08881bf22f132a69aa85c084eb32a46688d7d04ea3b9a668c27b04de35ea654ce43283a354a148cca1199209bc13e827b198e33441488c8297f755ec7d694e097f30cdc5fd8bf905e232a472393731ce907be75781ef19a5306e60c8c1b1ced408678e8cf183f6334a666ccf11999401e03c9020984732bc72881eb1c7d034e39182f11ff24714069900698430bc46108e691dfe308c0f494071d8a4dce39587231ced354601780e898ff24bc9b941db83b607a49ce4be384fa09fc6a98be318fe39dc0f58d50a8cf0a046be81e91ae1513613d8d8703ea07dc0f48c8f1b823fc46bb5443ac02510ca22c27d04fe357aa21cda7050239a2a07c52b0a5a475c0f04e7583ea07e473a4eeb9dd63bca069c15101a5501e7a381f71cd14f862b492e0a7bb405c0ee53d5a6ba35ca775cf1304e63baa9e9ceef1d8a07a40f681eb1cd23d1c9a68ce2a787072c455539f84ca098c29c939e9d8305a4760827b04de4d441488d92a77b4ea40ef539d9d4609ec6b6938583e2360a751d46b1d454e0e7218bf31aa62fd4a0e9373835e13729a8cd751ada07dc6a8534b9afa36840f68d70a2070b8407084a3220533c667881f719514c869f481f703ea33fa981c6cf2ce90d5e1ab91a8a5eb0ba486152cb81ee12740d841958576160c0ca52b58db6041416196a3284e0532928c4f92b4906560ca81970db6579a50dca290c5e286a924c10929e148de4a5830b13e1467636781090e991e3e4a289eb13fe1e3c4fe51739a1e3f9462d46c1800605dc4b242e59032208c42184e705ca093caaf95970d82451a1c6c3b1071945c6035919ca17342748994ea9a2e21972726c4f32162517a667ccab1c9a3aa40f78cce80b704a4096810f003e048408f805b22e5298684190b914c1342e86b8d0b01b63a2290accd91cb607bc75d51dfacc2265242dc2d110b61bb273ec26f04e639f28e7c0ed1ba20a7276ac33719b938e6b2e8ac50616261a65fced5197e38e40f98ca8997f07ec0f88cbe9dab33c473a81ef1da947167c19020a26712a436791c4a13313cc90a508d886e3e024a9c2cf2692435c4a950679f62400a4f9c9f313da0b5c50849f3859e0b9c4f94fbfa64203240a180aa9f0b14a4a224eb389f20fb26f9c4a90745379e0e594268fe315941048836879b12f425f87f10799371e18b8151298536be24b92b49b57380419b8f0e95f31c2c386909b276922de7878d3b10c7089474c463f8c1202541f645679cd209c472d433d9c02088471243018922218a0ddc1910585044e0029248821306ec7598109160e1bf454283011612044c8998b050992376c87d898686033acc0dd88d30e16233c0848b07208e1b3c542870505ee4b9c37c86f315fa129c34586bd01c22c0c0768b050ace36bc6d583832bad06ee084811309b606ec180833d168618fc4c98b3b2606379c568463f823a12744318b3a867b) (q (ReplayFast.packedGroup 6 0xc9c152813b1bd6322c05585ff29be002c0ed9459006254349a686050676020426284c70e4a505c875877f09561b5c34494e70562101c6d58237846e0cf60f58cec83b7135ca0b88008103322c0ed808103d6336c644810d1861020660680810cee4f0c11bcecf044e3a020edcef118ba04346bf41af8be617fc30282a5005604ec19d8327087619b41dd81d705720ac40c8877f1002115c344872509ba4c3460a8c0903d62f4a055c72f27c2028698680519996014405081eb19d10286766805183f207b465e402ba3a24404028834105e200ac66080a10156019ca2581850cf219c4294852b08761922055c0a1018e030421d92e10a5214ac2af8c0481434d3465b94de80570d04178910100a20cfc050802b1c02345479380a5845a3892050c0a1067e0d041789101055202ac39587270e46181440b81af218a355449782b103a22fa405241af81da22aa055c341055202841789101015647647938e750ce216d49de40ab81420cfc1a0910101da0bc4517946f18aa0aa406b8c0104f609c439487211b26059c87b82b1035e1a040e881d3017616b42d086750a86174c7dc8bf1270502861a082f1220201446508ccd0552028406380c1088e43140558c551802035c1388d931fbe05fe0098107800e025a06bd35103b602c660f8d528157440402880a1018e111c1a082f10182431421d833f06260aa4650872b0e4e1c8c2428d55125e08dc7fc80d7024e4552050c34105e233341548ca12202028460d860517d2324c8628d55125e029639587230c0a22ac7c1802d012d02861a082f1199a32843938c1a80eb3f7c160405186820cfc18980a128ae0cf40f3817f2922474415480750156003c028810701d2120c51780b10cf219d42bb80a50c921b4c29c87e08907079c39587270e46181491c88aa80eb01d40898a2f0e561c9c130c7231155029619e833f06260284a2b81e702fe52448e88261145e02c4052426183ce181466140a583ce19e451785772472192463c852b0a721aec87440a1867e0cf40f3817f292202842ff8c1a814310ec282833f067a079c0bf949106820aa424180a128de48e463c860507623154a0b80ed014a455c63f85eb04e90296390880102ce3552050c483067a0d0415480a1014a10ec282833f03ce05fca488313145e032439587270e4618146f7826111562da4a8390130efe3ebc36e8e8f0ced22ae5178a6f03ce22aa241c33d06820aa419f81e702fe524424180ad005e29bc517872b0e4e1c8c455cd55182224bc5f18bfe89070cfc19e81e7292205fc21d8341055222ac0508313000e049c00580090192024c01a84830e4e30846e694671d8607a477e4c21982234fc13f8dd6982309f4a2644838a0a31549e786750aee509c400848301021ca4600d4451cf122ae005800900ce074406482b90562064401a8c8704ea31542f5cd93182209c460f417f862647441a082ef02fe063c21d85eb25c24f6c0c245eb8abe15949e7418fa8ae0614a6f855f02fe19c433c80b503ae063c0c880ab184219220bfd3e5115605fc33893cf0a5214ac324433da8e217aca48834105de47b46fa8e01067a385c10d8de1284e379c60093691c42310c1c38a4a8bd70cfca38949100570c9c3258711199a37646fa8e01033a09441a087a90f4e1e7440a802b04360cf470b8de10b060d1c0b182b90562321c2f58e22999b276c6ec8e010366382a661d239192509862a086d7003a098434444858e561c8c30285ff0cd2199c06280c7005a3fdc04b800d00ee01ec036910b08ee137424283a099833fd40be8cb780620302656ceaf03ee3b8a655ce3f08b63942643c7270e46321a650cbed03ba524406280c1001a0014226806c991f10ec2054c8d9f624a825ffcbff1c9d321e344877e98ab32b462a4c758052381a631d4d9132131567518e42983700a462a8c1b1bf931560148df0983707a46ea4bd7814e535a517ccab194120de0ee94910106051a30dc0ad028d0aa617780d3055114f60769374855303b49ba8a8c81a704ec17782a9106e034c187853c81a720dc17780ed066e034c6cc80e31519034e41b82ef01da04ec15282f101a6186c19b82d7145e2f5c08680e31572306c62a82a718c5306e018944b26b61bca5ebcd8f054e3592517c2ef066e03b4517810d1b6d28be17782f101a6300419b8c74906f0bbc09d80ed059203846d342a985de03b4178813b054a034c30d81691daa0cdc54b80e116820b248c58ebf1b32362c3458b5305521bcc9e18d628a7b05444b4413b85e204ec15dc327261904ee09d8ed50a7a2b5c76a82f105de034c517883701c2306c19b82bb17ae32046b84bd79daa0bc417780d3145e20dc0708c1b066e0aec5eb8c8185c22d4a5ebd34b1afa4d340f58c86945f034c17882ef17ae2fe4517872727c203845ea4a2f81c228bc0f58d7b1b0e09cc6be4c01806207240be4bf985de03b25ebc2ef05e2034c6458bd727c203b46004bd785de0bc40698c8b17f24d743f88c81181e2f5c1398eb7190707e47504bf998021c9c0708bf8980330046b88ec304f23ac2600cc011aee09c475c4c0184fe09cc6b7453d827614f46004c81991632e4607827317ad2fe66ba8d6d03f232025ebcead198607e47704a2f81a60bc41778bf903da2f5c6d08d91191a09cc9f08a2e97af1c9c9a688dc97ab2f540f581f31b05) (ReplayFast.packedGroup 6 0x3564263840d151a2a249a78a8a80ef18140f3881726c207f4a378bf702a201dc2f985ff04ae1dfc2ce8e610de611d438f87252ae90286152802b0276409ca49816b073e0284126877e8197079c0c78025005605440ab82a5027647446d78107266a409c19d839f05fa0284126810101961a2c39782a3102e473c01a93608203420422392af0c0a0402083c02b02ae36bc0c7802502a20a9409d91d101da041c0d1823b07760544152813b06760bf40d781da87771a2c6ac423b8d1603b46ac897715762ac407180892a15068e2738daf23a2068c19d82fd0476320454b423b83b652240d7c4b31525068e27381af04764c8c0d1423b81da08ec748896c847708ec86f89c68477039c6cb41af835e25dc4ec89bd13960224b0541af823a068c43781ae83b725a44ca903b131d06be5df81db175d068e0d1912d1575068eaf58821101a4b7c7488ab8820f420495786050e0e4c4cb0f407783ce132c26a84cf09b61f5473b936100ee041c093418f8056063c21d8025054a04ec19381a30cea18cc9c7938d24b64c320d1c2a5005604ec0c780a101da08ec21d802502ae474419386070c0a17fc40b930d26c2095c05c80af0a6a115c38383bb0006068c333840d098e1cc43538b45035e0b8454741a383b2065c0d143bb8c0e18149b081fd28de10ec282809700263e0ca6093bb0e4a333c6ac87e91eba07644f19519157d028601282a5005604ec1939335204e0e7c050860704ae4c321cfc009003203aca5d42578c0a17cc40b9361015e51bc0fe8faf2b0e150a11dc02b02a2055c4c841af835e2eac55b8bb903b7022488141afa18606bc0448311176506be08e80f7258e5a0a0c7c025005605440ab82a5027647441938c63031e181c3028817261a06bc9b0868b017202f40fe81db0cee3f4c0ea81a3834627fa0edc607102e4d8404385f30bfe1814631824d03b620042a1873124a6137c4c89371023a1e443c296830256038455b41fd802a4e2a0edcc630b3e2ce407181db26e204743c887852d05076e4e089b713a632644d7418f8056055c8e8815118c60a9409d872f0d1606ba040cd410ffe3f6c9b889c1136e0e2c4d74025864e00ac152813b02c2009499a9027010202840c7872f0d160cec17e815102ae06ba050c43b0cf219d42bb86330a86005c1a4834b03ca323c05782150141063e0158157004a0204a498daf054a04ec397868b06760bf4813933502c205448e8824d0196420422392af0203415433a40cb83b604040658b3282032eb40d389b88197538440f859b1a822cf2040c2a5005604ec012833b05fa409c99a816102a2055c8e883270bba181c30285f3261a02042a1816b01961a2c1478101031e06bc0ed8b3d16665a5c59341db9d222d04259898e835f2ce44c881a79a82414c9b841018dba162ca25866d0b4215f4a2982c1018603cc04c8100827b10840d841019b5e04045a284e70a2220747ed813d1d22271a080c101034e139c288881d10423f6c406813d0dce0ba44a841a794522eec174918c82031b0c3728851073e52bc4c840cb804a058481382a5005604ec99a85f302ae054419d80810a8605ac36e86070202032cadc857b0956069a080c6dd14860a7c0bb819101d6040416040cb82c20a94015813b004a4cd481386070c0a055c0a8833b0102063c2f9854302d61b749488327261a0bf48e882b1019619dc2c081a709563c6c52383aa819702f405f81d70195069e15984cd0e62130c26294e68197205c065818100620684a2b80c3082619a40d38f7b143650bc31789fa834f2874513894d1b5a28aa0c7c43b211105ae357932c8103181430390270692006c1a5800b049a51bc07581810a0a323c0408f1b0166075c15c82b70562529414f86af0955032e7868ceb03d63b42040c161289619b433385a10efe004400b834928010096152802b02760204303872f0ad20094ac4808d0122060c2da85690306072c0b095b527523f6480990050581009601580810c0e01bc152813b0e5e08540128fef2a1e53740018005000e02ac05b844d1fbe032c323867081970a9409d8607042a079c193864b0e2219ac0f285330b8652840cb86df0196063c0b581a7035e01c461781ad196106be68c81ad1869069e6958071199105ae0d3816b186e06a468d41a7837e069c61680711865063e4ef818f01c207f20b5c07102d5032e06581db035e07f612887a7102a12140b541db835e076c61d81a91ac5076e0df81a7187106be0d78d7c8197032c0fe81af1df2076c66441fd83fa05ac0ed81bf034e314a0edc4830eea20f479b85ee8197277c065818f83b63bc2065c2510f521e9c3e2876f04760384175406f817e49f433c4025854a00ac09d80810c0e08542ec910d033a1cbc0f391d1064e192c05580b7089a10ec7f3818f0ce2072c2da80ed27523f640f2806f077609443d287a70ede205411d816b090a009404581fd07f60f1c065827118d2095c74b4485890a089c1128d06890b35a46b385511ad508ee11d848302d508ee6828d630476368a241c0251e6e022a1ddc1af1a563a1411d8efa83b735fc1388ee8835f03b40d78d611a0608ec6c241af821a31720c7c5d50cd6547432440ab81864eb433a408182c200ac0a88157054a04ec8e8832723da37ac9b48c8b01564d34a6f8005000e002c0188127035e030c0c7930d02c2)))) (q (q (ReplayFast.packedGroup 6 0x161c206457b847616d405380770d1610ec061858b0296054402b93530ae608440488647277515ce52485510ae629b453583071bc515ce2b98a7309ce437a2b9c2db216515465198a39146e0c1c9b2849a850302e49d98ca7043222a213bc16702c23632130c2251a0908ee21d867883c7276c1718a33216628e20a5c0a7087615440a541db85b605f20a5c0a700ae078c2448c8f09b20414130863903b6052a0f1c43b014e01dc11d82610c72015c0a384d9191e121c0a6949f03b5015e053805703c610ec03b828104ee08ec2a8c0c7005a031226ac0772766031a267c2db059227b2081c0a70186024485681032a45130e4f389e913ba59144f04483a7560ec4241406f93ca27a44ee89e11282278a02bc1e3050209dc053807708760bd417b860700ae3e4c9dc80910c8e030c018821280af078c17a82f70c0e0a0413b80a7087605042618057040e01bc0614057863a191c17a82f70c0e01dc10980b9012242b4074806306ee015c15885670366277a261c60708cb10ec33a428198960bda13bc1e304ee0a042324485893a1e32232c16502c20bd417b860704250a060b08163017207449a988cf113a23a417190b3120509de0f180a704ee12240828c8f09b20c740a54277814e051c0a684d9063a323c131c487293d078e05380770876054406380c5005a08ec130863903c50986053843b081a155c26c95f88477029c00e8103285a4eaa0f1d40b004a4d4c47d890311d2297446141db86820c720becc5120e22a92065c1db1cd902060f18f291cb609f479a407b994639040fc8e56804b01ec178808108ca0584303821501221cbc01280d702a202f406580af0cea01dcb26817d29ba4b24318832482fb01ec178808108ca0584303821501ae032c3978569015e01dc40095892c9a02f42c581510d160254012817110fe16dc0e5961301da1aec11d867d02fa0c9495980a1151905f69988f2e81af51c403dc02500f60bbc069817d01ae4ca41308dd91c06584c85a8e270502353a130c0d31f29078e73e8e6904ee3d2a06bc07b055205f41778081004a098439396131b26078c62a827101ad098603d82ef01da01ec154817d05de020401282611aaa098c1324261945e1cac130426384c61c1c009800722ae025a0f1cbf900f505f603d82ef03c605f486c80310909078e03d81e3006200ec242c0d304af353c621810d1c15078e03d82ef23da4da40f1802501a60614a6f855f0ce219e412b804d016a034c3d980d31c01095e06081332575078e03d82ef004a00dc7fa92e1269a157c3388679255e02ec04b800d240e4aea03dc02500f64abc12b81e3006e12cc99a8181068202f405c84848967537c9ad872e890b00dc33b809703ae003490344838006003404b43fb808615cc9cd42379a76087c767822d1a4d02a60118c3c80ef0d2c03b407b8152078c1a0815102c24c4c012833b046e01ec9ae828d0e5e290c33385a102761dfc845832480f708dc19d81e3068205440b093130102009412b9453006e51bc2d088012102025c03d83fb0e5e0a7c333877f0d0a479c19243fb82c24b242f985db0649095e12b808107770cf4787423783c6095c989808127864b840288667046e3c3a19ec33d1da50aeea2782911d5e3a341178f1485230a4474d821d1d050a4610d82231db1095e19396c884773b1469b82311d25078e04083270682066498641b993b606ce0d98e691ca206fc62641b38372319c0d98c60837306e496a41db9d9607a478241999da654dc787413b86920d2c204824c815302a405e834081530d04336808100a20aea040c1db0276066404081db047604ec05e85870ce9020611d80d30b1604ec193930d03b61cbc345815102ae02a40f18025194e512c055844d08760cec17e83bb01020a44164825729262ada1ddcef119b607e479c423ba23e076c09d80a903c600941a082ef273e524479380ed0ce20aa411d85b519820d042b382a885232bac0d7898484af0b5c5dc81af139d068e91b81a28477524412b82c914a62c8c044823a84af52445228ae915e60224170823b9e4e322c5f68c7b0521078e22386051fc219d42c3910c83b704ec2f981de836f4d040c040a98276205c05484e7093a04ec0db80d303b6104c287881f0f0a4ba415441db8cea3f740f180c4836f02a409d8f270cea104c97892ca815304ec05481999e4e19c2054c1b70e5e0bbc07680d301524dd44c740a981a604ec0129491015206645f680c0836f139c24e813b004a1a2c0ed85d50cea19c4209858b0a1e207c410859b101a435c6a0823b02a206da11dc98325fa1bac4b69493138d076e09d81de835f03dc6a087ff06763f6cb7341a3943e430c4a5418fa47a516a09dc02505e20d040a8833b0c0e1cbc0b283251a3e427409d81ff0ad2063c0f29115001a00148f392070c6a4b240378183015619ac0eb418f85e2181c39785690c624ea433a867123ce05c422691b882770bc43039363271a02f43188674820f397475e81e91de1040633a85770cf1032e05e95890aee19d203bc349191e0932015c167262a22a2012c025054a00ac09d832700ee4c3430393630422023405e962080ef009401582a50276079c03b8ca717da496a050ca8915160e2c54340778056032c05080ed054a04ec0f3818f004a1774302881726c2021c05780bd00ee1c1c35387310fd2) (ReplayFast.packedGroup 6 0xcd22b9c46d04520ff22a8c60509f2111c8868ef507cd12d62ea85810c910fb67298ff103310ade21f953a820f392437940f5820e2c8415b8b03096a2cf4173881910521f4c07a8a8d099e154459f8335211e0bf408288e311be18ac122824904822d044fe8b3b14a2111c0b88609012a084c2ec83ed0992132cafe93ad029d154659e84cf16060b9c2a88307237a2d022a8c81910521f4c8a2832d13fa385452844cf9606154440c40f5856e2c0c25a8b3d103220a43e9881f0f0a0b9c47188df093a139c07080f5262d12d615b81071642133c2b9849d160612d459f91611046210c41487d3103a1ec447188df11ca23843158b410632473459d8249066a0b8c4fe81050da60c6416181911fda0afc12e88e111ca473459d857b23e2170c59683b1085e029c20595b108f218ec40892d08b87092420f86272ba6198c528859f8b1651822bdc319020a2394470926f2d4605348a5861d0132029cb388b2d1626560c9074573820e127415b8b03164212d459f91610aa32074286cfdb2ace263a267c2b716062c8408384b501da2a3417b80e1263112d64728b0311c213e425a898f21ca20a43e984cf151a409c35784d916761434af68b408a1b0c1c83744d99f6a1bca267cb0305b6423c17e902f09870c1c5a044b596065a6c5a08429a13e45ea15bc1072daa0ada15cc4db20450ade08382b91642263c25a8b3d056e2d048728823108620747ed80f7093a48b404c917b25e608f41148b2d2b6e10a459d90e7162512d64c788e511c22cfc27386d308060adc5a08315239a5afc59d874d16261bf4286881f20d25014241d35914a1100e08e8b3f093a2a344158785076f207caf542b9820e0ae41cdc3132da6034c19d42b9a3a22d0415bd233131d0a068e89233168109de188885c84cf111c43f423b89ce301a083c10704762b34b6d8b0284c7023c8ca423b967e2b34982898f093a46d46ab8b4083731b3c9ac874d14a21bf4a02414b897e5012083cb21020e06e456690e510521f4c27c8b03059e052c59d957314a2183c179823b29a62d0211dc81d210657dc83f8b3d0dfa2f820a5c0751682052cac993c9167901d61678303093a0cbc03a95bc8373041c872882121ae06e48318a8c8373439441487d3103e1e14273849d11962b7c4648a7b05b6038499b80f5866a1e34094812d01ea03e400f81212cf1041e59081b9159a439440e908303c6263cb168b4104760bbc08393c9234908ee8a18b3a83c7439440e8fdb1f0e45eca648b4083732b344af8a8c8367260c97e896c832f065c18b919c83432cfc59e94e31519065e8ce82fd167e263c7e18a8c829723847148b40828303b45768a5f1571041e30294931679035e59d80d7160503a6188963a80eb12c43e8406fa39a4672031c2b705724b3202bd275096a49da015c6272931000e21d80a700ee015c0a581b9000603a4037806300564ecc03a8667014e01dc9d981d880eb029c21d80c3020601dc97c840d2776131c26b83b701224a342a186190e621a04b12402b82ca09dc03a80b926c2083c0154075801210ec9e680c30cce16d497c86b70c0e025a031c43b014e01dc0dc800300c601be0b0934d2766030a031c0030372029c03b806f020a018c0e981d10cce4ecc131855680c7029c03780030372052c0a8805700ee10ec9a981632766018c06181d901223fc42c586670b6a53940cc8551149101be00180a7020606e403b806f02c64ecc0ec86670aae0ddc0cd406f83a607442c585b500b24ecc458901f117d000e05381030372052c0a8805700ee10ec9a9800301d2041c31c86672876068403a81411136130c03787e90d4e1dfa083c151020d05066ac84cf04ce3c8a083c43b014e103426b93b9232e0c72074c0e91aa200d4061407582c2078ca7b40038372029c0818075020e199c4ef81a1032e2f7400194f70365041e08280a7020610ec284840d0736155c33b84d108f2121c1bb855919520a0437a41038c6e561a03ac057029605440dc8141014e041403b843b0206155c647866709b2053c08381a10476227496e867d00e908ee37981db1e7d041e0cb82b1000603a4a7b96248207015c0a581b90282029c03b843b06ee0414243949f003a0dbc23c81510502065c37a82c103b609a429685390b8207940f181071ab246b46a8810283c74f9401881028283052c0dc8151014e10ec28481e31492180c11d93b9081a0e6c2ab86770282134426b8479090e0ddc1ba8ca9232e1bd414080a7063a4ee2140cfdf290d08ee52486030c6e199c4fb81a1032e2f740018183036506860cf81a1006253da0f1c0570372079c9f28119033106e60a5805704760a0421d867503c6029c21d80c3080618cc9c7859f0371100e01b961483c705449a980b91aa249f465382191492119431c81e32c4a3f7c6ac42818476052c0a88057014e01dc20180b91aa24ecc93e8ca70432059c1408a4905b63c8a201d61b014e10ec061823b0b5a01dc20181cb02064b82201c0a70876030c02b84830b3e100a241c0a70b85100e2bd80a70876030c11d85ad0b6e16842da858b0296054402b807726a619d431985430e5e115c20193ab215a15cc52c91171461100e9a985090806120c082900509561232241c0a7018625949c784828af7029c21d80c300ae167c2bd85c38c72155cb1c837712c9167e0f3925b1fc2)) (q (ReplayFast.packedGroup 6 0xc9c0ac8d4f01da0c6c8d184a9007a385c1a789888d271094330468d859e1e049a4465f8bc6197a286c50d0b1a265c4c985e30d1a1e1c4018d410d1649fc4c8468d81c6125c8b689912bb649e22c6c3052ace58144538b468a3745b409483c70a25143624895eb103e1e1440e8fdb2ace264c4cb842501c6178c8b6851289732cf425c851b0a1915ee30185ad0cf114362868305131d1436173832f0a1a1f2228dcb3d031612e428d857b03160b9c59c80f51032423c40e882905fa1ec43e98335045208ac9c98b2d0c7210ec05393b88af70b9c0a98e0a8a370b9c261851b211e2ce228dd1b709862cfc173832f0f92420c90c8b40899f439441090d7101a207484187b90d86128c18680fb05ae40e483191991d12490c15587e30cf6152406e87030a4d0e3ea4e924c85cb13cc852418b96762cf417284b903161c4436284a3059e03ec850824905fe1f243e68c7d1f9e1ee440690d705561c4ca2f8df70cf6163437d42e5967a12e40c582e5159a46f41c742e589720b940c58acd099e2c84b21824916820b9c27b8705225647dca9f82fd0c3a0ccc3e487cf1fb6210c9b895271359133e25c82e503160b9c27b8445099e10f492c8f9108f6442417e824906661f247ed9371135a163c7a244cf931e41cc5a042e5967612e435982e512ba2ce2172cb3d09720b941c7d64316810b9625c82e7159a0e3c359818b0e0a499c30e8b3921ca1094414882305ca1f4c421957313fa29442678b1300d609242bd86630b3e2a32267c2492a4d0e3e59e80d7099e2ce20c5cb3d167612e41c782e709462b3407d86c52142092417f87c90f9a3f3c42d87b921ae16442c782af05563a243af818b01be01843b384d18f5a37da25cc0d716050e3e59f8b3d071e2cec07a850b1b5e57ac40f9069084a178c73385130dfa035c5a09023099d0e3e59e80d7071e2c0c25c9643177912e606b838f16061bfc18393d6891f03dc124879689074e4493192f2871f035c2418b03167a2cec59f8b391682178c1c781050632054c9a9814d165a02641248c6489072c8459e8b3b16722d0427a80d71606120c18c815326a6374c28d96a3165a2c4c04c861d0492163c3b1448381ae2c0c1c7c2e70972448c4c742818dae0afa0afc5b502e252f20a0c6030b5619e2085c44b0832386a06bc15f028213dc35b8b21064e0a0493981552cfa414435f8fcb091e104c5a08b3d16261b0c9a980d7165a163c69a8cb3101a1f941c7810b21f10a060a080250282263c07b815f09ee1adc59082811bd22cb2140cb3b09ee055cb46937923522cf4589848f0b1e38847c88b410d8632ca0a0cb3f02820a04241815f0d6e2c8437f8155250a4d4c87d84cb212e2b3458992251659120e0af814124e62d02201d24905da532a0a0c141050213040af428185022cfa1cdc6cf28261732140c15f02ae1adc201947f01da353c0708a8c82831adc5908141167e0e6c241815e8283057c0a086b71642055c22793791c3a2d0495b8b13082a2cb20a0c28102be1adc0ab8141167e51fc20141418d7205047138e0b05ae2a02201c403164112e608e898e8907055ca3f833f05fa263c37f811d01ee44bc7cc86c314cd0a06140815f23aa1324a788b4085030a0459f86ff131e227c59d44038c2e2994711439b8e72134459e8ddb15190a060af81572b022d020f1c9cb100e2bc20dcc58b2b81065e83487852af612fc9b5415f9672439441090d702be065c4c781b9151a418c1cd8acc8373065c90b898e832f078c1408acc82bf2ce4872882121ae207c3c2815f0d6e2cfc2018197168206e4546882b20c6046c6998acc83732c8437f90e5103e41a49b581a114a1065e59f90e5103e41a447288e1032e0c5c25c81b91675100e59c90e5103e1e1435b8b21131e100c8bd811d05fa55ec2414571898e135c39844b9862e47320afcb3d02be03b454680e105c2369a0afcb3902be2cfc2b88b4121ca12e45669503004a2cea25cc15f167e0bbc3558b39167a057c59f857109722d022f0c0891c3115c6b1691d1131e078c56644b9a1ca207484194b9131d0686176968a82bf2ce43888daf034213ec35b8b2109de057c36c84b9097e047c09088df11c62cf456690e501f60b5c81c86c5103a207c410885f10161a4c3469069101a435c06f91990ebe1c642b880450bc11b6659e8acd21ca207c4108785101a435cabd91990ebe29442c5805905da51844fe81c31e1d057e35b8b21064e057c08d84bf023a263c189909721ca4d64986881f20d24daa0afc6b71642439440f87852af6294417686ab0676057c4c7460b85de13e435794930c1615e2364c6cb00ad1b1e08e931c8d6f1adc9b781570d6f0ef4359c0f516711aae189833a8d0b2364014468195f21b62268c4d112d919f62eb92968bff4ac430944d1939627241d289c687271b6c28387052b2647a426883930e990ae615c926e89a31b6c652949f09010e4e3048447012a343c75985f30cf213441da8fbf07263f222f9c4470c12343ca0a86788bdf1b0cad145eb8da613e499591a3204e1abc23e949f09b1149627c82f10c1e534a240d1ff05e6564c35586b30e0a141c995860509f23a7436c909b090244547cd83b32bba149426e45db8156084a2ecc109252d170e12483070c4a47f43ab94b30e7e198c33086c70d921c0c2a387368b0317d496d457b85ba) (q (ReplayFast.packedGroup 6 0x144440f87850b3641a47178b5122da1c6409483c70cbe2c9a28bc03d0a2e2b4a3cec03d132a4c2c5a247898d163a423c0c4ed2226416471746eb8db60c64a3145178d6e2d12150d1e70bf64452130cd2d217e3a92050c0e3025100f601e8261054203b4071832702124a5cb0b8517094e4bdc93f929f0d16162c335948f01420bdc98c4405928625f492b897e8543129c36782a1232213243a682fd058b229c9b842a1858a1bec15042c58a2e093425386cf2d7a49fc7d0868b1a8220243e9889d059a230a150c517049a585c25386cf25ee5af47d0888b10fa495c4474261854209840768327026a05649ba4261854246741308319064e056429e4261854200f416280e30d9e421c24b8109252e18e430e84ed04c21a2c230904f0ffe202425e87b10eca4d245658acf080a2b1a130d19d0de643aca27826105b60b8c16789dc84c3038c0768d471afa358c0a18260858b03b4193815901c6351c16d82cf12cd0a8601e82a1058a347c2d4868b20510b16193813502b21baa150c03d05420b1468f85a90d161abc3b145a980121bcc2ce85a9208e431c9294763892e35042cd8991132e207c8b042c5864e0c6c4418d1f23990a8601e82a100df1b3c0828319058a5394037863904990a8601e82a1007a1abc94c88131e4e39bc12683270fd21bcc87580090b52199c16c931f1fd21d8c62a42a1892e347c150868b0d621aa43ce87811a3e0a8434587888f3b347c2da954721361e245a380e31b9248323c4c4970f111e5e83591608f13038c6a088090b361d9440f934922c22b3a150c6f321d600242d4849723760bf4150478195aa038c9a490d70f9a0b3450242a1854242443b1c2cf05c627aa150cacf01c61d8c4ff400982ce002400c816101d60a823b1d34922d20b32356d41309ee1ab4396475d8a6a11023acd0c7252d1cde3e482cc8e57039c9d1471f894e4a7a37dc4a70d9e041418c9187058a1c72375c31b2cba384a2fcc0e3092e17e2373c3051bc917e6872930b0bf11b6656880fb059e4c9c5a14539968e1adc56a416dab062d0cac18b152b061074597403d807a05b40a985388daf3f1c0e08621a236074229cc0e30a71177e59a8b1b2d222ca229ccd4f01da384414b927e888314e432143f58c1e45420b6c16d0079093e05395b282db05b424b80e3049e4394410882921ae1f4c9a48ad1075a2b5481782fd20dd0eb674884ed21ca207c2cd8e2f0aaa0d3407184971042435c9a4878511822314834881d0f621a448b6913f02521c64a0284bd0242021c01385dd0bc6177c564808b07d61dc421784410eb22b2c56386210809093e5a180e3092e254c56741c7814e457a0dcc49701c6254a0b7c5930cc505b618c902f02da06e40b78b430cbe2d320b7c1b9063240bc1fa90e510521f4c32f824902de2a5416d833482df092432f8e9109da439440f859b1c5e15541a688290fa6208486b87a30d16038c18c902f020a1b3c13682c3030e093c50282e3021e55cc02c802300be0d5458d87dd074e1e7c2c5816f038d093e18c902f11fe13b4872881f0b3638bc1a6882310863a4434586cf020a0b147f691711636109c12784c90996470c933814f23e2187405b929d0cc5093e21388ff09da439440f859b1c5e0d3441188430f0a20743d8824f166a189c2028661097a0eb42ee92692d05197e27690e5103e166c717834d20d21e140718319020a45b489f81290e32046c04385dd24de053c2c6c0b707d50fd60718497063240bc3678105058a13b44768b470492522c54782c3057e096c12e83f5025a046c937814f014e028c059809f165e0074313858d02ee146c0ec852b23751636a1389ff05c63bea28dc1770eb90fd63678319020a40bc5a382c304920b1427687830f0e1e243c287b11006210c3e58d411c5e0cd4345834d05c627fc7f68191201e2c541fa84c90996470c933814f015e029c05b86430b960faa1fac24911da093c5978627083a0dacab7866107ea294c2ee83ad1e55093e053842f076259bc42a41b986322c94071810509da2c8c872881d103e1ec43c2812d023612f40a78099014e508458f416d81c6125c18c902f09da05b45a190e5103e1e142cd8e2f169a146c1e1812882db0ef40718497063240bc3678105058a13b40b690e51d22109440f88230d1648843c28843069a146c47f9545201e281412782e30f1a01641d3858b215237720b6c0e3063240bc08286cf09da2d1c12485e302da58e40a7861d0236215c096868b0f0e1e2440188432006197c0dc8b1482db02640538c65165d00f601e816d0b1a129c35f902f05fa37944c545f99042435c9a489788b1b578c2fc832702b21c1436780e31a9e03b43579027207a1bcca4f904b131622142c645f9a05e0bf46f2458d8bf245420b6c03d0b1a05b4253898b0d7f111487946b781f65b820b6c32702b21634071849702da03b46a2824913aa522c4b8416d8b1a264c136832702b2163407184ed13224394748881f10521e142cd90690fa638bc2aa8997049245b4a028335066204b4094895705c60bf40908027128a022c0b887711b961e740b6458da616163209fc09d027d1436357927e807b143481782fd077a1b3c0718de5007a129ca47844b0872157435f86b7234603b46c48dbb04920d3c4d846bf81f60b3c87f89888d6f2b444c083c912f900f6071902f077a) (ReplayFast.packedGroup 6 0xb8c6a3868b27e6471c4d793fb00be30fa1a2c82508090cb617f8ad680030334b59800085b34e5c6a0880310ce206c56a415da0ce04a2085d61725ed0006066803d021613b419380e300020cb482f8f8b0d16207c3c2859b1c5e0d340ae90eb068a0b64303881301da370c09483c7060e1a84544434581c63e2c40f878510521f4c094808913f20b8c8a7415d89f218140ae9156865b00040da805b092e038c1a2832d0d163504404859b0eca207c54b8b2b0faa538416d85b309522cdc087805926750cb636980e306590d1636980e30d5e0cb68e387d480b706d407184ed064e0ef42f58605068a0bd40f3832d0d163504906880908261d9422f890512022a5c16d805b10fe281a196c6050da643ac8e380e309da281c58e82e300be043c3bd87850b3604a47178323810e0d34abc41b5836a038c56b832316550a1634592ea836b18141968ad68003038c5a4834306a600043458d4110121f4c3db8765151e0c1c16d8285021e0cac0b48059036a0eb2000c0010da6471c8758b23162a495c4ff43538686038c2768327077a0d1417a81e706a61a2c6a088090f6e1d9422f88e711d62a3c16d8285021e016c0b48059075b187c4ff4353a2ae1c1c99584f911d213621a2c60501c6420439784d70d1635048868809010e33821a1c0010da6038c19386af102643ac2f591c705b20d0c3c388031646400c58a4343825202245914001800218141a14001959e00045914343959e0cb627c80e3272e03ec42a82cf0d161e043bd9157069a1e140aec4d721760fba023c08902521e143e5832c8003125c07184ff09da11449cb80fb10aa0b3c3658303102a1e043bc877b0eca11cc1a1855506a61ee484187850556580c0ae812d22da19ec02385750242047c3a18001240218a41a2432381f62154167878125061dec1e193ec84b7038c6d941b9810e55e2085c03d019a096c0dc8f8b103e166c2768e911c5e1a2c19185390da6471caa28f8b103e1e14071881d210645b418394230e7e2cd430e810a86473a442768f8b103e166c71785550f0a038c834881d2106124437f8e67227e04a41e38121004e0c1c351873f03f217143b9883a837300f4066825b0b922d1c56786d3060e096434591c70dfe2c540dc87cb10e20cbc39f942305c6187459789ff014e155c2da84790ded06e607187852176038c276859b20d238bc8018e67069a06e4591425b96aa172427680e3092e2d248b08e9115ae207c34586d30f0a166c83491c722da04a47178719075a021c1a681b98bba55e2085c43b014e56c2066c10b0372523c828803d087202dc3228323021606e412d871104da5a840668ad0864703b40718d891a1208b46e2425b821606e401e825b064603b407182491b110c8e19396a106465974a97425b83725b2c08541b9807a042c0dc851b0d6e2b445a7830704b61a84548425b89220c1c27686a3048a090447a8a0114aa0bcc12d46b78d6e146a350c2db01c65684197847123c9146e5a181b9807a06e428d885e837300f40dc851b16923e2c41482490fa60cd416d8a96837300f408581b910de146e071833084b71abc00490270d4253fc0b891f904b6374485680670a3617ec10c486f892e038c35784ed15ae09245a48f8b103a207c41487b10f0a1f4c437487d812a49aa437cb49020a1a8c096956505fa046c25e8a07029e403c04c80a702da2c7491d8b36819b00f45a783030d9613fc22888ef11e6125c42a82cf272e03ec3bc877b21ae1e043dc90831016166c2aa82ab2c0615d4066485f96924c2c4cc480f93120d3c4c546a185e651722e4c0fb059e1f849938303169112be8ba829a891b12342c2963e84b313b425740cd8cf6125c27f84ed08a240d4350870310921d0c3d685c904b2033440745c390aa0b3caa144af90ae484c6a043ad9656400c58e410b81c60eb425785c3007a129c276810b2c6a265a085cb4d26a6054c3128b3521c219142ef810b1651170e01e84ed092e038c230868b2c6a591425387e915a2264c9a9815316624384322862f164a5a447048b1705c6403c50044af807a2d3c1d6803d0dce26649a981530c8a5a9c59b43ad875a12bc5a685390da6038c5a38f8b1d22207441488230d16420c3e9884311f223f437a84a91636109c95285c2895f1bfc3f48b431f16207c8348e670bba3e2c40f859b0f0a207484184ed01c638bc094834d010e0f1c59283eb060e508c2178b30875b00f45a7803d075a1b9c42f84af1331217e1248b49140e3e2c1719162895f1b4cb5280e3095e2d243eacb1d254a2caa257c2490faa1a2c37986f50b1611e40e38b49166e560c31384ae8fab3a445a446d98dea3eec37c43ad8db22d541d68b488663092418387d52b360cc228bc11d092e145a42dd04d200511869a2846090ab125cb6f482586061f8240ac0fb059e43fa408c62515a10b1e16396408fd3189418386ff12b11f8607184970d191f56312830712b11f462db9568827f1d3417e813e8f9f090452b47c58a5216b4a5e47b386d6105441247a58212408a28bd6ad215e45f201ec517007a1e943c18fdb2ace26523d2c0e309da04b43cfc11d1329145e3cf85170f47054c15c479f8f3e00f48ef8de513291e7e28b803d15a6054cb19936f01c6125c9a4877b164e2c643cec59b2005197e21591c88a2f1e7401e8daf09da038c28b91bd168a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc04a85da8a2f172414143f981c60b9c82d8471226905a60b48517050700f425c416980020b7401e862907f2192c0c5849509da039c34d8ebf050605a4129826d01da159a1fcc62b09ee000401e84b922ca20243b280e705ba0c9c898960b0236021c316899913260fe40878a3501e6113c8c880590db60e4c23a8551018518b625c80e704da03b40a98d468c57000401e84b901ce1a6c13680ed064e1ae417b8db086130c243ca4629860e14e2197c32f1f9a1ba20edc32703b5187e18c92b48bfb07e464f45f9acf600022fbc025189517368a380008407080c803428f851e52fa2e4d6b9000117162768e2e8b3b2064000403d8dbe00f22bac6350c6218e412685428a4f11b429345518a0e58a2247c4ef10d5119e09d963c88a71b3c6ee43a98946463a1b9c30716910db616b9176865710543fd43298dbe596a181c3730751011683f84b70d860c0c3a082e7066603ec27f84a3228a24a431682272c061efc3dc901d0eee21443af80450e261ba41c0854906d90c263fc81e285cb34ec1128f0e85b70004173869705ca038425f90991c9a214c92e4001800200f459e41e3875e114a0d9c21f1da501be21293f72af500f6000806f065200f4247405b9002235201ed617094e5ac401e805b0da64a9c97b86f50d1606cc18485c8836727244a4881b05c644e48a7405b807a0c9cb5885c5023a016c345905715de1b2c16787bd144216d44998931089e57bc72492bc80b704742a88aef0d960b3c3de90eb144100f625381b300b64a9c01e8a23060a559c12282e3206500f6253919109920b6c02d86d3036615d468f92970e9a0bf401e861d256e585c59092f70b3900f631a8631256e129c953961716421ac435490a325ee4a7ca1281611256229448e866b0079016e0d9811d2c2e2c84b5884a706562f040f18af100b644dc3c88abb0f0a55ec730815f14d10cae19384a72c5e464216dc4a7208243ac93f805b83c62bc402d8a228367129c8c884c92c2e2c84b588895112627244e586cf256e4a5c3a689bf0c3a18c431a82fd075e460485180ed12da0b6c07084670f9606cc19592a7048a2522233c68b2c2e2c843c292e502520f142278d9c8367260c4b682db0f961dec3fa87bb065606cc8b38467044a0ff22e4d05714422e8407b937105c6456a2a8d5410aa243ac17189ee8b8b260cb2289c88b3b047488294890f2a2aac4aa8ab2891f0004037898f091e2cea2bac4df09e214642228b2088d7111c31f4453882a48ea1dbc2fd291104e622981390f0a11ac1db432980de000459c832702b2263c7058e01065245ea2a8c2cf206d153e3658303059e568229cc2db01c211a2239c639252d01be000806f08e65b2cb598b3f0fd22cea239c06f000211ca261c8b3115e18aa1dcc59d06f1000e1dc800288d3567c23444739672439426188290fa611cc19782db1519130e59c849d09ce11cc35188e311be153c59f8241049229444098b3a88e71ce42614469a0ee0cbc238846922d50d4e317887528450b1e07082c6859b2d3c3138b3680df01bc00083531682054c9a996cb2d661becb1986cf1f5213243a584c5094e1484b3583272ada384493f82f90d620a5437c85cd0aee1b5c36c406f80de00045a0406f86a60004037902f06322b3459084731a3e0b34b6d8e6f2532187481782fd156e24b45da964b21721f24b478b9e859b40bc18c8acd0e0a1abc89996db059a2e7a239d02f06322c845668b3912ba2cea166c92d1a3e4a5c8cb861d0c6a18c45da90a3255243ac3fe82cd143d01be000806f08e5146e1188ed280df01bc56696db1671136620c8b2e895f102c126447386a600045908bb10d9e11cc257831921ca207c411906910862cfc59d85e3084a092438c92890cc112beb6d8acc88e7000459c44658bc61a4a1a9cea7077a0d4a202c5fd188d0d4e00086b2868b13b442d43318c0e1c2446a40a18c465a4201ec4151c59000601e8345066200044ca8353089e00049a991b716a200f400086ff060e028443894231665028600084ed0f0a166c83480a11c5e1a74043834d0bba0f1c1f58b26866300045a580e3066200f21a9c03d06a60c1c350435380020d4c54943c3ac56000a1d6c4af05390d4e01e8353075a3e2c40f87850922000427683070d461f3c122824905e6280c5a581710142021c9b143ad80020d4c01e8f8b103e41a440e908309da2d4418386ff0eae1c64a11873f16961774599861d08c90d4e0008b44807b00f40008b52868725a43958996859b1f4c16641b98c12111c62d8d0f0ce616cc7f241b58c0a454426b85508217434ca1440cd8da21b342fb405b9fb61cda000c0cd000200f408581b92d62145c02d969b06862a3a02dc0e32d622d240da805b0da6421c3ea41b9864e5ac40ac853d2556382c17189448217042c0dc834589da038cb1a41b9821600f40dc42d9891a0b0a0dcd66d16a9042e01e80cd0002042c4cc86d303720b64253961725ee49941d642d9892e038c276876306a61a2c8e38989128a017c171878c8373125c071803d019a000408589990da613b4b6287630d16471c4c88f8b103e1e142cd90692326265c4c4834d0d3a4a9409485dd0372262a085c001132e00f44cc80cd05b217e4b22868b159e042cb0b90eb06890eb66a0880310ce206c4da894f24ae26ea1a9c32702b227444a580e304b2) (ReplayFast.packedGroup 6 0x3f6c3c2812d09e22dcc307865f25e62dfa237c3111f8503f608e80fd20fa1e0c8b640fd861e03f21fdc15728e10b760008b00855f0abc16e83fb151e0abc16e83fb008e294a234c21f1a750fee388883107f30bc41a843a985ae259a023c2f1008d0b7610e82af05ba03e21d2c6451b8a0cd6312862f16f10b76000898705ba5b2c17081d485bb0384b3142af855e0b7419a8a8e8703038c06b4335855e0b745a382af05ba0cd45a44373a75a3d821b0c24916890b760ab82dc86a3035c076825a866b1bfc69880d686674d4c2609633176e2f1c1e48ba881bb037406b432fa1060d4216ec53d01ad0abe15782dd01f1015e20e805685bb0b74111405789421b2c02b432d80022c0a17fd0d725f90b760dd82dd0c964d4c0a982f70c8a383a16ec0012d662c1a16dc4a10dfe000431190cf06d61b2456d40578c460dac02b42d1a5fa2b12165c49729150abe10e81d5055e0e9412042af80022aa45cd8b9904931a5c070909910a61dec92f42458d3e1a6c5e4424180022c2a111c001130d08760008a8483ab000458441bb80022c3207cc001160903c60008b06808f0d8406b404589e6417201ec2cb24a9000601e913d000100f607c874300020b9c023859d10521f4cb4c80f10b3a208486b8045007a28ec8de804500020b9c2ce88290fa60c9c17c908f066a08741158ebd1e4e3cea01ec03d10aa12e2078c59d10521f4c00082e72d3203c20c4c6dd037503c62ce881d2106011400082e714b61b0c183903112521734b348a55149e1874110822d17ae029c7f08d24808f03c40c48223008e46f40ea4223808a00041738241064e0be47784047808e2b3c022800105ce062412083350f9a20343e487b904da128c19386c501f60bfc3f0868d2a660b4415580db0d161524129867b04461c4435284d11091088e17c829e83ab011c1b9803d08d22d220c4c0450dcd03c6193804505ea4a6c00040dd81da03c2022c047064e01140ac862c808b011406e800105e64a6a022c0dd008a46f4082818903aa000417390b283ab0004173908f05fa167441487d3066a207c3c2881d0f62139c54b933701c208ac114846f025a046c25e814f07fa029c59b4189808a03748de804706e62d240238539151d037606e80f980020b9c847859d10521f4c19a821d045208ac7a48d37275a3b1206ec03d008e12e42e48b4680eb05c40ea404581ba01d402281890e0a0bcc0f3800105ce00f411184e70b3a1d5c40f882110522b442cd87d304920ccc17e84b9264e038c8c485c501f21214719858b0b1e01644f58171288e354c0ea93f3278d088e06e8075008e2b3c0c48047007a0bfc5a182490b8612e20c4c03d28ca1a2c1fc84b8808b037403a82f300020b9c022859d103a420c3ab8ad70d860c1c8189515093624a4568861d0b162b2c303940c808b011c0228ace81bf05c41798692808b00041738047007a2d248188045097101d606e807500020b9c16e859d211e20a417e87d3066a08a411192031a6e04cc749407580020b9c03a8189033a011c000934305b6000425182e7008e03ec88382ff0f921f3463e832f0d1a1ee4841880d21ae2b0c06f82af22860b443af87e30a920e041fd418980020b9c0c4908f2db6091418389f48313011c000818905b72bdc3148a7c83130b9c07d910705fe1f2463e87b9158620e44f140dd8312167441487d300020b9c19a908f05fa0cb416d80dd04922b441d48171118e230c37443a98e120622196d6db03110b6e37d8189808e2b3c16d8047000206240b880fb0d8a0b9c88382ff0f921f343dc880d21ae0abc389875f030e162c02c81d4831303ec36282e7220e0bfc3e487b903120aba16dc0470dae29f416d8af481bb000417380dd00eb423c03a830715ad0b1e7b092d31a7501d600082e7211e01d419640dd808e00041738763008e00041739343058e09b45a484ff060e433441790750a9e0cbc49c893b0f921f3425b87030e0203743dc83a9101a149c2a48712858f000417382c7211e1dcc261830715f5130e00094e30b92130c5414773adb60b1e023800105ce0b1c3b1caf722762bd2163c0470ec62b041638bc28ec7011c16d964515851d5e2ce882100020bfc68542d18d8a0b443764753a95a16b42ba87528e87011c4c84737830e074a395c24d014e01dc6904125824a053a0c4c18913fd0b760238acf00021b1454782dd24aa2ce2384c59d10521f4c0009107048a27aa37dc59d10521f4c40f859b0002441c9c38a748dd31f1434046e7808e294a36bc00105a21b5a16ec2dd05a229f236bc32705ee3cfa366c4470c0a19ca35bc6ff28090e561ca85ba8d4704d4b4e45f9812a55f2122c2450bf1011e000803d008e3c6425c46a184823c3a28bc4ed09e22c82023c517008d18fe2cd834d0b890a0e96195590e59011e00080470c7e1a844c9828309ee47dc01e8f9105ce3d142c789888d4318fc4cc439381c60d120b4d2c90efe1cb2023c03d050612e4227925908fa11ec8db84f70e22000419386a10e0a1d3417e81692c8e20c4aab839301c60b9c023898a82d305a44b446a1850646dc4cc4693a39e47e21fcc4ed07f2000228bc307007a11a623484b8808b011400044698002038c1738468808b4a043bc90d721061f34022428385061b9c28b89970c7f054c316d571000118ae98f86768bb7112c1d045518c12)) (q (ReplayFast.packedGroup 6 0x3b4a030ced3062a1a32010c1392c1e01846768021041639ca323c8b71d323c3c09c821b1faa3b4a021cf0f0272079c7ee92870332010c19e44dda04e1dfa099c5cb0b06190418a8132847308e426e457d8402402a0dbc5cf040215940db44afa1a64114257456f88f2121ca09456188ae1c2c041874c8aa700045c8454d85ae2b82203c5cb0aee213432184071be5020e28387470105151e36795c089bb3d5c63583871ea112be40086891f1d11a62a6878086e703fcb1542a186920d2c257422b8ab208aa116c4091ede0dd4971422ba22a1372108c5611e59073630682a082730dcc7af8001039a08447878469033a072c0e48f5d18de195c09c818d19da07e412887a90f4e1dac3b793ad1a763c9c00f8f0f1ebe07e4b088e0506f61a5a09ccf5f04220dcc23481cb1eba151c7878657039231bc0ce80011ec204e41a0822d1a7602bc67680b703f209447ad87a9071220cc2b7413984220dcc23481cb1eba3d847af81cd0ce23c3c32b8f3f00022e2c2008d3b04563d3c8008f2f0aa605c4551827102721a4c4d24553800229240fc86c919d911a61b981cd244e0dcc0e68f6104c234ec7f985332c1910067b08261845a3c3a108c1cd042217549c6421184c23c3c7b08211039a3c3c7b0822d0df509867398f5f1e1e07dc0e680011492086403c8647000239cc7af8f0f03ee292410c8f61045a1b5a108c219045a34ec0578340839b3d7c6158c2906e6073432581f11e1e195c7ae81cb0af907c60e6864b1da600047af83731ce607c478782110cb2195c3278a491eb63d747b0833b0f4234ec7fe83150801073676980011ebe0dcc2348261033a07340e48f0f2d9a31bc1a087a11a7602bc6768073003e09443d3876f01160f1405b8f5a839b3d7c7698e7303e2084452a83731ebe3b4c23482611ce607c47878553039a19e40ec80bf068107360ce8001039a1e04637457d8abe153e029944e88d30004b668a490f421b5c10a42619da60dcc7878261284e11a2130c54f1e1d08de0ff8bec80ab08dc13040538afa50cc02a805286e73a6478783730c991ede0f381e08c9b19347874697877a1a5a3d0c1b31e1d04f624c813c8f370b5c55f44dda95a1d2a041c4dd0106191a3c6c0e324190dce112822706e634ea3c0c0210f351dee26596c28ef300045b642a7854e3a62029c0530b791dde2af883e84cb4fe41324773a3065a0211cc2391ea60e24634422f845e1dca11cc383070a31b2117c2391a3a08bc6934239847208cc74047739a723a541188ec68e9f175c3a747698e0e4c4c82a47638baa49ea3b0c5d51f8e53040f2475782c2042a3a1c00d000a01b22bfc5770afe1be2387c70f1c3e5424343829f25c11c4e28381d112ca507c42541df83ce077a1f8ce2b07e11c2631c824d0c6a18c42838575222a431c22b94348e0315dc2af85c0899b1a0c26641d383a6160ca5e4589806e00fc1f745558e1a431c9da81910635148e23c847b0b124b8a28dcb6d17062d7c9528b8a854f146c69d418d83fe161a021c3bd07c6082c7aa819d070a010c7ae865b0a961f7441a85991e7e46c4086935d1b65010e011819d03963cfc74c804300c21d9c3b487a10fae0d542918555031a3d8c15282a71fd63cba37dd4911a7519363268ed28dd306fc79f46e78ec236ca36ec0b71c21193610d8e988adf19342b746d79a761b260578e108d4b08b47b0454f8a9e3b4a34bc0871ebe08641e38fe71ea91a4e0a18e108d1b487c903467bac463d7232fc4f729a518b61108ed28c53203c4c745cd89ee47da163c21b043e088416345c989de1a722e1c99d0bc626a22cec1571c21153e1108f608a93000427884f316e102c6058935103d24e1229ed43f133904c627691291012200c22f8867026212fca96452796062c2434a8b0a895b00a4706449b9eea3ffa12dc25b008e0d4212dc49b008e0004076825b153d126e02380e12c9d011e02381e7093612b415482f48937038424d84ad01a65ad2256c277008d126e1578046891f079c15482fa88df039c06b43f986222f7cb7243cd84de331a1d2c6ff280a03a44304381870217942f38b7087032e4c2f48b6c85972d7c1a78b6c855f079c17a427783ce0bea122c0d320a103f604485e9091e0f349504047855e011c07e824514660b2c13b8a368597047441890d1145a00042938a4884ef091408e8a33095a20c2122ca5308de20c207ec001149229b451c82cb1061011e02382af074a091407e83f9152903f6279838104ed011e24d82af074a091407e8047168d14e6815923089370abc237824481fb038407e846f01ae40a4ab0868b0936011c98d8ad489370d4417895d8848b2a5c1d282af048a011c5e182af074a0914a6c8fc2848b126c1228527a6361346345902901ad091606b902907f2091224dc0e1023a0b2c06b849722fa1e1c86b92fd15f60bc4b2742cb8596035a1d2c2af0002126c1d28aa11702548480a43a580020e9454f84c3862237921d2c4c301da11bc070800109a2523cb588439074913460009513170d130e0008a852a2612e2258c31101ee0474000885d26e212c43cc8f9910f21b0c39f86251721126e1578001171e2aa424d8b9909862e6c27b948f2d6247dc21c8445172a2e245b28b7f07922dca261c00115520b2c5c4449b81c203dc08e800105c2092488193c51736021c3bc877b09ee) (ReplayFast.packedGroup 6 0x28400082850a622e1c8d58ade850b0b040508001038a0a1208bc2d3022d0cbe000897b0d2e2b62187c00115b6267416dc30f1bc90286160804504460ffc9a9963302a63e04209800105b602845ba8b5b170e433c5c140a185b6000407180a10dfe14742f181630962218456c832f16b1147624b845109fe000456882cb16be2de436580fb2412171216dc00116da2d5c5b882db16cd1186000855087ff5acc02242c1808a0b0436984a70dea1a2c111854907fe000424b902901c611844d443ff808a14c40008b870da6129c37a868b044615241ff902c8583011436984a70dea0a2c281810505824d4cb198153259a131428e435faab24a441af8cbe8d4b1a2c1c5462da586436c37943cf878e3c5a022c50b0d4a18b428580470d92088c352851701ae09ac02282ed079e295a36bc0890bd2493c95043cf8112038c58c834f021a400c25e880516a21fbc2f483ce8d93088c0228b268d4b01140ea4697823a0d12337c415069e5a446dc861d21b65564337415d800213bcab08a98808b142c12d804505e61c4441882ef04461a4c25c84f723ee0224071800102ba2bf2349c00115fd04361a78670808b142c12d8223008a043417680d716aa2cac52d85e904a119c60718c8d0b8904360dd8045821a055c06b86710d2a51f4022467184460434285825b05da20c406b826b16520224071815d1635043608680b7097104360008b87044600045b8800101c604349a996330cd232645b1446386d63f42050c0a117250b8625180e105c2118a2a8c22315fd11a68148986880313f41be422388021afc253847b26de054c0ab80010972088c88482fd050b37944c3422381c613b4000936f02ae1afc2538153088a13d4111811d025a1e1c23488030509100635f84a726de054c0ab8445087a19c42a880010802269a338c6710d7e129c03084b88d1b00045cb4671a6de055c0a986bf094e12e432d90290002149a334c00116f9196e00089a88aa30be46878fe50aa10b3631282cc8aab12fc38d45238aaa148a328c4a70df1134626890408c9f2b6454c8b5b01f60b2490d464d80022b12323c9752a22089a2a0c11d01ee1502316c2ef008d0a1630285c51a820d3414245df966a2cfc31185de8bdb1cfc3a086ff0d962b522e4c04d05811666331857d8b164182128c69504a1154e0718b888a9f125c07181108a83125ca8080e3273114c600089a089df00044cd43e181c60f846a644b189de400c62f88030976219c38c40a197362e1c5b18b7d01422dc2234c0e308d112be13183ea88d312c4586440785ae2b42200c18b0a4e40a21ffc11d10d21e2cad7812c87e329dc7c443e1a182326a1cac30b1bc90cf617482d315c50cd629885410d6a0022172c11d130d06a65c28b6116f606a45b742c78a564e92110c335224107160e28220851352a435c80ed1b49098611389a884b3089c4d54251a336449a113c0f7023a13b407190b122250886605897a83871b148df41b385120afa0d4c6271fad058e2f185c8827304747cc410d821a02de07180b6821b130c4d440b7892a1a542758460810713aca9640618d2a0962021c99f0c5e26aa020c5c70bd900860108f0f003e31bc000804100863a64a138f6100c23d740e18651141d018602080210086377c74c404380820084787801f18de00040d48a0f00863d7432d86dd1eb5010e00f8001004231bc78781a91142283450788a3008204e42ac86dd1eb6089c212841f1ec2282450585cb0aee406c1d88543080e434c10d8ccf07c21584769404180423c3c00f8c6f000234ec45b80411eba070c50786511ec2489c0d94041804204e42ac88b7185230ac2a74021804206747878c6f000204e40208f5b00863d7432d82c7008601047ad8f0f1eba196c00f800118de0e245af83ab069a2e2c01081390ee6154c0308b79082e2db41f1833d03162924917860f172501867ad8f0f1eba196c00080a7134a392c7084043804204e402181cb1faa007c00086c92cc9010e09c855900823d6c0108f0f003e31bc0008e99044e3d840218a4904363b4c10081d080831b74010cf0f1a761a9445b80211a7604e43d095bf07e208040ec40219a763c3c3528d3b003e04e41728e99039600843d08ff10185008679f8e7302c615dc09c85cb0ab23c3c0008c2b18521e84adf91d307e20ffc1148f4f2002020c3a387491e5e0f74a0f826f28360e5439284af053a22e200fcc6f1e1e1ba400f80610c8e008469d8341284e377c05b86768043007c0308f0f18de1a94020864b000204e433486671eb63d741c480210eda1eac128821f03ce3c9c769401f803e3d843168220803f08840ce80610c963c3c6378001027219a43338f5b1eba0e2479f81d9068215f40578ed319da0cf400f807304a21ea43d388330fb21dbc2cc96af011646c47aa810d077a1b9a110c0611e1e31bc69d86a51a763c3c1108f5d033a192c00081390cd23d6c1c482611da63fc467696110eda1eac915825084c334ec10f8f0e844304e43338400826703dc24e922c80c3191c0308c6f04c23d74787813902663d8432881c30002088476982c7a01615f40f384691ce504ce099833a80c33c3c69d86a51e1e34ec32381390b96160c114821f0c8201847a742618c8e0b1c7b082610c5b3c3c09c8fd50c5909867b082611a750b1e78781390676333c18a868d058e))) (q (q (ReplayFast.packedGroup 6 0x37944b5411589ee47dc7c887a307e2367ca9c8b0881cb0bdc050c00101ca045458482f3008a1c1427b82230141045619681150446039402281a90383576c81441a9823a00045b78de506be1504a8082fd16c201643c384a523ee112c40184c90b8a1d341a69672822b039400a8001008a088c0d484a70d9e0e6c0e0855d022a269429e85c31ee507060009633130d06a65c889a70d1a58cc9a981a8822b054c0e040e5802a1b7c0c580e5008a088c08a84f723ee083409a80e3044e379416b82fd22560cba106c001044e379416b8344822b03940228223041a457409a800104c2038c6f282d7050a0bf457291f70db65642072c6df002a062c00089872c6601143d1815326a600540008223022a1c4427b870505e640fc1ab851f106211f4aa7841321261cb4b3b868b08ee046c0728089048a179c1e88afc848b0004165867081cb000456d8b6716ae038c36282d701c904563498115048a178c1284245800219a41e48b62822b00045c9840715a22de45af869501c61b14072c0fb0801005612282af008a0454084828929e2005416d9273256e088c06b827704d6113c4dc8973138603944d942af8512045402284a70d9e467418785d8848b011408a8289002a0b6c08494f124e6035c08686df0d7203b41948244821b558408642458dbe038c12283a91b490a2608a8001008a11842788289055e12e42988a9f076e4672157c289055e04540228393094e464427b82f68727000455289a7202a40a411382fd295244ac7c4428988c2000400a8a49008a045411196b3051212e2157c6df09721184000801514920454022839300020abcab0835f23662a621c9c223008a045400080151492118436f828901da038c95b899f089e0bdc8d9866f09dd0a2607680e30212000481183f1051213dc8d986070e5a1a2c9618d9b069e193a08ac11501ae005408a82ed008a49cc1118a4d06db000498696b706be255a08ac001022a233c1fb411580022c241118001002a29241798045022a12e410682af823a4adc12680011bca089c1af912505fa0ba448b8b630d02284c224857a841b0474000912516e1045625c84610002261c07184950002005452482f3008a4adc22790fb02a61e8cab19633099211ec3a5861d055e449c404876507260b5c07d836d022a162c02c8679041a03221c9cadd2d222b62157c0010cd25a445b14277a05237941858a7e821b04748928646802b0434012801504ed091635c80ed13ad043615780158796005406b8393008a0434814835f0d1649fc1228b18821b005406b804524e60e4c95b810d094e1c7c1fb91810b1616cc44586a5112104361e5801501ae011493983930f3e091408689b28797005406b82ef0726011436f824509e24adc07183cb023a0d7c8928259013a2e721e5d27309e24adc07191d5089e055c264852108f61d2c30e83cb0bd21a5489388091006117c433855525410f2e4e29691136909161778245250900560f3804504460be48db801487270e4c02292b7049a088c59388d707950e4e22080d707260114939822308c71a54814898a88830e4c38883ff83ce0be21fbc045079f4adc12683cb894e3e821c9c46104460bbc5944345ab2a2b6a19acf810872156c93f86f90d7a412c220433386d2315a187c3371f0219ac37c42db8e220bc441840fd99a60f3c78e4019869e13a423140158a0613dc3828def256e464407e847508f6005400c91e72cee4efa0cac1952b310b06793874e848b444426480450892129495b824d066e0cd43a68681090e16ac6a141c19f0210e49bc8223094e011438f86cf1f5213243a5866b0736412c262966b24e60ae417c81c11f8e190c29585bf02e218820e2c3c71c4505a607d86c507ed03f638284f7232211ec8f395570c6a18c4813816881431c7c94c86af20321cb2022c2450142035c02280fd038a0d7c4cc4245814201141358b1c838b0714022c50b008e0b6c1608245008a028411182ed0c5a035c228830f06664db41a2435f823a0e4a1a2c11d1f02104c27896b7011210e458d86ff0bd21fac5884333808a0c3c7c080a101ae0b0417682db048a03f44c4834f09e2038c2e287ff100a202440187b10fde117c43395ef08720ccc36b816312c10cce4ea90ef13890b6e19980450142129c11180d709a20b6c5644333844603f44c5424581420914022430f82ae0282072c0d701da039433742c184d6028212cc11d0a7103f628580470142011406b80fd04b20b0413596b301c659fc20982ed14e212c458e42c181ae129cb3e833284b303f40e2c223165503f607e850b008d03f69a980452d6602840aa8fa9099609ac84b80d709be59fc20984a72cfa088c17681c501c6096407e834f2006201440488030fde117c43386d702c6295207ec0fd2d6d0966071883101122c6c1a79003021a201425e83ca838b2ca458786ff15922c9402b8b1e81430004586850b008e0114050948f20a202f416082590002088cb5082f3063e0714524835f061e0224677853d023a55ec3c18fdb22090c3e1878b20858317340504259808a5b2c050c0010142088c5b9804517120b0400089ab023a129c12c855320520d143458b650dea1bcc36985b915ce0b4c50a42c1800202845c4800101420ffc5ca822316e64d4cb198b7f07922d92050c50b0142011a142c0010cb61a5c5b140a18582) (ReplayFast.packedGroup 6 0x35c0118261062a57cc0d994f10e1a135cacc81ab0aee325c71581950c860a2c1439181046a11e4a13840b05120cfa0d9c8ad12ae276cb5f854100be292a011c1210142035c1768009008a0a0c14882af01ae008c5028ad50396265a011c0d705da01143c782cb0c3a3c9c0d980230c760a942f2824b0bfe3c72152cad10396264a0b6c4e10bca53347c540238d9e0bb402282a502da1d34981858b00450b2e36780451bfe4a5c33e83370dfa135c01482cb08260a9495c840908f20dd436c42cb8922144a157c04513fe2b3c0e58990854b09340b692e711e2107c46d41b389c21244022850f103e1e1414981b31f66265a0d9c78f049606ca149cfb313250a465298a3b189e276a141c121014205441414289817a28ba141c3171bfe1b3c9be870d09b6432437c85771b8e190a090c04502422c12119c4e50f2d048609086db001208cc1418b09210e09844fb898716060a2457e4283824208cc584800905060c6408286eb24da187caf989f711a62c1c14590e5103e20843c2859b0fca435c58195011d22171408d826b069a053c57e94270166114c1d3428980be1502130c2610dd509ae02f84270b260e42130d4e5284e58da090c04502422c120e5c2d3044d06ce9778c45182d0486004811f958a27dc6278b028013011400486db023e028418a95f30e9a1c2c38681ab2482048447641ab862a1b6c37986f9051653ca090c0090db6047c18a80a10e9a1c3438595f31bfe0bb42d285b5192e490432184c901ae06ac345812111fd06ae00d800b01d60d1c06b823503960cfc0d5930d26420e349f5411f80121b6c119804504d6047c1448b81171a13ac130804513462e04152819d04da05640718de52052089c2a0811d025a0bf434582eb0f0e418480787c3100611f45ae87d70b8a400c0d9854b1a9501768759547253e1aa43588d1f0aea0172144c26105050a168728e91103e2e1c0cb80f485072c0c985898684d709ac128427796162c1c57e84e50bca1992135c261023e16d42dc858b093a2c2c5838afd130e458421380f71dee45ec4118229047a4562130c0090632041493681890516539481196370e1a047c87593e6823f08cc584405d8a464a5a011cc9705da0cdc0118c7500520a4c6204023866e306a004c045004601740508b4701ae0114004868b023e40a44c8411f80121a2c06b84eb0d9e125c9be86fd0e2e21a43f991fa8013035c176804500121bcc81e85a50b62047c5678395132101760228b0500470174011814b8d163a4406b41218dfa2192011c05d0142035c01190eb0de640f400485a50b62047c09084e1276220747ed814b15aa201c4cb414b89c24ec440f90690f0a3ecc4c9814b227d048606b849114b2458440e8fdb1476201c4ab411f81ae1b3c9be831709b6431c0a7801b00160d1ca488ffd01d60a440d5405d85f2008e176823316160bb427381e711a22c244668ac50d9e127487280fb103e20843c2859b20d2435c5818e91227e038c2e2868b097e047c09081110252008c806871915fa0f1c02e4251808a2c12119c0010dbe02841198b0a848b42c4744423380021b7c05080611605088e88990af227d06a67259570827f074c33b40e585aa3d12050c2ed0142295c176810d14b102c617680b08143039405081a9027e088c19f8317132d088e68f82ed067e0bf49658e5f0826021c06480c52922469c6498161052a0a1c2b2944b0c5504fe0728151132e039409f41a9827e06a419f83171cb22752106c0291c4506a60a88997027f028498580d681cb039409f810d03520cfc17e8317132a07066f280d6835313cc176833702a20b044ca80d701c6379412c823d013a08cc1148eab0c722cca09fc10d09e62d2c08ac5e521ca207c3c290690e3212fc89f80d6821b018406b40e5808a2d1402280e5067e0c5418b8acf13220b5c11380d681cb01140a88991023a449406b40b1808a294a050cb47008b011405080b1094e0394069903e81cb028402280b10d9e129c00a80e50212467494b83370669039605884a7008a088c00a839b01620284253804523020a54345855b01ae088c28b871f0b160bb43679273002a055c135968d1f0259ac26284c908260c5494b883f1e4e1c4c02c80bb145e5adc923834f0382256a058c0a1002a0114111815701ae039427b870505de0bc416d83571bd2553c07682a91e4e1cb407380b1275215a49af864281cb0114050810d021253c408a80d724e603944ca4115808a0284086810929e21ae406b927301da04544eb8646822b028406b815726ed00f6362803c821b028406b8157008a49cc00a822305da045409f820d021a083430b81a8841b258c1af96b6835302241f0413f822a02841768223008a005430b80d704d649cc1b6813f035227541af8ba683531a548148992827f055ca7d411584462c9c05080d7008a49cc1118463165104362f485e71789039608682768143005402282230142039427b8115291e5b2c8fb8439027d057600081a8827f057428b919d05fa1b3c000813f291206a64d28531133e0f24277415d800226740e08b20822b039402280a1002a088c08a413f821200045518a9b12d62a7408e813e822b13dc8fb81090002062c07680e3022a0e4c251815d041a0d3c0d483f10506366a0d4c0e322560bf40d4869b00020b94827420d800208344ce41a98002)) (q (ReplayFast.packedGroup 6 0x127427d84270b1e43e4b038196825f00240bd82a3006a083a092c15100bb0d04004c04500ba002417780f880df38ac18d82c080bb000402e800905de261c08e88cf00de0bcc5248b03092204fc00482ef1606124402e8987023a139c1798a49024a2bfc95f957a824b00241778b0d00ba261c08e806f09ce13e4302812516122064361881f0f0a04bc043842d07f22c0209fc5f716022fec2408afe824b1abc8cf8125036901be02e84e700120bbc1798a49130e2c1c08e813f00de2bfa09fc3bd00ba0024177898709ce0482092c5b3233d0296092842715f9017600482ef027e439441090d703522c2402e8b0d237a2b149408b0280bb04fc00482ef03522c2436190e5103e1e1440e88cd11a2139c1798a49099e2b1408281ab15fe0224abd80a5023612fc17e859700ba053a0d5c00905de439440f859b0f0a18141448b028353002417792ab023e002417792ab13ee1abc2f5932f0de62bfc5818afd0b1610846f6413f80120bbc872882103522c3409f90d70316002438282ef16124a048118ac4835304fc00482ef21ca207440f90830f0a2c1c5848625249612fc89f818a832f114407185c510160dfc088413f89ce04fc24c85111046210c00486af05de0bcc5248197160e2c341218427253218743da419789ce04fc24c85111046210c40f8785103a420c00486af05de0bcc5248b070486109c030862529461b4c3318aff0b161bdc58184792a02071c25e84bf28122c0209fc0090d5e0bbc1798a4915fa04fc5838b0d024a090c87292990a8e208c30e90f0827f12a400486af05de0bcc5248b0721ca090c312881d1046420c42181250b320182092c41f084a2c0487a8afe80c3450c562405d814e2c02004c061008a2d1c02e806100122d52052c81d103e420c3c296850e7901760008061014a2c2c030805d247a07044cb405d80c2017447e88f916a2133c56a405d80c22b541768a5900ba05440d98a0521d6049434584130f1a035a092c13f21d502960308b0b00c202949198996814b035c189810509c2038c872881f0f0a04b408d916e80c302940308009008a2d22052c125032e02940308009008a318c37f8045168a2644361813981ee04e20cbc2ed00c20114529805d014a1bfc030804509e65b545a28acf09460c3416b921910da21c42c5906926d61c6459185dd255904960308260821b000448840b180022b82052c061014a02c413040a583ce0be405280610012011406b94d91bc902960f382f900c201740228991008a054499996d305fa2b3c94a887110e641a486e881b26fe1a2c87589fe814300044d54061814a02840048999021a2d4c030832703510186052800900c204360528009014226640dd805d001204740868ad70356035a086d32f16822c7481485410d16017c09240a580020294050810d0476261a086c2ed12ae45ec986947c814b079c050805d05f2035c2728f8b103e1e142cd9069032e1a742ee8fb30512262a050c001014a00242728b0d021a002458680d700122c340a8805d2da62b5c07181ab023602840a3847d091640f437c868b0b6a46bc50340a1813e02820d5c0fb10ae088c34582d3024b43ac50340a180122c340a8805d2da6028452d8903120e028c09290eb00ce0a5c14593a0824b2b5c503943905a608fa052c001024a1bfc05281ab1611029617680d70dfe1394af48a571f16029411a412580ba0494120428981c6171419181288483139458182f901c6439440f87850b3641a409485c50d3a0f1c1a682339a1e2bfa092c0d702a24ccc24896d305fa0bb437f84e504664e9c120868b1476049434e406780ce1b020f7c1e7028a205c0a6d32120424fa20a2c1ef1806308a09fc5b5052a04fa092c1e721d61bcc81e814d066e0aeca48812503b902960f38151029a00a414481451e4e36ac0528d148513079c342424190c22984434414d83ce053202ec04500ba2d1c02e8009008a2d2402e824104c10a1e00089a2848301740228b4305da090402e804514a60e944c84283a6e22612130c04501f10906022805d01f201740228b4300ba01141768a530d6e2184841815122865b4c56741cbab9e3e2a0b6c001173501760b6805d0481065697d8ad482db01745a6805d02da0bb452c899709ce4ec408e881f0f0a55ec090416d80ba00245aa805d2daa592456a414d906e00a202ec16d01e205b40ca805d09ca0bb452a90e5103e41a434e814d2466264a0a6c105062605440a69491005105b602e819502da058e00086ff09ca2c0c87280e3103e1e142cd9069227e04a42e2869d02c612f4043834d0bba2bfca0483eb085e2c020b6c6ff064e0bb40b681ca846b3eac34e41cb89ca072c872881f20d2058c35b812112ad072e84b811b2612035a0b6c2ed261a05b406b41ab8a4e41220cac0010012028408a800916190186030810d821a2d4a030cb9900c22e22050c2ed16190176000800901420bb408a805d14ba2b4202ec2ed14ba017451d411589ca2d3c08a8a5a814300240504121823a4ec440f87852a0203d2050cb0d158a2c0c24891b480bb43947d586b68013000400440238b6a0172004c009024202840118d1f035616a418a828b032906ae09080a10046355c06b804505da00241488d1f01ae01143c781ab239a0bf419b8de512f206ce16993d08357220c1ca88c28047002409082ed0142) (q (ReplayFast.packedGroup 6 0x435c052811f00022a8c97e8ad0823f02940c4803521ca208486b849d00020b4408f40a583120004583818900022c3401a8189000202945424105961240ec58140a58c4a000405280e1020a439440f8785103a420c3d884e7029e2c04053812d22da046c902873e829f189408284e7251e02640c882fd229a053a0c8d5c723f9062601a96d5093a439441090d703122b4497e8a90831300d4b6a8151023e058e07096b48253439441090d7093a4bf456994e315a9047e872881d210629d48a18a96821f002430480951a1e111c33c8101042a047c1ce80aa80c300044fb403580c204940008035021e2b14584849d21ca03ec36282d72072207441093950d161ee440690d701b646643af858b00b20a6c12982ad1f82061c03a89f6823f0024a7c410f8252049408f8001006a2c240828061161a043c0b1416b9d222c0a087c00116061e2436190e5103e166c410800909ce000458180e30b8a0d3443e828115fa3c6c4fb82e9021e162c8c4416380022c2458686c321ca207484188cf11a6409c00484e7160e0bec8fe85ef0e5e0bf44fb81891f1d04a68de811f806a439440f859b024a00045858b09224e12e201ac061024a047c01a8001158a204c58390e5103a420c357800922862c343829251108e2c0c2ee80e321ca208c42186af00024a6430e850b23021bcc254858b0a3656a432e4035823e1abc0308813024a002400081050da657b4a4f8b07161a2c0c8728e9101c6207c41088230b361f9486b88430c4a17141a6812913ee47e480780df006a2bf493592a515fd04a646986af048e09ac57e84a920c2162c2d785a30cc620040d982f8823f0184092812902c6000456280fb21ca208486b849d023e2c0c2da817101c648440ec4163824a00045818129024a000436990e5103e166c24e806109ce3a4407191930d160d348e38afd254a08ca094c129024a01840008ac501f6439441090d7103e166c24e800909ce047c58181711d22038c0d5868b0222099414b80590a6a4fcc0cd81d0825304940008b0b020a04940008163063204a45814149895215f2094d0e5103e166c27380e3093a464c1a6878522da41a400093090252046c38c8087078e05240a785dd0b1a2bfa0b1c12500022c1c0b18b0c80c3439441090d7103e166c125816b00c20004092800904ee46f48ff84b90322038c2e292a5069a0a2408f4277824a092c0008a490002149c142424b824a01840b58d1f04960cb40008e9110f6047a125c319059647320b5c24b02d60184092800104ee2c3458484b90d86439440f859b09ce000407185c5069a0a04144d36915f90a06a0892a516023a1c57f4277a1ca2084406816b093a0184000812509ce2c3458489f70d860ba43be86ed15fa162c25c810f85d2208486b881f0b36038c2e2810f069a4d9a0b5c0610002049400490e5103a1ee412592ab0d5e1cbc4fb88d3119e2c349bf8ac502d61372125c1250002292403090e5103e41a42cd878509ce00045868b0b160654d49b5869d15fe1774144419180022b6c9408b6e80c300040928b0704ee049403090e51042435c0008b09158a4a040c5406184ee0a0417d90e51046210c0308705049600040928a49020a1b6ca7286eb293e18740c8824305850bee3458e9103150b0e469800903660b0c17cc42515fd01860008125160e04940008a4921ca207c3c2881d210609dc140824b11a6233c5848b0d0d86018431291fd020a492c17e84bf0dfa06240c58e912d061a2c04481b315fd09de1258001024a2924004827705021abc169800121ca20748418b0700c22c32169c70525321cc485b86f2850300040928a4905022c1a13bc125001209dc357900f2bda000458390e51046210c41090d7103e166c40e9083093a00045868afd1606090c312842701c6171416186630dfa0e1c9144277824a09da140c32d21ca207c83487850002038c8b69405161509de00096a5050a1a2c379858b04ed092e1258001024a2c1c56289f701f60b4c05292831605092e1258001024a292400484e705020bf418c8b0713ee2c3412386250bde4394584881d10461abc84188430e7e1bf405282c3a94619848a08afe85030494082824b0002142458389f705022c2471980e303150a0600089f7160e091c35786d30586439458188211d22038c3f290d704d62bf42549061091a50cc9f98be4849700040928b0b024a127417c8001149200248b0881f20d20a04125831905f5092e5ca8a1504963c3a17dc001023d0be628580091e9e00847878e11016608a469d428180021adca688a0e84bb097414042f78c064e3a17accfd19c61b8c68042f3a3623cfa177c14b21d50706872849d0d8a40e43458821101a0b5c8cc858b03810886325822085cf0b9c2a642ed892645fa0d4c1f903510bae004949a85c70a847c94019882a00620e1c2d703850b6e171833c85ab002424740478012011a165c009073d0aee00494ca855f01141a042a580120cea151c0d70a610a7e0228442853b011446a429b80120a7a14bc00905450a56004829c8523002414d428b80120bea130c00905e9090600482f6847f0114855423580123fd2111c0091855070600492d6836b079c9e941b38012345a02dc04500b506ae00483ac802b005419841a9a12a17f20cbc6d1230905ee25386ac827f439441090d70fca203440f859b103a) (ReplayFast.packedGroup 6 0xd41a08157049600d41a0815713220cec18a803504ca0d040ab8bb10502035c135812f0d1606ba140c33b05fa522454742778846164c6f642658682055c01a8b470682055c1a8803504ca055c125c24b1691099604a833b01ae0c54132817104d50996132801327ea0baa135c33b05fa04a6094878e84cb101410c42558b36400c591424b8dfe264444f8b4284671bfc94a88110e7d052e0a5937083a3486443b899120864dc20e6c035127d072e40093c08383073482581d2819f067473f80ce8377070c2c5873682d728641a78a16825f05c414b816b27ea473cac6812f29ea51da017c297052a473c15a82b3056200bc8f141b38caa3c1a0d5d4bd0b7654c4a75419b8b4a57320caca3d0df106464c8811d09463e720c4c29705d61a2c0078965159e0164922416b852e035414a414f93220c2c567414b81ee1e4c86b854e8293011c19c413f861a545c4e9412d8d8a594a095c52b02ea0bda094cacf28822642052cb45169202945674121968a2b3cb0e8990822b0d845474111881610341ba9024820f12548ed40e5a6fe0c343e09294814b4dfc18690dd10e6486204dc62f071d01c68f090e480cb421c2d98106806b00d406b930b000600944cb8065133201c44b4810901ce1a7ca78934712f220243b2906280e3000c0328999004a265c15d897900e2265434a903880e3000c0328999057625e407182ef22a62512032c003004a265c03289950d2a3a42032c003004a265c248931112d20a9417e9161274e038c1779085104225e44a2847121ae4cbc088805f131100d603280d700e2026c001803519ba0bf48bd89692b56265201ac0e5023a00d40528a94806b0c0401a40e580060d0a04dc06500e2467417e80d701da45ec04d407180e2002406b8f8b103a3f6c8e5407181ae000c7c5882121ae01940718071132a570c744899723a225e2038c0d700063a4434580e313263e2c41090d70fca207c834859b0f0a002424884e700e246044cb84a922da50144c4895704d6251419d8171062a06ac14b80671ba1033e2c880e480e31b3c0049299233e1abc8e891a10aee4c4c16984a90b7e019c06f406581ae019408a8071019e072c5a995ab152d033e5a595ab152101c608a806501ae09b409080cf169e2404482812906f63e2c41090d7103e166c3c2881d1fb6047424880e31d2203dc91896830b8a3a24719807082532d3c06b8f8b10422c742c78e91027e1b848c440cfa4660452038c68f02225a540389611004e1d9c3d6875504aa033a090cf8b103a2d4c0748b4a822b019406b8003132a266436181152b9225a208ac003132a264c06b86c30006139c7c580e31d224474ad1813f103a207c411868b0d1e1a644cb89451312420c3c2859b1086070403585c512f2189400184e7249612fc37e87030256009c08a842501120f1c4ab859f0cb9045644288811106262c72a856d0365019603280d701da4c2c04dc0031f16207c2cd896901c6209c4cb8d4f01a636ca032c00901ae000c0328f8b103a3f6c04d91cb1331026e06b80031f16208c421881f0b3600243578571292617748cf858b0596171408a88850136048430584f9085e11e43988769081104861a680090d5e15c431484a906de10d491f8927220104568bd82fd25fd026e4c9898d083e43f2032c00300ca265c9198b5480cb035c001809b1f16208486b881f0b361e1440e8fdb0922114427384fb00ca266408e80f72462038c2e29683022202648b6808700b21f1c06183bf085e2caa032c0d7013604540a5923300063e2c40f859b059617141a680e31042435c2828491110a04841de862909520dbca609171086a37cc03483a1128a0164032801d0b4616bc8a9811108b225e407985bc8243000c7c5881f0b3617141a686ff20d2139c4c5842f012a0fac2ee87188137035c24880031f16207c411859b108604a404d83bd082e04844cb8b4d01c62d5408e81950296171431188450bbe0f1c0a4865c8243000c7c5881f0f0a1244228812113320474071916d1ce1048624884510006352437f8993023a39c204dc0d70006139c096814f013604820a7c0031f1620747ed92f31331026e0f380031f16207c2cd8785103a3f6c136814f11e623bc4c980e31d22171408e8f87246203dca158691004e026c70280cf0f5e1dc20a7c6ff09ce502425e9308825b000c2738115024304844cb4115822a035c0018f8b103e41a43c2881d210604b452a90ed12ad04b600186b7052504a60018f8b103a420c59b898d166a43b4598411f8a6e14ec320813a820b5a4494987b281ff3db470140a581ce1d1482f4035a1ca207c2cd91271525000e052803500060004082403581fe000e01a8003062e4674052811f2c5a04a208fc035000658b454a831721ca207c2cd919d1526449c06b40a5806a1e94001c0a5000600d4000821d020b1274872882105fe2b12052c003014a00040dd811f020a038427380010da604b487591c713ee2bf416f805f090904b6000868b02d5047e00180ff806a0872001c035014a03fc872882121ae127497e96d5103e1e1440e90830f620544001802515ae2b54565882b0dfe18bc70084bd0e7e15cc39d40ff806a0294b6a81510006009454b90e5103a420c24e8e3d0bda18bc55a91b514f1000e21d811f091203fc001411f814e424c1e140a5893a062401a90e51042))))) (q (q (q (ReplayFast.packedGroup 6 0x6c03b80d70002246448a890d12161a546fd890901ce056c0e840e78022006c0008919027a2454486869501ae242c29f852f0d6a14ec30890d51225035e1de8077027a004400d853f0a5e1ad40738001121a035cad588b900123d8a073c13d0002245206bc0770036004409e800101ea246434a891480ef043400dc02f029e004401a893d027a24dc45e80d70a7e14bc35a800b003601dc00480ef117606148b280e710063574098886703f61c5203bc011006a04f449b88bd0a7e14bc00bc6b51ec5004609e80170002004449b8035122900460008017002206bc08f810d1112246c40c811d103a3f6c07491491226026403b411f802e06bc017814f006a009408f8935027a093429d85370a5e10bc21a89250c2a4fac2dd81bd0bce022467d4017835e2fac27b8011265646cc000812e8023004400188ec802306b4017814f049a002c29d801b002e14bc00884f702aa4cfc28f94550856185410641b185fa1d3436d8e38835f06b4ac2803509ee23b20d6c00111a504be1268437054202648ea890b121a2424444923101c604ba09ec1b1005e005c09e853b0a5e06bc30a93eb03590536017814d029d06be0d8802f027a09341a3853b0a6e14bc21782a1027619040e0861307d602bc0d741c189f256120d8c13d049a06c421781c1291e11520e0c24d036210bc15080990692071c0e641b1800206c40e0810d027a244c485890d084a000c9778889103a3f6c0e980e91235074e0018889205e0bf49b841d192362464001823b111106c60e0824d03620a8404c80a7039b00040e8810c836307340e0810d027a0934209843503620264053800103a304cc44441b1821a14bc29d86110002244c48589091232178c25080031bfa3444444822901ee06c20e6c1c1021a000c0ac41c1827a093429d852f008a10e4a4782a1027618447c080af275a014209ec24d1a3e01dc21d872b013204f4b0b84c1291e0004485891b1112246448684ff023a48c437f824b0f2104f668f872b000207040e6813d01ae00d42618898827b2444444831101ee08ec09e41cd8002347c0e6891a827b246409e932b121507060008d1f0e5657fc484891f111a248c012823b124106fe409814e83770e0c63941af805e053c008801b002e002ca2a80290a7614bc68f86131c4506b60f0802f029e002c2978051145e00240c241ab805e0a2a028c051042a053a0d0c20523dd06461ef90f28313085c71b814e82d705ac182943682d726641838986829f053c5298001261a0abc524414f800200d4524412989924442090cd3b02863d3a08bd54d1f2e443a08ac00116d50376001890e819f00040018b04814b023c1da8eb280ff01fc7fd4067a3da111cabc86790b5a4b8202fc1f31d5d014e2508116805f00d401e8053006a017c004803d005e019c0d080a5054a4cbc17e80d722e6038c4c88b1526e209543c840a5807a017c01a80670806068463180df03a22d12033c05f014a04940048035007a019c13580d6814b00d401e8b4500be002406e968905fa355c01e8035022a1bfc9218acf014a21cc4ff880d21ba033a08ac0351aae037e01e8b4881bb00d401e805f168a053c06e878f02e2062406d8191159d03761748120819f05c40674067805e017c004834102e216d40339460819f06ec8cc406783a650c202fc035007a2a3c02f8d57006a096a02fc03504b600d401e8403029e035c276826480a700bc0128b46807b055c157402f822a0bc401e833b00a6017c357817101be00bc033405f80a6045401e947102a20fec01a80cf2d4a264408a80d705e20cec17e83fb006a06bc02f868b01b9033e08a8053019e045401e80d705e20cec17e947102a20fec01a85250d9e4b6402f896f130a26dc4d782c901f643fa02fc0e3202a0a049b84053822a0bc401e833b05fa51c40a883fb006a04a48e880d700a63edca49919f204e468c30685fb284a333c25481ab26e2430c0a587910b3617140b581bf00be06b45d28ba30c4a3a2a029c11528e205441fd80351322045401e812901ae0bc401a83fb01c603b419d82fd202a06bc861814b157a278c3458059048e06b43798bcb17ce35849898052835727344a589b704ee26ba094c11505e20cec17e947102a20fec01a812901ad00f608a83fb006a2d1408a803d07f600d40e081ab1685070608a82f10d560fec01a89908357068c01e811523a20fec01a8b4883471b0c36340dd812a183c9358fe5043100f608a83fb006a2d1408a803d019f0bc4a38833b02a20c9201ec11507f600d4178962d029e035c01e80cf01ba273201ec03d022a0b2ca38870505e205c40d18965017e02cc05c806b054251dc0e081aa8347003c9f982ea819f035cb1680cf130a4bd44f840cfac5a033c16b81a281bb4bd4512403d822a0fec01a8b45022a0bc401e86ab23a20fec01a8991151e318c170403d822a0fec01a8b45022a0fec01a80d701da00f4567828501c60b5c0a88d46807b035cb168cdd05fa037401e82e11309037653e879b01b90a169a195c914fa2b0c3cd8bef12dd0a065568aaf025f1e743c84115806a0454023812e822b04540978045006a2d1a08ac12f0012042402281150d9e46749be82fd006a2a3c2798265a912264208ac12f0012011401a8114825f5a2c097416f848e05ba125c59b0f0a5a0c37785c4825f00d41a08157168e) (ReplayFast.packedGroup 6 0x28c2e985d1015100d604f80a302c2181401a85b501a205dc00e81210de5034604f82630232181422380d0806b027c13181190c0a111c01a80d1a69a0abc01880d0806b00d40f383e3015e4da499e84aa83cf027c0048263033b04641dd410b85320a3c9054035813e098c08c85650146111c01a80a907ae042c0a7c031030a00241dd412185323434905410b814600d404f82630bea1edc2238605021602a41eb80d08217027c13185f50f6e111c30283e501a303240a883ff077502a62848fa502c20074108810a806b17d42b2816109ae00d485e93690b6e315c1b881b50c92577a01ac4470242135c1318161006a199c14b85a117ae02a40ed808f013e030a01ac2630aca111c09081850012058401a81db011e027c061804d116d00d61318565088e04840c2800909b6135c0b0850901a202a40538bd7028e0ad401a83ba81a3111c09084d30a121614068412189ae132401b810b807e0fa2068c4db09ae13240eb8fe525464ff430d40a984060de4266403580120f8c01b85f50c02199caa3810b033a0f7c87984d307ae1814131864b015e02e49b481d70e12160c101867f0d0e1a0c18b80eb001e03449668411057e0bf401a832105e604847aa8f5d015231ba01ac03501be2d120a4ccd9192209e468040f181e200d40a4407f83ce01fa033c1e700cd04ae095814e864711ac0a7402f805e053a037c1e700dd043e087814e8583079c160431983ce512218bc1e70e1d01d603a814e862b17e40a7405b80b6053a0afc15f029d005600a814e819b03340a741b98372053a0a0c141029d0c4e2bd814e861f0fd40a7430783ce48e2182c1e709650c060f390c482ff079c0bf41fd83ce07f217fc5f3029d0bee0f38f8485f3079c66842f783ce4f82178c1e719150bbe8b9814e85d7079c5f6411983ce046216ac1e720150b4e687814e85a3079cb5442c983ce4a1a161c1e7192d0aee0f391ec856b079c2eb42b383ce4d6a14ec29d029d0ac6a92814e855f079ca6f42a583ce205a150c1e7294d0a5e0f3944a852b079ca29429383ce3f72145c1e71ddd0a260f393e4850b079c9db428383ce4d72140c1e70b0d09de0f38fe284d7079c7f0426983ce20b2132c1e71f8906be0d7814e841308240a7417382e6053a0c2c1e70309081e103814e83ff07fc0a742018402053a0b8c171029d06060f3818084c718240a7426183ce185a12ac1e70c31025e0f38096843308640a742138426053a0bac175029d0936301814e841f083c0a7424b83ce184a121c1e7051508ce0f38260811b02340a740918122053a0e5c60f029d002e005814e834b00045c14095812a053a0a4c03d168504fe27b8734827300240764125804a0222032ce0d1b9e07dc6fc405d807a2d240ab8047007a04e42238125005e053c4e7896f112e019402e8f0f003e02e40598e531a7601344314139805e053c023803d02721aac5a389cd0bca18941218f0909363c2a09cc03d005e053c09c89d1139a261435b813f034a218209cc02f029e00f40a8814905fa2d1c119887120d21adc5a140df806a037c0e586ff0d8609341258138849b049401e89908497096c00492f0824b049412d41cb807a2d1a005c00b039501960058064848f002c2d4422b801608aa116c00b0459090600587568477002c9ec421780161d62085c00b02150856005875280b7002c02d40cd80160332108c00b04c50816005931e8407002c2c041fb8016434a0f9c00b0d01078600593b283bb002c96441db801647d20e9c00b202507460059240839b002c38e41c3801620020e0c00b214506f60059114836b002c86341af80163e3a0d6c00b0a850076005801c835348643e081c281bf00d406f41a59fb6420c94a828282cf00bc0a782d50681056e00584ae82af09b412d4155800226720a6c1ab048103d6022800101ea283209dcc5103b6284207ac00101ea4b044a3410d981a30640f58bd8811304340178009191604ec017814f0052022209ec13d029a09c40d48d6c829b320c65c413d97aa07b40f98271198d04c6607813d04e204c209eceed19ae07ac75b408982760224711413b81a606aa098cbd51ae901ee03d8eed03ea335a086c10d023f00bc154828a821b047c0868009005e05fc7ef90c52885047e044814c821b0224017814f021a28bc004802f218a159a086c10d005e02240a7828b0e521c84098813b023e2fb4017814f025f01ec0978d5e823f00bc0a781311fc2080c5e8811f27b904ee0178fe117e62fd49ee41318262080c09d813d03f60f34664413d9dda09bc77c413b83ea304a098ca4104e904be13881a4823f2fcc5fe8bce821b3554017800902260772044c02f0c2e0aa43939065001202241349507000e537ca214089821a00bc0a7861705521c9c044808100124d343f8846f11b904360228035164503a6303814e81af000406b88ce81cf05940b094fd26c2053a06bc0e701ae00bc0a782a902c2059c040872702ca06d47778d9304de116c9f840e78356035e45a816102ce429a03bc5292795006e26493ae802f3bfc76281ed1e8d0046005872f042213dc2538578801700040088017123200bc0a7801b008a0934005853b0a5e10e46f48157054204ec27a92391fba186464a40178036005c022813d09721a542ce8914802f006c022853f027a14bc00880168037004409e824d0696)) (q (ReplayFast.packedGroup 6 0x3ccc13c8dc280ef113c33c4063808a197a00ec03d094e018c35f817b073649fc3678045003a58cc0a993531f52132494b875d00ee1af404686f90ec60544b668170811b06440a7401d894e018c35f817b073649fc0a386cf008a06f407984390a32131c26484cb2a7a4a5c31e863b038203b418d814f1a1a0424028803705ee023400e81d301b104260a78761046e4eb4061840b09121722079c1bd05fa129c03186bf24fe051c2838001034a1324269870d021247dc0e0819701e6057496788a7160505760ae8154834b000425380630d7e05ec1cd927f0d16011494b875d00ee1af40d28155134a267c15185c302ba0ebc20c80e3092e488c2258dbd010e0a6409041a5837a0bf425386bf24fe1a2c0d281c7034e2c820d2c063058a06920e3c001037a0bf49b88795114e1fe494541bd828e07320bdc4a70d7e49fc0a380630d9e011438284f702f64a6435394d3059215fc00541b98ff20ff20dac9a5218606920c8c5d50b9607c20a8c063008a4a5c41f884d0eee14ac0a7414781ae05940b08063094e011428680e703e206441cd40638982129c0da81470bb218c48ce92b7008a141c22796b32bde06e48c892a7098a018c0a882a700de079404687430185054605794572c1a05420a3c147079d06e6367844f2d66555491a41b58d9e421a091c311024506769bd8158830319b4a014029805253ba0becca705d6496a0bcc5590ced05de13582b5202e344a0bac119000a57c20b3c001150a059c017804702ea0bc4b66934d077505d6017804707da00bc02381f1024202f403c8284827711cc26b863908764bb4233856f027505ce226907a82b7138cb284151ac3204e20a7d38d03e1014e07d8052827f011409f41478596035a0a1c52d048104f636a8560827708b411d41398776083a08bc09d0c5e045a091c309296104866538218816f585c25c84f523aa048414f8b0b024602dcb0b84f523aa0752091c121024613d4b0b813b027247545cc413b824613d414f91d502d904e609184f52c2e475409c80a1023a449425c413989ea43ea098c2db13e5048e14f84f5222241e423d91d521f6011417781212c2e12e4091813113525584553811d01c6245c276847d2052379411382450d160bf48d88ae50ea20b0412e821505861c0492d41318d2a11a2091d617024212e427a90fb23aa4adc14f868d16f6269c27980e3013a0962090c04509ea444435082ee823f131c42c411b886e043a088c17304310346068817c821f103c2068479260103fe12180ff05a2001400482f7008e0a0c39382691c8a04c207fc10f0bba03fc00482f7008e0a0c2b482690279043e1688005197603fc00482f70506011c08881f9021d04461458046821f33641388c90821733140f68cfe820b327471181f91c0103fe07f8727048503fe16880051a26002417b8c0e81bf000c57040d184da0b7c09d40c785aa030a054c705061d02968a88300814703fc705409f8cce08aa03fc14d0412011c39381392885019e1ee83d280bb192c00094c7083e2d9a023c11f008d012e1d78c5f0bba0412023c009043900d67a68ec703da3c02007c00f0006011c01a804b085e029c1d881c7217a0dd408886410b963f941f596cd0129012e01a800f0c8900d601a96cf001e03c40008003171e012c0238f6080971874311824f16ed00d60a8803506820aa40018156806b04d400180df00b9003e0078095006a111c17f80c2801f00d4223804b0c0a003c03380c2801f012c0b084470c0a029401a80a303b601fc05c8055018e15ac007809f0385003e02580c70576111c30280350146015495583d5069a058405281db00fe02e4043829f09f202a40078daf1fca16dc18184770236213c25c40c7888e012c3028035014601540b080a503b601fc05c84f91d0e0f9c00d83b3018e1cd4ac98009030a14a42af86490d99031e0b082f703ba027e2d081430d99015627c8277030208d400d94b6809700d4223816100aa05441b980c5018e012c03fc447006a028c0b0809f028e09dc03f877a80ab111c01a83ff00aa48ac0018001054e160c2b180c702a62c12025c04b0421027e22380c5011e027a02ac03501a2023c1218d1300a90346223803501860a5c33b40a3806e00c4061409f86e61352033d57904ee01ac7f24035813e019c1318119006a13e4051815107fe0f941dd40a3813e019c1318119006a0f942b28447029e0322033c03500ce13e412180a3015e55e402882771fca0a4c15b40a3888e00d427c8067048619d414984ac80cf0b4c7f287d1013e028c0b082d3007e007401a8fe50ad6025427c8fef00120484028810f238e06e42ea81fa806b00d4033800700fe034419182d3012a0ecc7f780092c1a0142068c03500ce001c03f84470302157c33c407f8aca06041314067888e00d40b080a30422027c00e803f05a60fac1448009013e067201ac09f0146111c0b0803500ce007401f815a80cf00d422380670ce6157c03f82b7000e06147f282d280ff028c04f803502e205dc0b0801d0246142422c807f02e2002402880af0959019e0f38035014e027c051844702c20344033800902e205e40bb8293003a014405681430c9206b40de81b523fe097c085868882871684a8e4067888e00d40808035088e03440338175014e0584324867903e649f40a1831483cf00d413340d1813e) (q (ReplayFast.packedGroup 6 0xec4b5d90f308f2102c04c80af24620fa431f8790807300e4059875a807312941b78069074600fc01c835b06ba131c27b92b928360482025c01d038e12e400f80b703a61a4c07184150095074e00f92b7160105a600f850081f3000400f81d3038e2c2c00180f9003a054c9a991bd047e07549b78b01158a1a2c25c816915fd020600f808083a7007c00181c701f20004388801f26a62c0427e801d03aa054c15c84b90a4e2b1407180fb0d8a0b5c1be41cd803e07520e5c247018104fe345813e8393007c18e41c78002071a041d0690105071e00f8afc838b05c40ec4061803e01820cac66d00cd02d605a80a5070a03fa085d27d0329019e0858067070a02220c4c01f031103060b380ed01c203020ded1330c6a18c40e041bb803e000c08a41b3803e50f20d5c18700e9069e00f80f8834b007c190403d8636007e01e801e833301ec012418d854a053201dc03b19a5001e00382388223001c088408d800e02320c4c0072701061600381a4828f001c0a34183800e0c120bec0070cf500d6003803482f3001c1584163800e3c1a073c00701cd04ae003812a82b3001c179414f800e08ba0a6c0070775014600380508243001c0904149800e3d720a2c007029d04e60038138824f001c6734125800e309a089c0070e6104360038ce48217001c7aa4109800e3b2207fc0071e0503f60038c2481eb001c39a40ef800e1cca06cc0071eb103560038f6081a7001c73540d1800e3122065c00703e103260038da88183001c6d940bf800e2f3205ac0071e0902960038c5c8147001c69c4095800e3b1a048c0071d95022e0038c588113001c7ad402f83f2019200fc007003e00bcb6682eb034d007e003802f06820a941dd80b9003d01f6003819900f90206000800316ed01fe1d895c48043001c010407d800e072c04a818880f7001c1f64073800e069c0c696cc80cf001c6374065800e3d7a02fc26104aa113c0bc4047800e032a022c0070331010600396cc804f001c3974025800e05f200bc00700c9004e00381a6801302747cf4007800e00bc0008185000e00bc0b140078466005c0098009029a034c0128089004e017c0868bdb018203240a2872300ce0abc03e8007024e58b40074027829a009c020872700e5009e0a680d3002600249a6820c802f009c02280b9002e00b4023800901de03540514045802e009c02380b92831005e01380130012081c9a68017004e081c004934d05ee01ec023827f011601fc0048027269a081c17b8045008e3624040828a8117011c013820700124d3417b807b04fe09cc0228dc31e6602061ff80d51f46029203fc047004e081c004934d05ee01ec13f8273002607b46bc810b1d75009e0228027002600246628ce300fe00c493e8cd3043632d40e494dd0de6034203fc02719c6011c0048caf04f609bc6488cd901aa3542022c02700260024023802f008a338c03f8caf04fa09ec1378d011922485406a8fde80ff0114017803102250116022802f00124d3400980b9041901ee0098ee51efe07b47904045808a01040174045808a01ce023944301fe0202022c727035501060098cab00f632b2013c027010e004c0a28027010e004c0484027816a00c40048109030615147f794dd010e044c03f927d0082009c07e83c1029202fc0e24027800201cc03f802f008e01140928149004e022c3b887750fb220f41aa81591ef2164c06c80f482b3011c2e3865706b23df2092c07300fe3c7478b85c7004e022c0a687750e2217c2020c087001249f40188113005e01fc0848fef0002049405f8e010082385a092c67907d60f045b64041816a00c40048109030615142948fef010e044c03f802700820f1c1e080bf1c450106039808b0eea20f410d8bdd00823a7a05ac031001204240c185291fde021c089927d00263abc0928159016a34a411285631d0505660098eaf1dbe01fc7718657005e021c33c83eb0ef1042600981c902123abc74182251a5202cc6fa41258026021c018811300fe3b8c1de83c5078e3b741cc8eda821307240848e8d046234bc0598e0082270024157805e8213086c0e4821f1a4602cc6f0407b802632ac22d8d9480bf004c01d8f1d00be334a009c013005e0114067800901da0114009802f02b20424023401384660a940a68009024a13e40d982eb1a26004c03d8fdf05f21cb203dc0470012044c03d41b384d60aec2c483ef00f20a82092c1250299058e0238009008a05640b1410981c2353a005c04502124c4c005419b894e066a0d7c5cf0495069e01d8f0e830b000c12841499ee6195c7b8412f825e31dc7b283871ed104be0978c7107123d9a097c385037504460888659036504467ab86571e09042e146954881ff002460e409180fe084a03dc07b04e90236048811080774c8408581f903d63d7c771804701fe3dfc097803b1a7a0232097c1f91ebe002407f8f7f008e07ac77181850a5a398c79982731e8d042e990810b19da002402380ff1a0204bc0c2852d1cc633641398ce2825f011c01d8d3d029101ee09781f503ee337c137807a802303fc17b8050801713dc253804503360044353800a834b05840b281f0832f0f7c130419180020e020bdc3692589045e188811682bb3aa43a04151a04e06ba0a3d6250522059a084c6d30ca103ce25486f1299e070202ac03700a903660018a0c811b) (ReplayFast.packedGroup 6 0x19402f802900da01cc17d8ff100f901ce033948f0052017c04a800723ee54c2033c05f01e200a403680bd07be112c0cb905105f6071c0e695310b1e0522032c50300be00a40368161006e159403280bd07be112c0cb905105f61f6c04b81c7012a070c16380851f05019603680290416017c078800700ca169c2bb81c700ee02d2032c00700be00a403284a5094e54c2032c02900be1afc92c8260808f02d4045804701220e140f480d280bf00a4036805f038e113404f819880530194036802900e602ac07881110106024c1b280290156019c0e340ab80e600a40328021087a129492c819080e700a4036808300e6019c0cc81c7013f001c9b48294805300a4223808380da01e60cc93ff008100a603680bd013e020c0bf80eb012e01e4014409f80da00dc00b409182120e14048406d80da004a04ac4f7004101b60a6806d018d021605f80fd070e0492036c06d00421114a0181ee80db021404a844d00da071c0cc8fe700bd025606182930ced02162ac85cf05aa030c33687db0107111401040778112194c06a406f89f2099407a406d87b219b421f817d038d017e0ca817c800f0eac00381c6807347dc225843d094a00c401c405b8dca177409f404f80020802024c0f901e25824067403d8b6644cc36784a9032606f435880f30a66085a004cdd301f10016018844f000a11e402785210092002401e9325072e01da024c44f0062007425a867702e60ee201ec44f000a11e4290804f08fe121c24480310a060024992866700d6018424681b7033d00162278005007a3fc433a403d800a00f402440518002080a024c44f0cea173c227960d018900f6002844f007a05cc33a86770b9e16d43a181e4807b0014004400d8456079a004c153089e01640b286750cee17742e7858b0ab200340748009013e07cc0f2874302520892004c1cd0062000425c814b00121a540d94009816e00c40e680090972052c24a80e709d20af40d9400d889e19d42e780b703d6017a002c04902a60144037844f00a201240a99389000900265908155000207640fa4005803a073431a85d500b200c405b808502ca140c0f2800d000a4fd403681f300b606b47fb803d08ae04f428a94e7040a051c35c80cd02e201841e08b21092a020c0008155003e0024104408385d20732036c24d0626050451f812080a301242ea80310c92077c0a9861d089e016408085dd01d2014428a857f0295014691a814a8093113c9c493ad018900ce04188708063034401980310c66051201ac0e3190900c621b8031006a00cc05580508063025426384370092102c1bb803080930124018c031015e00cc21b806d039e19e2057c035012a131c0199271021610ca01ac0b7012a4a44263803524e202b4aa54035838e025405b803709ee137c95b850b26a600d418380af211a07340b48155014208bc151834f0d861a548f5825b0b2a045a01ac0b727fe10dc04a84c7081a102c24484790c664d4ca0b84c500664adc2818679034a05ac01a814302ce03b407080c8828705842af81ad028605c4654401f803e0b920c8c01f032106d600f81b4833b007c0ce40df803e037a098c01f0261055600f81548473007c14340cf803e033a02ec01f00b9087600f821c8363007c0d8416b803e05aa08ac01f0229008e00f80228163007c0584237803e1a4a11ac01f0c9901be00f806e8143007c0504233803e0cb2118c01f0d4508be00f865a8443007c1104043803e010a116c01f05cd08ae00f8548844f007c71c4225803e3cf210fc01f2a69086e00f94aa8433007c5064215803e221a109c01f121d084600f8ae6841f007c5b94209803e2d9a103c01f1539080e00f8b7e8403007c4cf41ff803e2b720fdc01f171107e600f8ade83ef007c5c041f5803e2dc20f8c01f150907b600f8ac483bb007c57f41db803e233a0c1c01f134505de00f89a482db007c4bd412f803e261a08fc01f063d046e00f8b908227007c5c7410f803e2c32051c01f1615025604a8437006619e204ac01f021e02dc8888fe7038e157c21b9235256e4d4c08185c1039e030c9ff832102d602d404a821f0145043e21b803301a2147c057810ba75a0142068c437006619d2052c45902ee07fa045c0a501a207a40454033886e00cc333810b021e02cc21b80330cce10c40e380b72ab2019a085c5210a3e11e467b40338066007c95b9353064100ce9a9801f086e02dc019906d2ab2071c09792b702d500ce08f803281cf007c0b680a0806700cc2b2807b049900ce21b85dd0066058401886770b9618dc0d6810b086e19dc31b861d26a6039a085c16101d2060c38384f703ba044a073c161035a016495b814b094e050c08540cd816e08040f58254806702dc99c9353006601642ee92b703b602cc08d80e7027218742e581eb04aa052c066865083d70a94074414b803e12e40e6814b014207ac32d414b82da0c440a541eb8d861a5427581e78dfe5214930416d803e05b20edc43703a505b60b681d981ee47ca0e9c1d3038d047e21b80ad0172148408f851e80e701cc2fa83e303be0532039c01300e6032c1ed82810ce901ce1ed80730ce906fe0df80c081bb007c06e41c1838241820eac01f05b9074e7108e1d0706385a01cc0391f4d06e60b886ba822f05c40304069822e12fc04e81172dca0fe425d879508da06e201fc43909ea)))) (q (q (ReplayFast.packedGroup 6 0x3a40e6822d0946009443987410e7a187425b940d0aae162c0bd4025801a1ce4078801101d210ec05390dd26fe0184046803a801f00140008007004e0204053800d0e7203c408180df061a1b2c07d800302ae1bfc94a80e502ce21c4439806120d2203486b90dd001e057c0e6822d0352128c7c691990556061c345858b04a601d48e0829a801f13cc9b58719037617740078024804f00340788005004e46dc03340278002001c006873901e200c40ff830d016e0824002800302ae1bfc94a80e502ce21c4439806120d2435c9b580410336057a011d6b3039a4c3c25c40078002001c0f64013806623da003c62f001a03c4365830d0e8221cc406800700ce00440748065039a00dc7c64007801a03c400280030dfe0c3431786cb0e8221cc86e937f00c221c42cd8001000e16d4b5981f708a2125c07185c524ee0d341b4801306d606ec0e3843f1b7d004e317969126d2071a003c1cd09720b5c0834005801a00040028007003a129c07880b70062464427b8067002600a4050804302aa013c15193570dfe03941a98451092e49dc0308333038d004e0008013042207fc00ac62f00d1004e000830b235658140fd4007800a00340038067001a00040098b43042602c40c191ab226e201c08981670f26008c86b8219007a014c0e3401380ce0034872882121ae03c4009822722f5004e24e84f3000200a410a91b520c602840b3813b0046017c027805d00c1001e03280f0800b07340038231000e001400881cd001a00040148177047203a401b9038800f0004097800509ee00440e6800d000204740038ad1053a05e407b86fd031e086c7cc8210800f001400881cd001a201c185879321ba432c030800701d20a7400a80270e0e04ac0dc40078002004c0da400580ce13cc0e6800d01e200141188249005208e424e80fb14c60b5c0b386c521ca40e406d881d10421a2c3dc880d21ae46643af858b00b2001c14d82531f820ab40d58060800b019c0e6800500524c3c151400580ce0734000811d000a0184098812d223207e2002c1cd02d20034078850b00ce000401781c70096127c10d815702ce00142c5803510a21b9434a84b8806b07340008fdb2106201ca958210800b00340788001005e012c08f8005006a001c0e24035809a00d2002c045000e02cc002814e808b05c403a80358172001409c402f8b6e01ac0ce8fbd03ad00363258235005e003402381cd031600d49878066806b192c0c584ed039a1b142e681c70b1e011411f868b0069011602281cc808f00bc00e800d046a011c15180a108a2125c07d84ff0d96450c43888730b36435c86e87df0b8a4dfc1b4806100a2071c1bf854e80a321c42cd85c5069a129c2dc85da808f08d4006802f003a4d5c00093710f3221e48a18de503f50116022880701425414aa840458f262034aa84041839a4a0425c403b83920b8a006c02f2c6600bcb67935302a608d400081c701f2088401d81cd20a2019c022858b0b2601840068041041e3f5c0fd400d805e142c0338157094e0004110823500a2081c00691430d1621c437b90690da21adc0b894bc808b019c0008221008a014402386cb061a108c2f1815c808b000402288410f62420c9549143041d00360338051008e178c365800c808b019c000841d0cba178c10780418dfe015a01dc02f26a65b3c0e380f9000208d401d858f10a2466201dc2210f62420c8a18b2b2552080a01bc68b004d00be067823500360c2c01781a723ba201c7ed881d02b62c82017c23500360c2c1de86b323ba069a016c68b0d2a019c00880a8803700040974017859a03c2009cad1059e0b5c08d40118022004c05c8006802706340098041005e01e4047803a802300b4106802d00f600449ff80168023006c008802d00f60094047806f0506095a00dc02d041900460168011004a01ec0478185017601540f0820d004a088c01780a4802301ec049802d011e004401b806e802301ec016802f0196004415d80f500e6006a01bc2b3002d00b603d802d011e0464016807b011e001c056803700fa082c0f0837326de0622016c07b000e02ec01681a1008a1594105806b052e0d8c0e94037806e07f203dc105054a5aaa023c001041100ee13280ee806f05840b2807c805f00dc27c8199252200ec03d8083008e071c0428383021a00bc07f408582c600bc093404789f200ec01b807b000e131c27b8083020a02cc209923f008e19e40784083806e13e403c407b83320a5c003403783321c9427c803b006e0534a018065039a020c0a68413018d00de0cc85650e4a13e401d84f7098e00dc183807b00ca07340038083852e056203dc41301e20b242068046807700ec03d8087002501ee01d808709f21c9400381ef0aca0a5c0a68319280643ac0ac81cc80e702ec003403b8076001c05d8088807700ec27c872519f205340f781812806019417a81cc803f03dc09a801f03ba438c09b823d08c901b609a850b0311019e00080a280cb06fc03280670d5e066417b801280cb019c35780e900ca06640ba814c80cb03a4032807a80cf009c074819900ca05340f5802680cb4d34955820a80bf03040de817280bb106c0e34029800205b2010c44b038d001e036802906ce017c0038020808f017426c8114800f017c014806d00ca019c003855900e609840d783e5008e01de8fb81c680e7) (ReplayFast.packedGroup 4 0x1a5400b80070025005e05082e92259005603381cd07e603c400b8645083200ac0108f76801f00143d1800d00ce002c0e680090002003c0e3804b005603c2007c00d00ce002c8fb801b099212e40d89604801b00441f9800d01e203a4007829c801b13dc00580090c96189c00680630bba062c00c8076801b0024313864b09ee002c0e6800d002a071c1b592a90b1e1fdc3f282ed031500560048dd309060282006c00b0012106431384f7039a0ebc000800d038e374c00a812e801b1b0c1b5858f093e34d493a921d101a1bf402d400b80120ebc2788005001a189c20c80250896071c95487f50f621fb442085e102de018401190cf00ce002cb5080d6804700740114025803a003431383f30c961914004841901b1008e000810e801b0014369801d094e002400080f12d664cbc0e3931b0df21a2c2c5838b054607ec04e8122801308dc006800901e20fcc00082210c8a111421e8f77083a071a004c23709ea0024000812f046e003404e9231003a1e442cd81cd031600b46a0400f889e19d40808001099217448fb804b0c91003605b8236800f1bf437f806700220a72002c00d000a001c007800101e201248db82110046019a007c0cf0009001e0028003001a000427f80f1000e009c06f80dd010203ec365830d014e003c033801100ca)) (q (ReplayFast.packedGroup 3 0x8940d8863d02a20b8410e400b8002043c005800d0006075401880f10872523c0d181cc801b001c000812f0012003400e800100ce00c407881cd02d200e425c81c70fce00fc0ee400d801200c407880670002043c10f889e8017001c00d400980060752003c00303aa4d4c0674003800e069c0368001000604ba003c0090026071c20a836b00160034007801500ce07341d7844f002e026404e800702a60314043832b0971001e1f980010142010c00386c324e9005e0048415001600340078067039a00040f1809b0fea166c22e81fa80270024005800d001e005494280670a16055c0b381cd077a054c78d84b900c2) (q (ReplayFast.packedGroup 2 0x72c34582331d22069a004c0090006069a004c0090852019a004c0050da60024282811d000243948bd813300e2207441182fd013208a40f880f11fb6210c0ed801f076210bc03f95b1081618ec23c848908fe070416c825d03a1000e0038003000a0004006801100160074382912b00c6073409781d503b6) (ReplayFast.packedGroup 1 0x40018007025d000e001800504620732002c003034e0014003816b22f5001600180050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31937 : (runProg 6 (evenMask 217) (s31937,get4 s31937 0) p31937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31937 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R (R Z5369 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2032,(R (R Z6346 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2772,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4209 u29 29) u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,Z5596,Z1327,Z1327⟩,⟨(R u107 Z2233 107),Z6904,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R Z7492 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4549 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1578,(R (R Z5710 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3117 45),(R (R Z7652 u30 30) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z932,Z5251,Z932,Z932⟩,⟨Z1847,(R Z5774 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z7230 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1152 23),(R Z5406 u106 106),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2060,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2060,Z2060⟩,⟨Z2793,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u72 Z330 72),Z4274,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1357 u92 92),Z5612,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6934 u88 88),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2968,(R Z7567 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4616,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (R Z5726 u29 29) u93 93) u106 106),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R Z2486 u128 128),Z7091,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3191,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z991,(R Z5271 u106 106),Z991,Z991⟩,⟨Z1884,(R Z5805 u106 106),Z1884,Z1884⟩,⟨Z2661,(R Z7253 u92 92),Z2661,Z2661⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1203 23),Z5447,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u72 Z2088 72),(R Z6775 u16 16),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R Z2835 u87 87),(R Z7423 u88 88),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R Z4469 u29 29) u93 93),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1410 u92 92),Z5645,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),Z6967,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,(R Z7593 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z756,Z4716,Z756,Z756⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z5742 u29 29) u93 93) u106 106),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2519 113),(R Z7174 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3236 u64 64),(R Z7744 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1007,Z5293,Z1007,Z1007⟩,⟨Z1955,(R Z5862 u106 106),Z1955,Z1955⟩,⟨Z2678,Z7288,Z2678,Z2678⟩,Z3579⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3873,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1296,Z5490,Z1296,Z1296⟩,⟨Z2178,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2178,Z2178⟩,⟨(R Z2864 u64 64),(R Z7447 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R (R Z4530 u29 29) u93 93) u106 106),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u12 Z1429 12),Z5667,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2330 45),(R Z6998 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3056,Z7628,Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5218,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1779 u106 106),Z5758,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2553 113),(R Z7203 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3328,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z1091 u87 87),Z5342,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1986,Z6160,Z1986,Z1986⟩,⟨Z2742,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2742,Z2742⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,Z5374,Z1139,Z1139⟩,⟨Z2043,(R Z6416 u30 30),Z2043,Z2043⟩,⟨Z2776,(R (R Z7359 u16 16) u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z267 14),Z4216,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1339,(R (R Z5600 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u107 Z2239 107),(R Z6908 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,(R Z7507 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z559 u76 76),Z4556,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1582,(R (R Z5714 u29 29) u93 93),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3139 109),(R (R Z7656 u30 30) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u23 Z941 23),(R (R Z5259 u29 29) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1856,(R Z5778 u106 106),Z1856,Z1856⟩,⟨Z2626,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2626,Z2626⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1156 23),Z5411,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2076,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2076,Z2076⟩,⟨Z2801,(R Z7399 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z341,Z4318,Z341,Z341⟩,⟨Z1371,Z5616,Z1371,Z1371⟩,⟨(R u107 Z2276 107),Z6938,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2976,(R Z7574 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4644,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1630,(R (R Z5730 u29 29) u93 93),Z1630,Z1630⟩,⟨(R u113 Z2506 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3203,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z995,Z5275,Z995,Z995⟩,⟨Z1888,Z5816,Z1888,Z1888⟩,⟨Z2665,(R Z7257 u30 30),Z2665,Z2665⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1210 23),(R (R Z5454 u29 29) u93 93),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2092,(R Z6784 u30 30),Z2092,Z2092⟩,⟨(R Z2839 u87 87),(R Z7428 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z4489 u106 106),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u12 Z1416 12),(R (R Z5655 u29 29) u93 93),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2316 109),(R (R Z6972 u88 88) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3016 43),(R Z7598 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z773,(R Z5202 u106 106),Z773,Z773⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5746 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7182 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3255,(R (R (R Z7767 u64 64) u92 92) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1018,(R Z5301 u106 106),Z1018,Z1018⟩,⟨Z1964,Z5872,Z1964,Z1964⟩,⟨(R u49 Z2693 49),(R Z7294 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3878,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1305 u93 93),(R Z5498 u106 106),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2213 43),(R Z6849 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4534 u29 29) u93 93),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1433 12),Z5682,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2334 45),(R Z7005 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3075 u64 64),(R (R Z7634 u30 30) u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z883,(R (R Z5236 u29 29) u93 93),Z883,Z883⟩,⟨Z1784,(R Z5762 u106 106),Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z7211,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3352,Z7803,Z3352,Z3352⟩⟩,⟨⟨Z1096,Z5351,Z1096,Z1096⟩,⟨Z1991,(R Z6236 u16 16),Z1991,Z1991⟩,⟨Z2754,(R (R Z7323 u16 16) u30 30),Z2754,Z2754⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),Z5379,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2048,(R Z6452 u88 88),Z2048,Z2048⟩,⟨Z2781,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z285 72),Z4226,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1343,(R (R Z5604 u29 29) u93 93),Z1343,Z1343⟩,⟨(R u43 Z2243 43),(R (R Z6916 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2952,(R Z7526 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4572,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u23 Z1592 23),(R (R Z5718 u29 29) u93 93),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7064 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3158,(R Z7663 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z971,(R (R Z5263 u29 29) u93 93),Z971,Z971⟩,⟨Z1863,Z5783,Z1863,Z1863⟩,⟨Z2646,Z7244,Z2646,Z2646⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1160 23),(R Z5437 u106 106),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2080,(R Z6722 u30 30),Z2080,Z2080⟩,⟨Z2815,(R Z7411 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z383 72),Z4422,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1397,Z5631,Z1397,Z1397⟩,⟨(R u45 Z2300 45),(R Z6947 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2987,(R Z7578 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z4686 u106 106),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5734 u29 29) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7119 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3207 u128 128),Z7708,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z999,Z5281,Z999,Z999⟩,⟨(R u109 Z1918 109),Z5830,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2669,(R Z7263 u30 30),Z2669,Z2669⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z5458 u29 29) u93 93) u106 106),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6796 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4515 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1420,(R (R Z5659 u29 29) u93 93),Z1420,Z1420⟩,⟨(R u109 Z2322 109),(R Z6980 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3033 107),(R Z7603 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u72 Z811 72),Z5207,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1746,(R (R Z5750 u29 29) u93 93),Z1746,Z1746⟩,⟨(R u49 Z2528 49),Z7189,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3262 u128 128),(R Z7776 u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5305,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1969,Z6044,Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R Z7299 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,Z5505,Z1310,Z1310⟩,⟨(R u43 Z2224 43),Z6856,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7459 u30 30),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z4538 u29 29) u93 93),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1560,(R Z5697 u106 106),Z1560,Z1560⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7012,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7643 u30 30) u88 88) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z920,Z5243,Z920,Z920⟩,⟨(R u107 Z1818 107),Z5766,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2578 49),(R Z7217 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3375,(R (R Z7826 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z1102,Z5358,Z1102,Z1102⟩,⟨Z1995,Z6300,Z1995,Z1995⟩,⟨Z2759,(R Z7328 u16 16),Z2759,Z2759⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u88 88),Z5392,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2052,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2052,Z2052⟩,⟨Z2785,(R Z7383 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨Z1353,Z5608,Z1353,Z1353⟩,⟨(R u43 Z2247 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2960,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4584,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1617,(R (R Z5722 u29 29) u93 93),Z1617,Z1617⟩,⟨(R Z2482 u128 128),(R Z7083 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7681 u64 64) u88 88) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z986,(R (R Z5267 u29 29) u93 93),Z986,Z986⟩,⟨Z1876,Z5787,Z1876,Z1876⟩,⟨Z2653,(R Z7249 u92 92),Z2653,Z2653⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1165 23),Z5442,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u72 Z2084 72),Z6750,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2821,Z7415,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z390 72),Z4432,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1404,(R Z5640 u106 106),Z1404,Z1404⟩,⟨(R u45 Z2308 45),Z6960,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2995 u106 106),Z7586,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z747 u16 16),Z4701,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R (R Z5738 u29 29) u93 93) u106 106),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2515 113),(R Z7137 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3211,(R (R Z7737 u30 30) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z1003,Z5289,Z1003,Z1003⟩,⟨(R u109 Z1931 109),(R Z5854 u106 106),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,Z7272,Z2674,Z2674⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R Z1279 u29 29),(R (R Z5462 u29 29) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6809 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z7442,Z2856,Z2856⟩⟩,⟨⟨Z455,(R (R Z4524 u29 29) u93 93),Z455,Z455⟩,⟨Z1424,Z5663,Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3042 107),(R (R Z7611 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5213,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1756,Z5754,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z7193 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3322,(R Z7784 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5311,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1981,(R (R Z6098 u64 64) u128 128),Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,Z5591,Z1317,Z1317⟩,⟨(R u107 Z2228 107),Z6887,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7484,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z4545 u29 29) u93 93),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5705,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2363 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7648 u88 88) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z924,(R (R Z5247 u29 29) u93 93),Z924,Z924⟩,⟨Z1833,Z5770,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3432,(R (R Z7845 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z1111,(R (R Z5365 u29 29) u93 93),Z1111,Z1111⟩,⟨Z2020,Z6318,Z2020,Z2020⟩,⟨Z2768,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2768,Z2768⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,(R (R Z5370 u29 29) u93 93),Z1129,Z1129⟩,⟨Z2034,(R (R Z6348 u64 64) u128 128),Z2034,Z2034⟩,⟨Z2773,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4210 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1330 u30 30),Z5597,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2234 107),(R Z6905 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2930 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4550 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1579,(R (R (R Z5711 u29 29) u93 93) u106 106),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7041 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3119 45),(R (R Z7653 u30 30) u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z933,(R Z5252 u106 106),Z933,Z933⟩,⟨Z1849,(R Z5775 u106 106),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z7234 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1153 23),(R Z5407 u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2061,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2061,Z2061⟩,⟨Z2795,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z331 72),Z4276,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1359 u92 92),Z5613,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6935,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2970,(R (R Z7568 u88 88) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u109 Z657 109),Z4620,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1623 u87 87),(R (R Z5727 u29 29) u93 93),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2490 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3193,(R (R Z7688 u30 30) u92 92),Z3193,Z3193⟩⟩,⟨⟨Z992,Z5272,Z992,Z992⟩,⟨Z1885,Z5807,Z1885,Z1885⟩,⟨Z2662,(R Z7254 u92 92),Z2662,Z2662⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1205 23),(R Z5448 u106 106),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2089,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2089,Z2089⟩,⟨(R Z2836 u87 87),(R (R Z7424 u88 88) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4470 u29 29) u93 93),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1411 u92 92),Z5646,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),Z6969,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3005 43),(R Z7595 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z758,Z5196,Z758,Z758⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5743 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7175 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3237,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z1008,Z5295,Z1008,Z1008⟩,⟨Z1956,Z5868,Z1956,Z1956⟩,⟨Z2681,(R (R Z7289 u64 64) u128 128),Z2681,Z2681⟩,Z3582⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3874,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1301 u93 93),Z5491,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2179,Z6831,Z2179,Z2179⟩,⟨(R Z2865 u64 64),(R Z7448 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R (R Z4531 u29 29) u93 93) u106 106),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u12 Z1430 12),Z5669,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2331 45),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3067,(R (R Z7629 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5219,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,Z5759,Z1780,Z1780⟩,⟨(R u113 Z2554 113),(R Z7205 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3337,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z1093 u93 93),Z5347,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1988,Z6176,Z1988,Z1988⟩,⟨Z2748,(R (R Z7320 u16 16) u88 88),Z2748,Z2748⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,Z5375,Z1140,Z1140⟩,⟨Z2044,Z6440,Z2044,Z2044⟩,⟨Z2777,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),Z4218,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1340,(R (R Z5601 u29 29) u93 93),Z1340,Z1340⟩,⟨(R u107 Z2240 107),Z6909,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R Z7509 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z573 12),Z4560,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u23 Z1589 23),(R (R Z5715 u29 29) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2435,(R Z7054 u16 16),Z2435,Z2435⟩,⟨(R u109 Z3143 109),(R (R Z7657 u30 30) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u23 Z953 23),(R (R Z5260 u29 29) u93 93),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1858,Z5779,Z1858,Z1858⟩,⟨Z2628,(R Z7238 u92 92),Z2628,Z2628⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1157 23),Z5416,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2077,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2077,Z2077⟩,⟨(R u23 Z2802 23),(R Z7401 u92 92),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4326 u29 29) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1383,(R Z5619 u106 106),Z1383,Z1383⟩,⟨(R (R Z2294 u76 76) u106 106),Z6942,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2979,(R Z7575 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4650 u106 106),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5731 u29 29) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2507 113),(R (R Z7108 u88 88) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3204,(R Z7702 u30 30),Z3204,Z3204⟩⟩,⟨⟨Z996,Z5276,Z996,Z996⟩,⟨Z1889,(R Z5823 u106 106),Z1889,Z1889⟩,⟨Z2666,(R Z7258 u30 30),Z2666,Z2666⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1214,(R (R Z5455 u29 29) u93 93),Z1214,Z1214⟩,⟨(R u72 Z2093 72),Z6788,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2840,(R Z7429 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z414 1),(R Z4491 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1417,(R (R Z5656 u29 29) u93 93),Z1417,Z1417⟩,⟨(R u109 Z2317 109),(R (R Z6973 u30 30) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3018 43),(R Z7599 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z774,Z5203,Z774,Z774⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5747 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7183 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3258 u128 128),(R (R (R Z7768 u64 64) u92 92) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1019,(R Z5302 u106 106),Z1019,Z1019⟩,⟨Z1965,(R Z5982 u88 88),Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3879,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1306 u93 93),Z5500,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2214 43),(R Z6850 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,(R Z7454 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4535 u29 29) u93 93),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1435,(R Z5693 u106 106),Z1435,Z1435⟩,⟨(R u45 Z2335 45),(R Z7007 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3076,(R Z7635 u88 88),Z3076,Z3076⟩⟩,⟨⟨Z906,Z5237,Z906,Z906⟩,⟨(R u43 Z1789 43),Z5763,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),Z7212,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3353,Z7813,Z3353,Z3353⟩⟩,⟨⟨Z1098,(R (R Z5352 u29 29) u93 93),Z1098,Z1098⟩,⟨Z1992,(R Z6244 u16 16),Z1992,Z1992⟩,⟨Z2756,(R Z7325 u16 16),Z2756,Z2756⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),Z5380,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2049,(R (R Z6456 u88 88) u92 92),Z2049,Z2049⟩,⟨Z2782,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z286 72),(R Z4230 u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1350,(R (R Z5605 u29 29) u93 93),Z1350,Z1350⟩,⟨(R u43 Z2244 43),(R Z6917 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2957,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4576,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1604,(R (R (R Z5719 u29 29) u93 93) u106 106),Z1604,Z1604⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7065 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R Z7665 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5264 u29 29) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1866,Z5784,Z1866,Z1866⟩,⟨Z2647,Z7246,Z2647,Z2647⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1162 23),Z5438,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2081,Z6734,Z2081,Z2081⟩,⟨Z2816,Z7412,Z2816,Z2816⟩⟩,⟨⟨(R u72 Z384 72),Z4423,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1398,(R Z5632 u106 106),Z1398,Z1398⟩,⟨(R u45 Z2301 45),Z6956,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2990,(R Z7579 u30 30),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4688 u106 106),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5735 u29 29) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z7120,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3208 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1000,Z5282,Z1000,Z1000⟩,⟨(R u109 Z1924 109),Z5831,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2671,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2671,Z2671⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z5459 u29 29) u93 93),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6797 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2850,(R Z7434 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4516 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u12 Z1421 12),(R (R Z5660 u29 29) u93 93),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2323 109),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3035 107),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u72 Z812 72),Z5209,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1749,(R (R Z5751 u29 29) u93 93),Z1749,Z1749⟩,⟨(R u49 Z2529 49),(R Z7190 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3263,(R Z7777 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5306,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1972,(R Z6068 u30 30),Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R Z7302 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1311,Z5507,Z1311,Z1311⟩,⟨(R u43 Z2225 43),Z6858,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2889 u88 88),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z512,(R (R Z4539 u29 29) u93 93),Z512,Z512⟩,⟨Z1563,Z5699,Z1563,Z1563⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7014,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7644 u88 88) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z921,Z5244,Z921,Z921⟩,⟨(R u107 Z1819 107),Z5767,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z7219,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3378,(R (R Z7829 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z1105,Z5360,Z1105,Z1105⟩,⟨Z1996,(R Z6302 u88 88),Z1996,Z1996⟩,⟨Z2762,(R Z7330 u16 16),Z2762,Z2762⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1149 23),Z5398,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2054,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2054,Z2054⟩,⟨Z2786,(R Z7385 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z318,Z4262,Z318,Z318⟩,⟨(R Z1354 u92 92),Z5609,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2248 43),(R Z6928 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2962,(R (R Z7545 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5723 u29 29) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2483,(R Z7085 u92 92),Z2483,Z2483⟩,⟨(R Z3183 u30 30),(R Z7683 u88 88),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z988 u87 87),Z5268,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,Z5788,Z1877,Z1877⟩,⟨Z2654,(R Z7250 u92 92),Z2654,Z2654⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1167 23),(R (R Z5443 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u72 Z2085 72),(R Z6754 u92 92),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2827,Z7419,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z392 72),Z4452,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1407 u92 92),(R Z5642 u106 106),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2309 45),(R Z6961 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z2996 u106 106),(R (R Z7587 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R Z748 u16 16),Z4703,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z5739 u29 29) u93 93) u106 106),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2516 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3232 u64 64),(R (R Z7738 u30 30) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1004,Z5290,Z1004,Z1004⟩,⟨Z1939,(R Z5856 u106 106),Z1939,Z1939⟩,⟨Z2675,(R (R Z7277 u64 64) u128 128),Z2675,Z2675⟩,Z3574⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3864,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1283,(R (R Z5463 u29 29) u93 93),Z1283,Z1283⟩,⟨Z2175,(R (R Z6819 u88 88) u92 92),Z2175,Z2175⟩,⟨Z2859,(R (R Z7443 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z459,(R (R Z4526 u29 29) u93 93),Z459,Z459⟩,⟨(R u12 Z1425 12),Z5664,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2327 109),(R (R Z6992 u30 30) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3044 107),(R (R Z7617 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5214,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R Z5755 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z7198,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3324,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨Z1042,(R (R Z5316 u29 29) u93 93),Z1042,Z1042⟩,⟨Z1982,(R (R Z6100 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2731,(R Z7307 u16 16),Z2731,Z2731⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3930 u29 29) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,(R Z5592 u106 106),Z1321,Z1321⟩,⟨(R u107 Z2229 107),(R Z6891 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z4546 u29 29) u93 93),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5707,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7027,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7649 u88 88) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z926,Z5248,Z926,Z926⟩,⟨Z1837,Z5771,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z7227 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3433,(R (R Z7847 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z1114,(R (R Z5366 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2021,Z6320,Z2021,Z2021⟩,⟨Z2769,(R (R Z7338 u16 16) u88 88),Z2769,Z2769⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1131,(R (R Z5371 u29 29) u93 93),Z1131,Z1131⟩,⟨Z2038,Z6352,Z2038,Z2038⟩,⟨Z2774,(R (R Z7357 u16 16) u92 92),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4212 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1333 u30 30),(R (R Z5598 u29 29) u93 93),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2235 107),Z6906,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4551 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u23 Z1580 23),(R (R Z5712 u29 29) u93 93),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7043 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3134 109),(R (R Z7654 u30 30) u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z934,Z5253,Z934,Z934⟩,⟨Z1850,(R Z5776 u106 106),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z7235 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1154 23),Z5408,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2063,(R Z6574 u30 30),Z2063,Z2063⟩,⟨(R u23 Z2796 23),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u72 Z333 72),(R Z4290 u106 106),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1360,Z5614,Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R Z6936 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2971,(R (R Z7569 u30 30) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u109 Z659 109),Z4632,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5728 u29 29) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2496 49),(R Z7097 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3201,(R Z7693 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z993,Z5273,Z993,Z993⟩,⟨Z1886,Z5810,Z1886,Z1886⟩,⟨Z2663,(R Z7255 u92 92),Z2663,Z2663⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1206 23),Z5449,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u72 Z2090 72),Z6779,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R Z2837 u87 87),(R (R Z7425 u30 30) u88 88),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R (R Z4471 u29 29) u93 93),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1412,(R (R Z5653 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3009 43),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z767,(R (R Z5197 u29 29) u93 93),Z767,Z767⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5744 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,(R (R Z7176 u16 16) u88 88),Z2522,Z2522⟩,⟨Z3248,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z1009,Z5296,Z1009,Z1009⟩,⟨Z1959,Z5869,Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3583⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3875,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1302 u93 93),(R Z5495 u106 106),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2211 43),(R Z6843 u92 92),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2866 u64 64),(R Z7449 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4532 u29 29) u93 93) u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1431,Z5670,Z1431,Z1431⟩,⟨(R u45 Z2332 45),(R Z7002 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3073 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5221,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1781 u106 106),Z5760,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2555 113),Z7207,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3339,Z7797,Z3339,Z3339⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5349,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1989,(R Z6186 u88 88),Z1989,Z1989⟩,⟨Z2749,(R Z7321 u16 16),Z2749,Z2749⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,Z5377,Z1141,Z1141⟩,⟨Z2046,(R (R Z6446 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2778,(R (R Z7366 u16 16) u30 30),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z276 72),Z4220,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1341,(R (R (R Z5602 u29 29) u93 93) u106 106),Z1341,Z1341⟩,⟨(R u107 Z2241 107),Z6913,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2947,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u12 Z579 12),(R Z4568 u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u23 Z1590 23),(R (R Z5716 u29 29) u93 93),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R Z2456 u64 64),(R Z7055 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3145 109),(R (R Z7658 u30 30) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z960,(R (R Z5261 u29 29) u93 93),Z960,Z960⟩,⟨Z1859,Z5781,Z1859,Z1859⟩,⟨Z2639,(R Z7239 u30 30),Z2639,Z2639⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1158 23),Z5431,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2078,Z6717,Z2078,Z2078⟩,⟨(R u23 Z2805 23),Z7405,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4328 u29 29) u93 93),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1384,Z5620,Z1384,Z1384⟩,⟨(R u45 Z2297 45),Z6944,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2983,(R Z7576 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R Z4674 u106 106),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z5732 u29 29) u93 93) u106 106),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7109 u30 30) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3205 u128 128),(R Z7703 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z997,(R Z5279 u106 106),Z997,Z997⟩,⟨Z1890,(R Z5825 u106 106),Z1890,Z1890⟩,⟨Z2667,(R Z7259 u30 30),Z2667,Z2667⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1216,(R (R Z5456 u29 29) u93 93),Z1216,Z1216⟩,⟨(R u72 Z2094 72),(R (R Z6792 u64 64) u128 128),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2841,(R Z7430 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4513 u29 29) u93 93),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1418,(R (R (R Z5657 u29 29) u93 93) u106 106),Z1418,Z1418⟩,⟨(R u109 Z2320 109),(R Z6974 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3028 107),(R Z7601 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z775,Z5205,Z775,Z775⟩,⟨Z1731,(R (R Z5748 u29 29) u93 93),Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z7184 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3260 u128 128),(R Z7772 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1025,Z5303,Z1025,Z1025⟩,⟨Z1967,(R Z5994 u30 30),Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3616⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3880,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1307,Z5502,Z1307,Z1307⟩,⟨(R u43 Z2222 43),(R Z6851 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,(R Z7455 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4536 u29 29) u93 93),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1556,(R Z5695 u106 106),Z1556,Z1556⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3077 u64 64),(R Z7639 u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z907,(R Z5241 u106 106),Z907,Z907⟩,⟨Z1807,Z5764,Z1807,Z1807⟩,⟨Z2575,(R Z7215 u88 88),Z2575,Z2575⟩,⟨Z3357,(R (R Z7814 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z1099,Z5353,Z1099,Z1099⟩,⟨Z1993,(R (R Z6248 u16 16) u88 88),Z1993,Z1993⟩,⟨Z2757,(R Z7326 u16 16),Z2757,Z2757⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),Z5381,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2050,(R (R Z6460 u30 30) u88 88),Z2050,Z2050⟩,⟨Z2783,(R Z7377 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z289 72),(R Z4232 u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1351,(R (R Z5606 u29 29) u93 93),Z1351,Z1351⟩,⟨(R u43 Z2245 43),(R Z6919 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2958,(R Z7531 u30 30),Z2958,Z2958⟩⟩,⟨⟨(R u12 Z589 12),Z4580,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1605,(R (R Z5720 u29 29) u93 93),Z1605,Z1605⟩,⟨Z2474,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2474,Z2474⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7666 u64 64) u88 88) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z5265 u29 29) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1869,Z5785,Z1869,Z1869⟩,⟨Z2648,(R (R Z7247 u64 64) u128 128),Z2648,Z2648⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1163 23),Z5439,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u72 Z2082 72),(R Z6736 u88 88),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2818,(R Z7413 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4426 u29 29) u93 93),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1399,Z5636,Z1399,Z1399⟩,⟨(R u45 Z2306 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2993 u106 106),Z7580,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z724,Z4696,Z724,Z724⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5736 u29 29) u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7129 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3209,(R (R Z7732 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z1001,Z5283,Z1001,Z1001⟩,⟨(R u109 Z1925 109),(R Z5838 u106 106),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2672,Z7268,Z2672,Z2672⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1276 u29 29),(R (R Z5460 u29 29) u93 93),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6798,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R Z7435 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4520 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1422,(R (R Z5661 u29 29) u93 93),Z1422,Z1422⟩,⟨(R u109 Z2324 109),Z6984,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3037 107),Z7608,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z813,Z5210,Z813,Z813⟩,⟨Z1754,(R (R Z5752 u29 29) u93 93),Z1754,Z1754⟩,⟨(R u49 Z2530 49),Z7191,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3317,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z1038 u88 88),Z5308,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1976,Z6070,Z1976,Z1976⟩,⟨(R u113 Z2720 113),(R Z7303 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R (R Z5587 u29 29) u93 93),Z1315,Z1315⟩,⟨(R u107 Z2226 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2890 u88 88) u128 128),Z7464,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R Z4540 u29 29) u93 93),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5700,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2357 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7646 u88 88) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z922,Z5245,Z922,Z922⟩,⟨(R u107 Z1827 107),(R Z5768 u106 106),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),Z7223,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3380,(R (R Z7839 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z1107,Z5362,Z1107,Z1107⟩,⟨Z2017,(R Z6304 u88 88),Z2017,Z2017⟩,⟨Z2763,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2763,Z2763⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1150 23),Z5400,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2055,Z6520,Z2055,Z2055⟩,⟨Z2787,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4270 u29 29) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1355 u92 92),Z5610,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2963,Z7561,Z2963,Z2963⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4598 u106 106),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5724 u29 29) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2484 u128 128),(R Z7086 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7684 u64 64) u88 88) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z989,Z5269,Z989,Z989⟩,⟨Z1879,Z5800,Z1879,Z1879⟩,⟨Z2659,(R Z7251 u92 92),Z2659,Z2659⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1168 23),Z5445,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2086,(R Z6766 u16 16),Z2086,Z2086⟩,⟨Z2830,Z7421,Z2830,Z2830⟩⟩,⟨⟨(R u72 Z394 72),Z4456,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1408 u92 92),Z5643,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2310 45),(R Z6962 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2997 u106 106),(R (R Z7588 u30 30) u92 92),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z749 u16 16),Z4704,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R (R Z5740 u29 29) u93 93) u106 106),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2517 113),Z7167,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3234 u64 64),(R (R Z7739 u30 30) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1005,Z5291,Z1005,Z1005⟩,⟨Z1943,(R Z5858 u106 106),Z1943,Z1943⟩,⟨Z2676,Z7279,Z2676,Z2676⟩,Z3575⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3866,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1284,(R Z5475 u106 106),Z1284,Z1284⟩,⟨Z2176,(R (R Z6820 u30 30) u88 88),Z2176,Z2176⟩,⟨(R Z2861 u64 64),(R (R Z7444 u30 30) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z4528 u29 29) u93 93),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1426,Z5665,Z1426,Z1426⟩,⟨(R u109 Z2328 109),(R Z6993 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3045 107),(R (R Z7622 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5215,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1773,Z5756,Z1773,Z1773⟩,⟨(R u113 Z2551 113),Z7200,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3325,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5340,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1983,Z6120,Z1983,Z1983⟩,⟨Z2734,(R (R Z7308 u16 16) u88 88),Z2734,Z2734⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4190,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1322,Z5593,Z1322,Z1322⟩,⟨(R u107 Z2230 107),Z6898,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2921 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4547 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1572,(R (R Z5708 u29 29) u93 93),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,(R (R Z7650 u88 88) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z930,Z5249,Z930,Z930⟩,⟨Z1840,Z5772,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R (R Z7228 u88 88) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3434,(R (R Z7848 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z1126,(R (R (R Z5367 u29 29) u93 93) u106 106),Z1126,Z1126⟩,⟨Z2022,Z6334,Z2022,Z2022⟩,⟨Z2770,(R (R Z7339 u16 16) u88 88),Z2770,Z2770⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,(R (R Z5372 u29 29) u93 93),Z1138,Z1138⟩,⟨Z2041,(R Z6404 u88 88),Z2041,Z2041⟩,⟨Z2775,(R (R Z7358 u16 16) u92 92),Z2775,Z2775⟩⟩,⟨⟨Z247,Z4214,Z247,Z247⟩,⟨Z1338,(R (R Z5599 u29 29) u93 93),Z1338,Z1338⟩,⟨(R u107 Z2238 107),(R Z6907 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R Z7506 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4552 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 Z1581 23),(R (R Z5713 u29 29) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7050,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3137 109),(R (R Z7655 u30 30) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z936,(R (R Z5258 u29 29) u93 93),Z936,Z936⟩,⟨Z1853,(R Z5777 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z7236 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1155 23),Z5409,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2066,(R Z6582 u30 30),Z2066,Z2066⟩,⟨(R u23 Z2797 23),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u72 Z335 72),Z4308,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1362,Z5615,Z1362,Z1362⟩,⟨(R u107 Z2274 107),(R Z6937 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2973,(R Z7570 u88 88),Z2973,Z2973⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4636,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1625,(R (R Z5729 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R Z7098 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3202,(R Z7695 u92 92),Z3202,Z3202⟩⟩,⟨⟨Z994,Z5274,Z994,Z994⟩,⟨Z1887,Z5812,Z1887,Z1887⟩,⟨Z2664,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2664,Z2664⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z1208 23),Z5451,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u72 Z2091 72),(R Z6781 u88 88),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R Z2838 u87 87),(R Z7426 u88 88),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z4472 u29 29) u93 93),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1414,(R (R Z5654 u29 29) u93 93),Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R Z6971 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3011 43),(R Z7597 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z772,Z5198,Z772,Z772⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5745 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3252,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z1011,(R Z5300 u106 106),Z1011,Z1011⟩,⟨Z1962,Z5871,Z1962,Z1962⟩,⟨(R u49 Z2688 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3876,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1304,(R Z5496 u106 106),Z1304,Z1304⟩,⟨(R u43 Z2212 43),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2867,(R Z7451 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4533 u29 29) u93 93),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u12 Z1432 12),Z5671,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7004 u30 30),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3074 u64 64),(R (R Z7633 u88 88) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5235,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1782 u106 106),Z5761,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2556 113),Z7208,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3351,Z7798,Z3351,Z3351⟩⟩,⟨⟨Z1095,Z5350,Z1095,Z1095⟩,⟨Z1990,(R Z6188 u88 88),Z1990,Z1990⟩,⟨Z2750,(R (R Z7322 u16 16) u92 92),Z2750,Z2750⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),Z5378,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2047,(R (R Z6448 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2780,(R (R Z7367 u16 16) u30 30),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z277 72),Z4222,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1342,(R (R Z5603 u29 29) u93 93),Z1342,Z1342⟩,⟨Z2242,Z6915,Z2242,Z2242⟩,⟨Z2949,(R Z7525 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4570,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1591,(R (R Z5717 u29 29) u93 93),Z1591,Z1591⟩,⟨(R Z2457 u16 16),(R (R Z7056 u16 16) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3153 u93 93),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z970,(R (R (R Z5262 u29 29) u93 93) u106 106),Z970,Z970⟩,⟨Z1862,Z5782,Z1862,Z1862⟩,⟨Z2645,Z7240,Z2645,Z2645⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1159 23),(R (R Z5432 u29 29) u93 93),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u72 Z2079 72),(R Z6719 u88 88),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u23 Z2807 23),Z7406,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u72 Z381 72),Z4421,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1385,Z5627,Z1385,Z1385⟩,⟨(R u45 Z2299 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2985,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z4676 u106 106),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5733 u29 29) u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3206 u128 128),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z998,Z5280,Z998,Z998⟩,⟨(R u45 Z1892 45),(R Z5827 u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2668,(R Z7260 u30 30),Z2668,Z2668⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1219,(R (R Z5457 u29 29) u93 93),Z1219,Z1219⟩,⟨(R u72 Z2095 72),(R Z6794 u88 88),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2844,(R Z7432 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z429,(R (R Z4514 u29 29) u93 93),Z429,Z429⟩,⟨(R u12 Z1419 12),(R (R Z5658 u29 29) u93 93),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2321 109),(R Z6978 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3031 107),(R Z7602 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z776,Z5206,Z776,Z776⟩,⟨Z1742,(R (R Z5749 u29 29) u93 93),Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3261 u128 128),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1031,Z5304,Z1031,Z1031⟩,⟨Z1968,Z6042,Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3617⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1309,Z5503,Z1309,Z1309⟩,⟨(R u43 Z2223 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2887 u128 128),(R Z7457 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4537 u29 29) u93 93),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1558,(R Z5696 u106 106),Z1558,Z1558⟩,⟨(R u45 Z2337 45),Z7009,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3078 u64 64),(R (R (R Z7642 u64 64) u88 88) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z908,Z5242,Z908,Z908⟩,⟨(R u107 Z1815 107),Z5765,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z7216,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3373,(R (R Z7822 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z1101,(R Z5357 u106 106),Z1101,Z1101⟩,⟨Z1994,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1994,Z1994⟩,⟨Z2758,(R Z7327 u16 16),Z2758,Z2758⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z5385,Z1146,Z1146⟩,⟨Z2051,(R Z6484 u88 88),Z2051,Z2051⟩,⟨Z2784,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z298 u78 78),Z4234,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1352,(R (R Z5607 u29 29) u93 93),Z1352,Z1352⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6920 u16 16) u88 88),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2959,(R Z7532 u30 30),Z2959,Z2959⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4582,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1608,(R (R Z5721 u29 29) u93 93),Z1608,Z1608⟩,⟨Z2479,(R (R Z7081 u64 64) u128 128),Z2479,Z2479⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7672 u64 64) u88 88) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z5266 u29 29) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1873,Z5786,Z1873,Z1873⟩,⟨Z2651,(R (R Z7248 u30 30) u92 92),Z2651,Z2651⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1164 23),Z5440,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2083,(R Z6738 u92 92),Z2083,Z2083⟩,⟨Z2819,(R Z7414 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z4428 u29 29) u93 93),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1403,(R Z5638 u106 106),Z1403,Z1403⟩,⟨(R u45 Z2307 45),(R Z6959 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2994,Z7584,Z2994,Z2994⟩⟩,⟨⟨(R Z746 u16 16),Z4700,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1654,(R (R Z5737 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u113 Z2513 113),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3210 u128 128),(R (R Z7734 u30 30) u92 92),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1002,Z5287,Z1002,Z1002⟩,⟨(R u109 Z1930 109),Z5852,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R (R Z7271 u64 64) u128 128),Z2673,Z2673⟩,Z3570⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨Z1278,(R (R Z5461 u29 29) u93 93),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6801,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z7440,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4522 u29 29) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1423 12),(R (R Z5662 u29 29) u93 93),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2325 109),Z6988,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3041 107),Z7610,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z5211 u29 29) u93 93),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1755,Z5753,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R Z7192 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3321,(R Z7782 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5310,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1979,Z6072,Z1979,Z1979⟩,⟨(R u113 Z2725 113),(R Z7305 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1316,Z5588,Z1316,Z1316⟩,⟨(R u107 Z2227 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7467 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z4544 u29 29) u93 93),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5701,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2358 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3102 u92 92),(R (R Z7647 u88 88) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z923,Z5246,Z923,Z923⟩,⟨(R u107 Z1828 107),Z5769,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z7225,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3403,(R (R Z7841 u64 64) u128 128),Z3403,Z3403⟩⟩,⟨⟨Z1108,(R (R Z5363 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2018,(R Z6316 u30 30),Z2018,Z2018⟩,⟨Z2764,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2764,Z2764⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1151 23),(R Z5403 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2057,(R Z6556 u92 92),Z2057,Z2057⟩,⟨Z2790,(R Z7388 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4272 u29 29) u93 93),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1356 u92 92),(R Z5611 u106 106),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2250 43),Z6933,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2965,(R (R Z7563 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4604,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1621 u93 93),(R (R Z5725 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2485 u128 128),Z7087,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3189,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z990,Z5270,Z990,Z990⟩,⟨Z1880,(R Z5802 u106 106),Z1880,Z1880⟩,⟨Z2660,(R Z7252 u92 92),Z2660,Z2660⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1202 23),Z5446,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2087,(R (R Z6769 u16 16) u92 92),Z2087,Z2087⟩,⟨Z2834,(R (R Z7422 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z397 72),Z4458,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1409 u92 92),Z5644,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2311 45),Z6963,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z2998 u106 106),(R Z7589 u92 92),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z750,Z4708,Z750,Z750⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z5741 u29 29) u93 93) u106 106),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2518 113),(R Z7173 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3235 u64 64),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1006,(R Z5292 u106 106),Z1006,Z1006⟩,⟨Z1950,(R Z5861 u106 106),Z1950,Z1950⟩,⟨Z2677,(R (R Z7282 u64 64) u128 128),Z2677,Z2677⟩,Z3578⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3868,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1290,Z5485,Z1290,Z1290⟩,⟨Z2177,(R Z6824 u88 88),Z2177,Z2177⟩,⟨(R Z2862 u64 64),(R Z7445 u92 92),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R (R Z4529 u29 29) u93 93) u106 106),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u12 Z1427 12),(R Z5666 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2329,(R Z6997 u92 92),Z2329,Z2329⟩,⟨Z3052,(R (R Z7626 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5216 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1778 u106 106),Z5757,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2552 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3327,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R Z5341 u29 29) u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1985,(R Z6124 u88 88),Z1985,Z1985⟩,⟨Z2736,(R Z7317 u16 16),Z2736,Z2736⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,Z5595,Z1323,Z1323⟩,⟨(R u107 Z2232 107),Z6902,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R Z7491 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4548 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1577 23),(R (R Z5709 u29 29) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z931,Z5250,Z931,Z931⟩,⟨Z1841,Z5773,Z1841,Z1841⟩,⟨(R u113 Z2612 113),(R (R Z7229 u30 30) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3437,(R (R Z7851 u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z1127,(R (R Z5368 u29 29) u93 93),Z1127,Z1127⟩,⟨Z2025,Z6336,Z2025,Z2025⟩,⟨Z2771,(R (R Z7340 u16 16) u88 88),Z2771,Z2771⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31937 ok31937)
