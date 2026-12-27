import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s33489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 1062952878501363772) (lf 57349)) (node (lf 128105521160359) (lf 9371864807339775852568) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 136353267253326) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642343) (lf 7010555458514021908492) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 79791760605869319544422404) (lf 3441009) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 954873077803057182) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 9150666047623862812768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 828752501322055700) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023082331209736) (lf 1080958479508570156) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 4093943829) (lf 819749693805674540) (lf 4093943829) (lf 4093943829)) (node (lf 581655) (lf 122607895969840) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 846777896021753892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094669) (lf 1008889885857398808) (lf 10403094669) (lf 10403094669)) (node (lf 17047216310) (lf 1144024264971190318) (lf 17047216310) (lf 17047216310)) (node (lf 778271) (lf 93467615510536) (lf 778271) (lf 778271)) (node (lf 137455329968316) (lf 12349423658) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 1335443) (lf 3342661) (lf 107764756545596) (lf 1335443)) (node (lf 8560118009301034123400) (lf 1008898681950502942) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 8855337980866691924032) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 7231970430594467725324) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 25841409253391) (lf 1008922871206674462) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 1004406080392364044) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 96766955749396) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876933) (lf 918841538581725238) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 129757338861676) (lf 2023575) (lf 2023575)) (node (lf 8121147447) (lf 107763145932836) (lf 8121147447) (lf 8121147447))) (node (node (lf 15033958552) (lf 7379472332187444281368) (lf 15033958552) (lf 15033958552)) (node (lf 869299194305118384) (lf 1080987063388209198) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 8560145008904202862600) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 114360618450986) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 127556100358206) (lf 11074084997)) (node (lf 33538124898341) (lf 112155286683678) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344237589254090412032012) (lf 8855446067257749012544) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052578913616040) (lf 130851279847436) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11610988683) (lf 13086605342) (lf 11610988683) (lf 11610988683)) (node (lf 62126769446959) (lf 1008898681950552104) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556937) (lf 950362885400789012) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 127553281785876) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (node (lf 106115288604825) (lf 8265069181109560524844) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368537) (lf 14966980688) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466164312) (lf 8707655927592038826022) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1026915284114751620) (lf 7379517368183718068248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 9371846809433940754486) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 78074720927756) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 8707709976285125509168) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 134155988795496) (lf 11208302727)) (node (lf 97318390292645) (lf 13690830878) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 8855365009061525962828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941613) (lf 7674638246268285353998) (lf 1941613) (lf 1941613))) (node (node (lf 13825597578) (lf 11275624488) (lf 13825597578) (lf 13825597578)) (node (lf 105564995944616) (lf 7600923341861002149928) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 1044957720103157796) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 8707628904894762926116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393365) (lf 1080973874818842696) (lf 12416393365) (lf 12416393365)) (node (lf 35738356211759) (lf 13690830894) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827019) (lf 6493920521460625080328) (lf 1827019) (lf 1827019)) (node (lf 1121530463204868280) (lf 828759099868315690) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 57727112241189) (lf 7527136356769936703512) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 112163608428616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 130853695766576) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 12752191550) (lf 1106053)) (node (lf 128104984289445) (lf 8265096191712208519192) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 136353669906516) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 9002803818478277361676) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709976289488486540) (lf 1144024264971190302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 9002749779680795328532) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 1597486) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 927836086473179180) (lf 1499191) (lf 1499191)) (node (lf 1827033) (lf 1004407182319927344) (lf 1827033) (lf 1827033)) (node (lf 8121131093) (lf 1062950678135930916) (lf 8121131093) (lf 8121131093))) (node (node (lf 1548437) (lf 756688303369289752) (lf 1548437) (lf 1548437)) (node (lf 1441187619047702576) (lf 1080976068271767598) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 8707655911099364409352) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902398014) (lf 8707709972986590625834) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3457353) (lf 8707908141265799938108) (lf 872488965)) (node (lf 10994736873683535806474) (lf 819749693805658142) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5167996939) (lf 8265060184905422045248) (lf 5167996939) (lf 5167996939)) (node (lf 136904835899593) (lf 9002857861673805905932) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810447) (lf 1080987063388209182) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223437) (lf 1071972719187050508) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735759) (lf 97866467393556) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954846693886673028) (lf 1008913531129298998) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 8855301941074556616748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 950373883201585212) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 8707908128071660404772) (lf 8523800631) (lf 8523800631))) (node (node (lf 417827) (lf 8855211858086892765208) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 1144050653250650158) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 8707745983091911983112) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 134151828045866) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 8707800059272789360708) (lf 13221601413)) (node (lf 59927477723179) (lf 131948911902750) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912724082885) (lf 8265060189303468556360) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 7674512145478718750734) (lf 7449960491) (lf 7449960491))) (node (node (lf 13758734477) (lf 107215269134366) (lf 13758734477) (lf 13758734477)) (node (lf 4362477613) (lf 100066832859176) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322191048) (lf 1004393987374891044) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722695761) (lf 828753601907441700) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261021641035644936) (lf 16644333688) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 864792845495894168) (lf 9150539918246993887276) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16711885001) (lf 15839518828) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988130267224) (lf 7010564480006927826982) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 88859811120682653817520134) (lf 8264961083723387158552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8265096208204882935862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 7010429357724455305228) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 104465416306736) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059301) (lf 16107044894) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028331806735) (lf 9150666036628746534988) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429734148749317144652) (lf 12349194254) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3288457229) (lf 900827139132686376) (lf 3288457229) (lf 3288457229)) (node (lf 1080969475564863656) (lf 7822320299542938452008) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726248130400632852) (lf 1004399485067329574) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 828759099465662500) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877001) (lf 1008918479804039244) (lf 14563877001) (lf 14563877001)) (node (lf 69823350956079) (lf 16107044910) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056403) (lf 6493992579054663139336) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 8707655929791062081578) (lf 2089211) (lf 2089211))) (node (node (lf 26940786647049) (lf 9150449835259330035736) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 131954818023496) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 6567806579146423091212) (lf 7449927719) (lf 7449927719)) (node (lf 3326245) (lf 936849889508851762) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 15570763880) (lf 1597573)) (node (lf 101716705222793) (lf 8855446045267516456984) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107668971721) (lf 139653010145376) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820840) (lf 8707664920497642422284) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34637904994347) (lf 1080976068271767582) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843434573) (lf 14161084424) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 6494019607249497178132) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 139646432821283) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 7822239236948668891180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728711) (lf 14161412144) (lf 1728711) (lf 1728711)) (node (lf 16712114405) (lf 7674692301558441803812) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960965571011592206) (lf 7527028270378879615000) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223011888) (lf 1008919572671741998) (lf 175926223011888) (lf 175926223011888)) (node (lf 1585320401457348688) (lf 855785093397463048) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204578889919) (lf 8707718980185845383210) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 134153036005436) (lf 1409392645)) (node (lf 1053936882281627786) (lf 927836086473162782) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 7822347334334842257472) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803241) (lf 9002866868873060663308) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476885643) (lf 878296495538143256) (lf 11476885643) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 1144046255204073502) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583965257) (lf 950357387439915022) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374758) (lf 1062950677062189076) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1677910023) (lf 13423370312) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 8265042159511796252716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 12617146428) (lf 8120967257) (lf 8120967257)) (node (lf 16712130743) (lf 134151425392676) (lf 16712130743) (lf 16712130743))) (node (node (lf 1466531) (lf 900803493190025240) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 113261912113206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 114358336749576) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 8707664940288851722288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 8781695128555888640080) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 864791188308672542) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 8855365006862502707272) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 7010501416418004992014) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080497671) (lf 116559171977246) (lf 2080497671) (lf 2080497671)) (node (lf 62126769446953) (lf 113260972589096) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898653896) (lf 950357388916310052) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510992464) (lf 8707610890496253411364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1261056275853262856) (lf 17047249022) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1116998273120665752) (lf 9372026947921477763116) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1007709) (lf 5239505895649074839560) (lf 1007709) (lf 1007709)) (node (lf 136905641238713) (lf 7010609516003201613862) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 819747502366670982) (lf 112160387203096) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302198343) (lf 109964048269376) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 6272631652368769122316) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 8707800048277673082928) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 918839882200645662) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 9371900865823608832078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148748914294828) (lf 8781505941087655018510) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 5436219407) (lf 11544059948) (lf 5436219407) (lf 5436219407)) (node (lf 1089971177395601554) (lf 9371846801737359360040) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 972894631594852500) (lf 1004399485335765034) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1085498367919587504) (lf 96768029491236) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 83565970964504) (lf 1269787) (lf 1269787)) (node (lf 69823216672799) (lf 927847081589604398) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 90169080578056) (lf 2056347) (lf 2056347)) (node (lf 17114816747) (lf 7010564482205951082538) (lf 17114816747) (lf 17114816747))) (node (node (lf 10920940892388331929608) (lf 7822320290746845429784) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 57729796874249) (lf 116561923440716) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 7231889365801174908940) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 8560136024794692288562) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 8781505966376422457404) (lf 1597575)) (node (lf 6789194545579406164104) (lf 9372062965723380514840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 7527172407557188288576) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 1062950676525318156) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900812294652502148) (lf 3187075) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 26941189316623) (lf 1008919572671741982) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465225) (lf 1004399483322499084) (lf 5436465225) (lf 5436465225)) (node (lf 62129856700463) (lf 828759098391920660) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704458261) (lf 12214362166) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669491) (lf 109962706092076) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023647) (lf 14161428530) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 103365099356196) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 9371702677753190219800) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575601) (lf 1008922871206674478) (lf 12953575601) (lf 12953575601)) (node (lf 843877) (lf 8560136001704948105224) (lf 843877) (lf 843877)) (node (lf 1148555360443547838) (lf 8707746001783609655338) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 8560226103384309628990) (lf 4630683653)) (node (lf 26941055131685) (lf 1144008871808172062) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 9371873836529263165504) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063144) (lf 114358605185036) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167489035) (lf 1116999920173121560) (lf 5167489035) (lf 5167489035)) (node (lf 3288719405) (lf 11274666024) (lf 3288719405) (lf 3288719405)) (node (lf 132505178595533) (lf 1071972719321268238) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144045712696983758) (lf 9002857866071852417044) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 13826023502) (lf 3691241495) (lf 3691241495)) (node (lf 136902151184567) (lf 7600977387255553949740) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901657) (lf 1044957721847988286) (lf 8120901657) (lf 8120901657)) (node (lf 17114783927) (lf 6567833615037838524454) (lf 17114783927) (lf 17114783927))) (node (node (lf 774711505958748292) (lf 1080947480969199640) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713432342661) (lf 136351656640566) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 130851011411976) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 1071957878195994672) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 134154378182736) (lf 2617368583)) (node (lf 33538124849165) (lf 954863182198259742) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 9150666034429723279432) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 6936741461720796839950) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863667727) (lf 131954482479134) (lf 43433863667727) (lf 43433863667727)) (node (lf 106114751766697) (lf 136350717116456) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745107) (lf 950363985986175012) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 828755800930730020) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893321) (lf 1008913531800387648) (lf 10268893321) (lf 10268893321)) (node (lf 12953559213) (lf 954863182198259758) (lf 12953559213) (lf 12953559213)) (node (lf 679963) (lf 7231754255613330292744) (lf 679963) (lf 679963)) (node (lf 1121531563521933496) (lf 8560226090190170095654) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1035927981061849222) (lf 131951596797976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 123158187999296) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 6936714439023520940044) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 8781695110963702595632) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2751668233) (lf 3211631) (lf 2751668233) (lf 2751668233)) (node (lf 103915728511117) (lf 1116998268757737502) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 9372026966613175435342) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726061) (lf 114358739402766) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436219401) (lf 954857689941966892) (lf 5436219401) (lf 5436219401)) (node (lf 7852236851) (lf 9371873823335123632168) (lf 7852236851) (lf 7852236851)) (node (lf 974937) (lf 14161362986) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 7674647265562168016932) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269899) (lf 900803493189894168) (lf 1269899) (lf 1269899)) (node (lf 139650863194294) (lf 918844280247222318) (lf 139650863194294) (lf 139650863194294)) (node (lf 6241820749) (lf 91268592222216) (lf 6241820749) (lf 6241820749)) (node (lf 16443613373) (lf 97867943788586) (lf 16443613373) (lf 16443613373))) (node (node (lf 128104447402149) (lf 7600977376260437671960) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 139651667968076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 93467883945996) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 104465550524466) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 1071960077756121148) (lf 90117)) (node (lf 128104447402121) (lf 7822347312344609701912) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 139651802185806) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642341) (lf 7231916387398939181068) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92919001325703) (lf 3457393) (lf 92919001325703) (lf 92919001325703)) (node (lf 6936768500368374268044) (lf 1008916274136809502) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 9372026976508780085344) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177933) (lf 6936714443421567451156) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 1080971124496269356) (lf 1204243) (lf 1204243)) (node (lf 7852236837) (lf 11543101484) (lf 7852236837) (lf 7852236837)) (node (lf 974871) (lf 950362887279837232) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 855785095276511268) (lf 2007157) (lf 2007157))) (node (node (lf 12684845205) (lf 1080947480969068568) (lf 12684845205) (lf 12684845205)) (node (lf 1581121) (lf 927853678659469358) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 6567833598545164107784) (lf 1843423) (lf 1843423)) (node (lf 16376496316) (lf 7010609518202224869418) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 1597587) (lf 3375433) (lf 8560226102284798001212) (lf 1597587)) (node (lf 8560118009301034107016) (lf 1080956277062172702) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 9150485886046581620800) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 7674692288364302270476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 1080980466318344222) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418185) (lf 950363984375562252) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 828760197903564820) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14295441557) (lf 927841584031383587) (lf 14295441557) (lf 14295441557)) (node (lf 105015642841239) (lf 131952938975276) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002143725928598) (lf 1728696) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800691) (lf 8560226089090658467876) (lf 8523800691) (lf 8523800691))) (node (node (lf 303139) (lf 7600833261072361553944) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1117015860944044078) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 8707718961494147710984) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 127554758180906) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 129755123646526) (lf 13221568645)) (node (lf 24741897609229) (lf 113254932529182) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 9150666030031676768320) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 134149814779916) (lf 1925227) (lf 1925227))) (node (node (lf 13758472331) (lf 1335326) (lf 13758472331) (lf 13758472331)) (node (lf 7583703087) (lf 1080956277062221864) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579145) (lf 950363984912433172) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 129752305074196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159239) (lf 16107462768) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184553) (lf 9371873825534146887724) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101272265) (lf 15570985064) (lf 15101272265) (lf 15101272265)) (node (lf 1693419988264583272) (lf 96768163708966) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 30239724216359) (lf 7527091320773662916632) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182341) (lf 7822338321638029361206) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258149) (lf 6272559594774731063308) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 9002857881465015205936) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 130857722298476) (lf 13355786375)) (node (lf 103915728511147) (lf 13825064990) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062962225558880396) (lf 9150512914241415659596) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722712141) (lf 96766553096206) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13825597574) (lf 13087604776) (lf 13825597574) (lf 13825597574)) (node (lf 131953275011240) (lf 8265006128515753967656) (lf 131953275011240) (lf 131953275011240)) (node (lf 64327135043605) (lf 1062972118612672548) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 8781415881189735350308) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094446217) (lf 1117002669690388552) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356211743) (lf 13825065006) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 6936642379230459625480) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 6936768498711723900970) (lf 2056315) (lf 2056315))) (node (node (lf 26940786663433) (lf 7600923333064909127704) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 113263120072776) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 90169349013516) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 134152230699056) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 13154844740) (lf 1138821)) (node (lf 101716168319113) (lf 8855392002071987912728) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 139652204838996) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 96766418878476) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187370117) (lf 3375481) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 927853678659469342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1004399483054063624) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 90169885884436) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 105564055535662) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 954857684640055340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777863) (lf 1044957720908464176) (lf 1777863) (lf 1777863)) (node (lf 16712114419) (lf 1098979475154960420) (lf 16712114419) (lf 16712114419))) (node (node (lf 1548429) (lf 92369177608216) (lf 1548429) (lf 1548429)) (node (lf 175926223028284) (lf 1117004865827602478) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 96766150443016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544365527102) (lf 8781496949281563050026) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409359877) (lf 3539273) (lf 127555966140476) (lf 1409359877)) (node (lf 129204227498123) (lf 11543085086) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893214411) (lf 8855355995265201438784) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 103363488743436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403045515) (lf 89620398456856) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 1117015860944044062) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 14161117196) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485263) (lf 846777894948012052) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1004417078730031164) (lf 8120901717) (lf 8120901717)) (node (lf 16712130803) (lf 127554355527716) (lf 16712130803) (lf 16712130803))) (node (node (lf 1351843) (lf 9150359763266782461976) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 107761266884616) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 828760199782613040) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 114362363281476) (lf 11074183301)) (node (lf 59926403964941) (lf 136347495284766) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 8855355999663247949896) (lf 130306155323595) (lf 130306155323595)) (node (lf 7181262891) (lf 81373390077966) (lf 7181262891) (lf 7181262891))) (node (node (lf 918828891447050372) (lf 109964249595934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446957) (lf 105564391079976) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360118984) (lf 1004396186398179364) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695729) (lf 6936723459416915230756) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573011789929414664) (lf 16643981379) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1116998273120780456) (lf 9371900847131911159852) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14564270233) (lf 15973736558) (lf 14564270233) (lf 14564270233)) (node (lf 136905775554745) (lf 8560090982201348735014) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100616656707719) (lf 9371765728147973521432) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 8855392018564662329398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 7231790286609372577804) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 8707746005082144538672) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 16643981342) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 9372026965513663807564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749317144620) (lf 7010609502809062080526) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5435940877) (lf 1008913530189774888) (lf 5435940877) (lf 5435940877)) (node (lf 7717969971) (lf 8265042157312772997160) (lf 7717969971) (lf 7717969971)) (node (lf 134704738771141) (lf 122607895887910) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057660081) (lf 6936768495413189017636) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139161) (lf 1117015865977405536) (lf 14564139161) (lf 14564139161)) (node (lf 69823350956063) (lf 16643981358) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 6936714436824497684488) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 9002803834970951778346) (lf 2056435) (lf 2056435))) (node (node (lf 57727649128485) (lf 9371810764144247308312) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 136352864600136) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 828755799320117260) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 1062950679075455026) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 15839199340) (lf 1138823)) (node (lf 128105521225897) (lf 9150593950447406153752) (lf 128105521225897) (lf 128105521225897)) (node (lf 119311039013001) (lf 136355548954736) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807456308923179341512744) (lf 97865930522636) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812293645844612) (lf 3473785) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189349391) (lf 1117004865827602462) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465229) (lf 14966390792) (lf 5436465229) (lf 5436465229)) (node (lf 62129856929839) (lf 6936741465019331723284) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1677893651) (lf 139646432993326) (lf 1677893651) (lf 1677893651)) (node (lf 105015777091763) (lf 8855256905078282829868) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023635) (lf 14966718512) (lf 2023635) (lf 2023635)) (node (lf 16712114389) (lf 8560136017098110894116) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777399830) (lf 7600815246673852039192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575613) (lf 1080977167783411758) (lf 12953575613) (lf 12953575613)) (node (lf 1585320401457315920) (lf 12349145096) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204578824383) (lf 104465013653546) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 7674728344649111994430) (lf 2483134469)) (node (lf 1053936882281627786) (lf 954857684640038942) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 8265069192104676802624) (lf 13893197963) (lf 13893197963)) (node (lf 132506789159081) (lf 104463000387596) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624500363) (lf 10939990040) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 1144050653250650142) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7584096337) (lf 116010825924622) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796814) (lf 1098979474081218580) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691192343) (lf 13691543628) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 8855337969871575646252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 14161510460) (lf 6510288921) (lf 6510288921)) (node (lf 17114783987) (lf 6567806593440074252326) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351717) (lf 918817891967942680) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 116560447045686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 8707908112678497615880) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 97868346441776) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3473761) (lf 127557308317776) (lf 1105927)) (node (lf 33538393350157) (lf 900819985864507422) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886871693) (lf 8265096218100487585864) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 8707601871202370748430) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154370575) (lf 116561319460894) (lf 3154370575) (lf 3154370575)) (node (lf 7583703081) (lf 116559507521576) (lf 7583703081) (lf 7583703081)) (node (lf 696403) (lf 122607895871524) (lf 696403) (lf 696403)) (node (lf 111225344864161882050265136) (lf 91270471270436) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1261056275853246472) (lf 918841539252813888) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1548349) (lf 12214255662) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 5460866824533992112136) (lf 761883) (lf 761883)) (node (lf 136905641107641) (lf 8781496947082539794470) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1035927981128999074) (lf 113259898847256) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6912811079) (lf 112163071557696) (lf 6912811079) (lf 6912811079)) (node (lf 15638241477) (lf 6493992581253686394892) (lf 15638241477) (lf 15638241477)) (node (lf 3522841) (lf 8781587024572645507120) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1677795335) (lf 3309933) (lf 1677795335) (lf 1677795335)) (node (lf 103915728511141) (lf 927847081589604382) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 8855446074954330406990) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177963) (lf 104463134605326) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288440841) (lf 13087637548) (lf 3288440841) (lf 3288440841)) (node (lf 133052920774802) (lf 8855355982071061905448) (lf 133052920774802) (lf 133052920774802)) (node (lf 1098997070630109332) (lf 1004406082405629994) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1085498367919390896) (lf 828760198977306660) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2080595987) (lf 819738698689265688) (lf 2080595987) (lf 2080595987)) (node (lf 69823216607263) (lf 1008911876090232878) (lf 69823216607263) (lf 69823216607263)) (node (lf 1126021966727823514) (lf 6494001586253917896712) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16846332141) (lf 8560090984400371990570) (lf 16846332141) (lf 16846332141))) (node (node (lf 97318121824421) (lf 8855337958876459368472) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 123158993305676) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 7674611223571009454092) (lf 16577847527) (lf 16577847527)) (node (lf 3424553) (lf 9002857882564526833714) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 104466221613116) (lf 1204363)) (node (lf 8560118009301034123428) (lf 11274616862) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 7600959383852160712768) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404841) (lf 1071957875780075532) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 61026184060967) (lf 1080977167783411742) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192783) (lf 116010825908236) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438094895) (lf 6936768486617095995412) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268876947) (lf 13087719478) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 112161729380396) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 14966734898) (lf 1826967) (lf 1826967)) (node (lf 8121147507) (lf 8560145024297365651492) (lf 8121147507) (lf 8121147507))) (node (node (lf 1581209) (lf 774702701878804504) (lf 1581209) (lf 1581209)) (node (lf 106115557171377) (lf 1080980466318344238) (lf 106115557171377) (lf 106115557171377)) (node (lf 876647) (lf 8781496930589865377800) (lf 876647) (lf 876647)) (node (lf 1148555359906676926) (lf 107763548586026) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 8707800055974254477374) (lf 4630814725)) (node (lf 33538393350187) (lf 376862) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388872717) (lf 8855392024062220468288) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 8707908114877520871436) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167489029) (lf 107213658325022) (lf 5167489029) (lf 5167489029)) (node (lf 35737416622121) (lf 900812289283047464) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573321) (lf 14966439950) (lf 123709085573321) (lf 123709085573321)) (node (lf 1974385) (lf 103364025614356) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 14228414548) (lf 10268893331) (lf 10268893331)) (node (lf 101717107875993) (lf 8855355984270085161004) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272277) (lf 1062972120357503038) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 828759099599880230) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026915284316102818) (lf 1116976278525034520) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125908377215173) (lf 139650191573046) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 134149546344456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 12349472816) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 8781713156148537688168) (lf 2617434119)) (node (lf 59927477723173) (lf 1008906378532012062) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886822541) (lf 9372026963314640552008) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 7010528438015769264142) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597698182) (lf 136350381572126) (lf 9597698182) (lf 9597698182)) (node (lf 132503030833321) (lf 139649252048936) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728707) (lf 1004407181514620964) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 6936741473815424745508) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416393367) (lf 1080969474624847936) (lf 12416393367) (lf 12416393367)) (node (lf 1581245) (lf 1008906378532012078) (lf 1581245) (lf 1581245)) (node (lf 1007691) (lf 76974940848136) (lf 1007691) (lf 1007691)) (node (lf 1121531563521802424) (lf 127554489745446) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1384489) (lf 136349643374616) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 131954281152576) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 7010501415318493364236) (lf 15906676901) (lf 15906676901)) (node (lf 3473695) (lf 127555160834096) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899151881) (lf 3244399) (lf 4899151881) (lf 4899151881)) (node (lf 130304812916909) (lf 1144019866924613662) (lf 130304812916909) (lf 130304812916909)) (node (lf 113813078204559) (lf 8855446078252865290324) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 6272631656766815633428) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080049508360) (lf 954870334929666092) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3422855189) (lf 8855446054063609479208) (lf 3422855189) (lf 3422855189)) (node (lf 729111) (lf 14966669354) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 8560090981101837107236) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269909) (lf 918817891967811608) (lf 1269909) (lf 1269909)) (node (lf 139650863194294) (lf 927851479636181038) (lf 139650863194294) (lf 139650863194294)) (node (lf 794719) (lf 7231889363602151653384) (lf 794719) (lf 794719)) (node (lf 16779215084) (lf 846777896424407082) (lf 16779215084) (lf 16779215084))) (node (node (lf 101716705222823) (lf 8265060162915189489688) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455614661) (lf 116562057658446) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 6567833600744187363340) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 8707800049377184710706) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 1098981675520393276) (lf 90119)) (node (lf 101716705222821) (lf 8855364980474223640600) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147913) (lf 123159530176596) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454227529) (lf 7674638245168773726220) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488486564) (lf 1080973869248479262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 9372063005305799114848) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177901) (lf 7010501419716539875348) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422724115) (lf 1116987276527599660) (lf 3422724115) (lf 3422724115)) (node (lf 7852236821) (lf 900814488306303020) (lf 7852236821) (lf 7852236821)) (node (lf 103367511432038938879508502) (lf 1004406082808283184) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306159701) (lf 936849888569327652) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12684845197) (lf 1116976278524903448) (lf 12684845197) (lf 12684845197)) (node (lf 35738356260913) (lf 954875276826345518) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827023) (lf 7674638242969750470664) (lf 1827023) (lf 1827023)) (node (lf 2089087) (lf 7231970447087142141994) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 8707800054874742849596) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 1144006672784883742) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663051) (lf 9371846814931498893376) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 8560136003903971360780) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 34637770743823) (lf 1117009263874179102) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436448841) (lf 1004407179904008204) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735783) (lf 6936777493816350752788) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235077) (lf 927841584031490102) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322675) (lf 136350985551916) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 1827000) (lf 1777753) (lf 1777753)) (node (lf 7986896951) (lf 8707800041680603316260) (lf 7986896951) (lf 7986896951))) (node (node (lf 319523) (lf 7822194189957278826520) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1144037459110920238) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 8781505937789120135176) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 129753781469226) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 130854635290686) (lf 10000375941)) (node (lf 59926403964965) (lf 116553870065694) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 9372026958916594040896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 6493920524759159963662) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 1597470) (lf 11610988677) (lf 11610988677)) (node (lf 35737416605737) (lf 1116985074618056744) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353741) (lf 14161182740) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913457) (lf 6494001601647080685604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 819738705199775878) (lf 16107724912) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136902151184537) (lf 8265096202707324796972) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711950553) (lf 15571083368) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583256) (lf 828760199111524390) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88859811120685952419553314) (lf 7600878297068635340824) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172896167502018) (lf 9371864823832450269238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 6493920523659648335884) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 103365904662576) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 134156257230956) (lf 10134610055)) (node (lf 97318390292621) (lf 14227767326) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 8855446073854818779212) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129722662989) (lf 7010564466812788293646) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113259295359110) (lf 878307491728326696) (lf 113259295359110) (lf 113259295359110)) (node (lf 131954281685164) (lf 8855301938875533361192) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762974726248130400632900) (lf 14161313828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 93469494558756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119309428007061) (lf 927853686511222860) (lf 119309428007061) (lf 119309428007061)) (node (lf 69823350956087) (lf 14227767342) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 81372987424776) (lf 1826971) (lf 1826971)) (node (lf 8523833459) (lf 7010555475006696325162) (lf 8523833459) (lf 8523833459))) (node (node (lf 57727649128487) (lf 7822284261949826400280) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259987013) (lf 116561655005256) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 91268860657676) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 846777896961278002) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1098992670636671056) (lf 1204357)) (node (lf 128105521160357) (lf 9150539907251877609496) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 131956428636256) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 6936777489418304241676) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488437388) (lf 954875276826345502) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 122607895642120) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906480301) (lf 6567788569145960087572) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 107215269134382) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1008900880973807660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023641) (lf 1062965522348212272) (lf 2023641) (lf 2023641)) (node (lf 136905641320661) (lf 12349374500) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12684796045) (lf 7084306412609045069848) (lf 12684796045) (lf 12684796045)) (node (lf 1441187619047702576) (lf 1144026463994478638) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12986944728738600517712) (lf 8560090965708674318344) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884494345342271550) (lf 9002857878166480322602) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 129754989428796) (lf 2483101701)) (node (lf 94569476931722) (lf 900814488306286622) (lf 94569476931722) (lf 94569476931722)) (node (lf 15772262603) (lf 9150503900445091135552) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 7674701295563557027852) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 107212584501272) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585063) (lf 1144037459110920222) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192777) (lf 14966423564) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 855785094202769428) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1677910035) (lf 13087801408) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925142) (lf 7600959372857044434988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 1062965523153518652) (lf 5973385241) (lf 5973385241)) (node (lf 17114800375) (lf 129753378816036) (lf 17114800375) (lf 17114800375))) (node (node (lf 1368227) (lf 9371720692151699734552) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 109963377180726) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 8560226073697495678984) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 7010564485504485965872) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 8707908145663846449220) (lf 13221666949)) (node (lf 33538393350181) (lf 139646432821278) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 9371864833728054919240) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 6272631653468280750094) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 112163272884254) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 109962437656616) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670284) (lf 950356289404665892) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722499121) (lf 7674593222366639472676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1261056275853262868) (lf 16644595832) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1116998273120780440) (lf 8855446056262632734764) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711884953) (lf 16376291444) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456441) (lf 1044936279760633894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 127005875314855) (lf 105563317338136) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 9371900852629469298742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 8707529812508821061644) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 107763951239216) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 17046683678) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 9372062994310682837068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016382146554406048989228) (lf 8707709957593427836942) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288457225) (lf 1144021519011135528) (lf 3288457225) (lf 3288457225)) (node (lf 100067571941522) (lf 8855337967672552390696) (lf 100067571941522) (lf 100067571941522)) (node (lf 134704470204565) (lf 1044957720237375526) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 8560081973902582349860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119309428007049) (lf 756688302966554648) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638307647519) (lf 17046683694) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056395) (lf 7010501413119470108680) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 96768432144426) (lf 2056427) (lf 2056427))) (node (node (lf 57727112224777) (lf 7527172385566955733016) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 139651399532616) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 6936741460621285212172) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 1098979476094484530) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 16376070260) (lf 1204359)) (node (lf 128104984289417) (lf 9150666008041444212760) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 139654083887216) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 846777894411141132) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454317793297612932) (lf 3506553) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060971) (lf 1144026463994478622) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412361) (lf 1004392886252634124) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 8707628896098669903892) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46730922074131) (lf 12214255651) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957927) (lf 9150404810258172526636) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728663) (lf 950362887414054962) (lf 1728663) (lf 1728663)) (node (lf 16443547861) (lf 8707709969688055742500) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960982613777399822) (lf 7822176175558769311768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389105) (lf 1117005965339246638) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101272273) (lf 7231970428395444469768) (lf 15101272273) (lf 15101272273)) (node (lf 140204310388927) (lf 7674728333653995716650) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 8560172060188781084734) (lf 4630618117)) (node (lf 128654337392778) (lf 1080958476085461022) (lf 128654337392778) (lf 128654337392778)) (node (lf 8634004080183119200394) (lf 8855365002464456196160) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835670185) (lf 107761535320076) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 94569274638376) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 122607895691278) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144046262788374734) (lf 12349243412) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2080563219) (lf 13691805772) (lf 2080563219) (lf 2080563219)) (node (lf 106115288719529) (lf 9150485875051465343020) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901705) (lf 12617244732) (lf 8120901705) (lf 8120901705)) (node (lf 16577880247) (lf 6936741474914936373286) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274378863047984037892) (lf 927825091356901400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 123157516910646) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 846777896827060272) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 8781713142954398154832) (lf 1006706695)) (node (lf 59927477755949) (lf 918834384642424862) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306155323589) (lf 9150539933640156676168) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 6936723447322287325198) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301854223) (lf 123158389325854) (lf 5301854223) (lf 5301854223)) (node (lf 7583834161) (lf 123156577386536) (lf 7583834161) (lf 7583834161)) (node (lf 680003) (lf 950362886474530852) (lf 680003) (lf 680003)) (node (lf 13577312605488510795824) (lf 6494019616045590200356) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893333) (lf 927847087293972544) (lf 10268893333) (lf 10268893333)) (node (lf 4362575917) (lf 864791188308672558) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 6493884492663606050824) (lf 680011) (lf 680011)) (node (lf 136904835801273) (lf 103365233573926) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1035920284480454790) (lf 116558433779736) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893181639) (lf 113262583201856) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 6567779557548658819084) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 114361021104176) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852209159) (lf 3342701) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318390243469) (lf 954868679756480542) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967755) (lf 9371954909019137376334) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873101) (lf 7674728318260832927758) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435924489) (lf 900814494413422636) (lf 5435924489) (lf 5435924489)) (node (lf 4094058533) (lf 9150503887250951602216) (lf 4094058533) (lf 4094058533)) (node (lf 1098995421161226388) (lf 950373881993625642) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085498367650955440) (lf 6936777502612443775012) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2080595979) (lf 10200793112) (lf 2080595979) (lf 2080595979)) (node (lf 140200686117047) (lf 1080969471201902638) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 6567788562548890320904) (lf 6510321749) (lf 6510321749)) (node (lf 16846332093) (lf 8707664936990316838954) (lf 16846332093) (lf 16846332093))) (node (node (lf 101716168335525) (lf 9150485864056349065240) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135164195684672269221896) (lf 131955086458956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 8707628891700623392780) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 103366038880306) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 7674728343549600366652) (lf 1335435)) (node (lf 8560081976655523119240) (lf 864783491727163422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 7822320312737077985344) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 12349177868) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 1117005965339246622) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510223439) (lf 122607895674892) (lf 6510223439) (lf 6510223439)) (node (lf 110621361578709332567834670) (lf 8560081965106489327636) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 117108257235091) (lf 878307492667850806) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091735) (lf 113261241024556) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023623) (lf 127558315606120) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 8707718976887310499876) (lf 8523817079) (lf 8523817079))) (node (node (lf 1843353) (lf 6715389545532692463640) (lf 1843353) (lf 1843353)) (node (lf 12953559225) (lf 1117009263874179118) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 103363220307976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148553160883421374) (lf 8560226092389193351210) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 8781587032269226901566) (lf 9463472261)) (node (lf 26941055131661) (lf 105557411610654) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 9150539929242110165056) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150634525732254580904) (lf 127552744914956) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5167751181) (lf 94568939094046) (lf 5167751181) (lf 5167751181)) (node (lf 3288719401) (lf 918826688060964904) (lf 3288719401) (lf 3288719401)) (node (lf 132505178595529) (lf 950349691261059092) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 104463537258516) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 14228676692) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297257) (lf 9371864818334892130348) (lf 136901614297257) (lf 136901614297257)) (node (lf 14564368585) (lf 14161576004) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957968363702) (lf 7010555472807673069606) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412490009117514285188) (lf 1143997876691910680) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 8855337975369133785142) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 6493893502061884063756) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 7010609521500759752752) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 129757942218856) (lf 9597689991)) (node (lf 59926403915789) (lf 12885426206) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697860) (lf 9372062992111659581512) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15772246187) (lf 8707628892800135020558) (lf 15772246187) (lf 15772246187))) (node (node (lf 113259295359110) (lf 136352529055774) (lf 113259295359110) (lf 113259295359110)) (node (lf 132504104607917) (lf 7379562412976084877352) (lf 132504104607917) (lf 132504104607917)) (node (lf 1990867) (lf 950373881590972452) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 7010528450110397169700) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715094462601) (lf 1080971125838446656) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548461) (lf 12885426222) (lf 1548461) (lf 1548461)) (node (lf 614427) (lf 6493893499862860808200) (lf 614427) (lf 614427)) (node (lf 9187586568371679461560) (lf 134151559610406) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 26940786663461) (lf 139648178307096) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 136352327729216) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 7674584201973245181964) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 8781713125362212110384) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899282953) (lf 3342703) (lf 4899282953) (lf 4899282953)) (node (lf 130304007577741) (lf 918844280247222302) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717199) (lf 9150666041026793046100) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177957) (lf 6493992585651732906004) (lf 16175177957) (lf 16175177957))) (node (node (lf 1225023082331226124) (lf 1008900885470511148) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 7852154917) (lf 9372026945722454507560) (lf 7852154917) (lf 7852154917)) (node (lf 778263) (lf 950357389721616432) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 9002812838871671652388) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269901) (lf 927825091356770328) (lf 1269901) (lf 1269901)) (node (lf 17047224511) (lf 1080973869248479278) (lf 17047224511) (lf 17047224511)) (node (lf 778319) (lf 7674611221371986198536) (lf 778319) (lf 778319)) (node (lf 16779215036) (lf 855785095679164458) (lf 16779215036) (lf 16779215036))) (node (node (lf 97318121824393) (lf 8855355973274968883224) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 123159127523406) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 828759097855049740) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 129754318340146) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 12617973820) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 9150512885654113337368) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 131955623329876) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 8707655913298387664908) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110512261111943) (lf 3506545) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707655931444491223180) (lf 1117002666804314142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 1004392885984198664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057627309) (lf 7674584206371291693076) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 1335342) (lf 10134659219) (lf 10134659219)) (node (lf 7852040213) (lf 918828887084220460) (lf 7852040213) (lf 7852040213)) (node (lf 1777875) (lf 950363986791481392) (lf 1777875) (lf 1777875)) (node (lf 7852679253) (lf 1044936279626416164) (lf 7852679253) (lf 7852679253))) (node (node (lf 1220749) (lf 1143997876691779608) (lf 1220749) (lf 1220749)) (node (lf 1441187619047702576) (lf 1008918473160097838) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2089183) (lf 8560081958509419560968) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902529118) (lf 7674692304856976687146) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3424585) (lf 114361826410556) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 94561087356958) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 7600977398250670227520) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 8707709956493916209164) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 61027123585067) (lf 1144030862041055262) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192781) (lf 1062972117002059788) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 9002812830075578630164) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408773) (lf 1008906383028650038) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 139649520484396) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 1004407183125233724) (lf 6510288981) (lf 6510288981)) (node (lf 8523800679) (lf 114360215797796) (lf 8523800679) (lf 8523800679))) (node (node (lf 352291) (lf 8264916047727113371672) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 1117024657037197358) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 104462731952136) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 130853293113386) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 134153170223166) (lf 11074117765)) (node (lf 33538124898317) (lf 123151745138718) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114897932) (lf 7600977402648716738632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 6936642382528994508814) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758472325) (lf 105564055535646) (lf 13758472325) (lf 13758472325)) (node (lf 3288703017) (lf 1144006672784932904) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353737) (lf 14966489108) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 6567788577942053109796) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253401) (lf 16643981347) (lf 1253401) (lf 1253401)) (node (lf 136901614182553) (lf 8855392013067104190508) (lf 136901614182553) (lf 136901614182553)) (node (lf 15101272217) (lf 15839420524) (lf 15101272217) (lf 15101272217)) (node (lf 1693419988264484952) (lf 6936777503711955402790) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 88859811084653856798556166) (lf 7822239225953552613400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 7822347328837284118582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 6936642381429482881036) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 7674701315354766327856) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577771) (lf 15033171998) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 9371954907919625748556) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 855785093800116238) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1006739465) (lf 900812295390167080) (lf 1006739465) (lf 1006739465)) (node (lf 131954281685160) (lf 7527172394363048755240) (lf 131954281685160) (lf 131954281685160)) (node (lf 102762089264516544363790356) (lf 14966620196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 6567833613938326896676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393353) (lf 1008918477656555596) (lf 12416393353) (lf 12416393353)) (node (lf 35738356146207) (lf 15033172014) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728715) (lf 6125057697579801018376) (lf 1728715) (lf 1728715)) (node (lf 8523833451) (lf 7231916403891613597738) (lf 8523833451) (lf 8523833451))) (node (node (lf 57727112241161) (lf 8855301930079440338968) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 123158724870216) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 6494019602851450667020) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 855785096216035378) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 13960151120) (lf 1335429)) (node (lf 128104447385737) (lf 9371900836136794882072) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 136354475212896) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820872) (lf 7010564465713276665868) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 756688309476966532) (lf 3424633) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189349415) (lf 1008918473160097822) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412365) (lf 1071972718918615048) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 91269397528596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 131954482479150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 100067101294636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777815) (lf 1062972119417978928) (lf 1777815) (lf 1777815)) (node (lf 16443662549) (lf 7010609514903689986084) (lf 16443662549) (lf 16443662549))) (node (node (lf 103364428988556) (lf 7379454317788934766616) (lf 103364428988556) (lf 103364428988556)) (node (lf 175926223028272) (lf 954876376337989678) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 846777894142705672) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 115457101795695841518534718) (lf 103365502009386) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 130854501072956) (lf 4630585349)) (node (lf 128654404575394) (lf 918828887084204062) (lf 128654404575394) (lf 128654404575394)) (node (lf 13758980235) (lf 9371864829330008408128) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 8707718963693170966540) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 774708756306296856) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 1117024657037197342) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 950349690858405902) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017742) (lf 936849887495585812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080579607) (lf 13423108168) (lf 2080579607) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 7822320301741961707564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1062972120223285308) (lf 6510288969) (lf 6510288969)) (node (lf 16712130791) (lf 130852890460196) (lf 16712130791) (lf 16712130791))) (node (node (lf 1400995) (lf 10200924184) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 112162400469046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 8707800026287440527368) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 8560090987698906873904) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 8707908152260916215888) (lf 13221798021)) (node (lf 26941055082509) (lf 12214255646) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 8265069196502723313736) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 6936714440123032567822) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080497675) (lf 116553869975582) (lf 2080497675) (lf 2080497675)) (node (lf 4362477609) (lf 112161460944936) (lf 4362477609) (lf 4362477609)) (node (lf 1080987069898670280) (lf 1004399484933111844) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129454063665) (lf 8560036937906308562980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573011789929414664) (lf 17046986878) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1116994424628641944) (lf 9150666019036560490540) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 761931) (lf 16376389748) (lf 761931) (lf 761931)) (node (lf 136905641238745) (lf 12349390886) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127005875298439) (lf 109961363914776) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 9371954895824997842998) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 81373255860236) (lf 15906709733) (lf 15906709733)) (node (lf 3473689) (lf 8560226095687728234544) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884139) (lf 900825483422728222) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465358) (lf 8855392031758801862734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429720636300764741676) (lf 103363622961166) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5435940873) (lf 819749701120606252) (lf 5435940873) (lf 5435940873)) (node (lf 133053122240674) (lf 9150485872852442087464) (lf 133053122240674) (lf 133053122240674)) (node (lf 1098997070630109380) (lf 14966636582) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1085498367919587536) (lf 8707655926492527198244) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7969822186296669536392) (lf 774702701744472088) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823216672815) (lf 918839882200645678) (lf 69823216672815) (lf 69823216672815)) (node (lf 1663131) (lf 8560027915313891016712) (lf 1663131) (lf 1663131)) (node (lf 17114816755) (lf 6936777505910978658346) (lf 17114816755) (lf 17114816755))) (node (node (lf 57727649128457) (lf 7600959361861928157208) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 113263388508236) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 7010528436916257636364) (lf 15638257863) (lf 15638257863)) (node (lf 3227943) (lf 12349489202) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8707718990081450033212) (lf 1335431)) (node (lf 128105521160329) (lf 9372026936926361485336) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 139654620758136) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803303) (lf 855785093665898508) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 900812294652502150) (lf 3539321) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 34637904994343) (lf 954876376337989662) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 950356287794053132) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574767) (lf 93468420816916) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704425491) (lf 12215148598) (lf 5704425491) (lf 5704425491)) (node (lf 101717107957911) (lf 105564659515436) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827015) (lf 950363986925699122) (lf 1827015) (lf 1827015)) (node (lf 1117027414004498644) (lf 9002857874867945439268) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10551960982613777367054) (lf 9150341748868272947224) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575609) (lf 1144027563506122798) (lf 12953575609) (lf 12953575609)) (node (lf 123709958062288) (lf 7674692286165279014920) (lf 123709958062288) (lf 123709958062288)) (node (lf 1148555360443678942) (lf 8560172049193664806954) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 107764890763326) (lf 2483200005)) (node (lf 1417261) (lf 1116987273641295902) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9150512907644345892928) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 8707800028486463782924) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 1116982327987077144) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 9150359772062875484200) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573325) (lf 950362884998135822) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144046262788341966) (lf 7010609506107596963860) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 2080563207) (lf 13825761358) (lf 2080563207) (lf 2080563207)) (node (lf 106115288719513) (lf 9371846803936382615596) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 14966816828) (lf 5973286937) (lf 5973286937)) (node (lf 17114783975) (lf 93469628776486) (lf 17114783975) (lf 17114783975))) (node (node (lf 125905692598437) (lf 954846689523777560) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 131953610063926) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 129751499767816) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 1044936280431722544) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 129756331606096) (lf 2617319431)) (node (lf 59926672416781) (lf 927841584031383582) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 8855446071655795523656) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 7010510423617259749390) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 131952334995486) (lf 5301985295) (lf 5301985295)) (node (lf 91882494649641645491191848) (lf 131952670539816) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 679955) (lf 1004406082002976804) (lf 679955) (lf 679955)) (node (lf 13577312605488242360368) (lf 6567806592340562624548) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84122774184073) (lf 1008911880586788928) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 900819985864507438) (lf 12953559213) (lf 12953559213)) (node (lf 1007699) (lf 6936606350433440595976) (lf 1007699) (lf 1007699)) (node (lf 1121531563521933528) (lf 8560145025396877279270) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8486322021408760414342) (lf 123155503644696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 116561118134336) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 828752500785184780) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 8707908134668730171440) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1677795333) (lf 3162479) (lf 1677795333) (lf 1677795333)) (node (lf 130304007577765) (lf 1080969471201902622) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967751) (lf 9150666037728258162766) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726093) (lf 107761669537806) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436219405) (lf 918828892922937388) (lf 5436219405) (lf 5436219405)) (node (lf 4094058517) (lf 8855364989270316662824) (lf 4094058517) (lf 4094058517)) (node (lf 729159) (lf 1004417077522071594) (lf 729159) (lf 729159)) (node (lf 1085497268139327664) (lf 7010564478907416199204) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1269907) (lf 864774695634059288) (lf 1269907) (lf 1269907)) (node (lf 12886466742) (lf 1116998268757737518) (lf 12886466742) (lf 12886466742)) (node (lf 6510321741) (lf 8560036922513145774088) (lf 6510321741) (lf 6510321741)) (node (lf 16846266557) (lf 8781451913285289263146) (lf 16846266557) (lf 16846266557))) (node (node (lf 92919941079177) (lf 9371846792941266337816) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 136353133035596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 9002776796880513089548) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 8560145031993947045938) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 8560172059089269456956) (lf 1597579)) (node (lf 8560118005452542083208) (lf 900812289282998302) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 8265042170506912530496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915945) (lf 7010609501709550452748) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 34637770743847) (lf 1144027563506122782) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965263) (lf 950362884863918092) (lf 7583965263) (lf 7583965263)) (node (lf 110620845065368920025317422) (lf 8707655917696434176020) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408787) (lf 918834390481076278) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 116559775957036) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 129756533555308) (lf 1630359) (lf 1630359)) (node (lf 8121147495) (lf 104464611000356) (lf 8121147495) (lf 8121147495))) (node (node (lf 1843393) (lf 94568200896536) (lf 1843393) (lf 1843393)) (node (lf 12953526449) (lf 1144030862041055278) (lf 12953526449) (lf 12953526449)) (node (lf 1892581) (lf 7231979435594699227144) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 8707800044979138199594) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 114361960628286) (lf 10000343173)) (node (lf 59926672416811) (lf 109955994992670) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 9371900858127027437632) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 129751768203276) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9887797121270128132100) (lf 107213926793246) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362477615) (lf 927833887449923624) (lf 4362477615) (lf 4362477615)) (node (lf 132506252353743) (lf 950357387842568212) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 114359142055956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 15033720928) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 7822347323339725979692) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711885013) (lf 14161674320) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 8560081975002093977638) (lf 2039929) (lf 2039929))) (node (node (lf 1026913085091496068) (lf 100065759117336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377247941) (lf 9150485880549023481910) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 7674485122781442850828) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 7231970450385677025328) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 130857453863016) (lf 10134560903)) (node (lf 59927477723149) (lf 13422362654) (lf 59927477723149) (lf 59927477723149)) (node (lf 936861435992506508) (lf 8265069198701746569292) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224444023324234301610) (lf 7010555459613533536270) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113259295359110) (lf 139651063988254) (lf 113259295359110) (lf 113259295359110)) (node (lf 132504104607913) (lf 7527136365566029725736) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728659) (lf 1004417077119418404) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 7674611236765148987428) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268876937) (lf 1080973872671359048) (lf 10268876937) (lf 10268876937)) (node (lf 1564735) (lf 13422362670) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 78074452492296) (lf 1007643) (lf 1007643)) (node (lf 1121531562716496056) (lf 6567833617236861780010) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 22542605918217) (lf 7379562404179991855128) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 139650862661696) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 8560027917512914272268) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 129754184122416) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926082057) (lf 3375473) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 927851479636181022) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 9372026969911710318676) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 6567779561946705330196) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1225023082331226120) (lf 1008913530458210348) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 7852154901) (lf 9372062974519473537064) (lf 7852154901) (lf 7852154901)) (node (lf 974919) (lf 116010826203184) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 97867541135396) (lf 16846315699) (lf 16846315699))) (node (node (lf 1548443) (lf 954846689523646488) (lf 1548443) (lf 1548443)) (node (lf 139650863194294) (lf 1117002666804314158) (lf 139650863194294) (lf 139650863194294)) (node (lf 1040479) (lf 8560054936911655288840) (lf 1040479) (lf 1040479)) (node (lf 16779149500) (lf 1062950678538584106) (lf 16779149500) (lf 16779149500))) (node (node (lf 128104984289447) (lf 9150503878454858579992) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 131955220676686) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 6936768482219049484300) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 134152364916786) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p33489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a629784af0b19479e450889f234d472640588131142215c3ea88552392064a8d0d1a1025e21640c987df902e1f7a8f2c3031dfd20164488804a3c705348f0c8510f9b22443e651df8e5e477639585baa2f745ec0c951db9016204c45088570faa21540c985530b1d46761b2919d234d45de8bb889ea3b31aa424051b7a36e1f528ebc7710ede16ea380c4dd0ede1c0241fc7dd107e0e328eac4d909e5474e1da84eea3a3204c8c18194a39f136427751cd90ae21528e5c12309e5424e08482ec8133424c0a64097812e002404c51898c464622897c5eb0b9e44ba8e4c4fb0b1d471e16a838e8c2b219430a51c589a6470e08c84e8a3830b041c751bd8e5a161c38587110ed246f28dfc7690f3146f63cb91bb8d421a942dd51b98d2e1e2a8dbc8a1109946d61808f0ca31f14b4269918ea36741d41c591b190aa20fe42b88128f97134c296812f023205343e487cb114222743ea883f0326154c27451af8a9218bc3af51ad909a46ae450889ea3531a0c3bf51a78afe1ca41b28788a34b213483a51a38afe1ca41b88788a34314cc2c7519f8f12467644f88a10243202c1c5411b8242046c012519b87aa10828c9c4d30aea464a8ccd0a709d1464e08c9192a32f0fe4412c83f113a2092420c891108146562698527232713a48c8d0a720e9463e274814d231b20fc44e87caa31717ac3cb51898e5a161c30b85bb0ee21a843cb518781aa03fa8c2c70b0e2216ea8c1c8570fb946061af8192a2ff1d148bec85510ae22528bdc38b22f31f548bbc8a1101545d609f8739065906d601d81b4a2e714f42785171876a13c28b7c53902a1454605390dca16717ec2fc8522911306b42fd90b2869706b41a583210a4617ec8a8434b835a074c1a5872f1111432e2d885b5219545b62da85a900c207528b5c89522d3215c3e851678b9e18e28b2c5cf0d1d458e27687168467194c0538271046545860588572a2bf1524291515d8ca608ba8adc52102dd443e0d8910ea2b3192415480a1044d455e2f881ff222542ee285850d217545562f586b0a2a702841508226a2a301b40ea514f815a08c28a6c3a3087e0eca8a5c1b10dfa0bc240fc84b103d45263f587e0a28f06c42d182f0a28b114c2b9514387ae10828a0c4510ae544fe323866ea27b0e5417351358d7a44d289dc3d9004944e604f80bea26f0e8c27183b0a26b191433551338a7a148a898cca50c7544be36d863aa16701b40eb48898bf6148a3b0c04d21651d663ac850d0ec1219e4448866a25b1e4c358512b9142222a894c7f90f4e435a893c5b10d611e863d080068f4b1e9400351258cb615ca891c88910e10f361d2845b079944861d185cb09c60eca834c1ab20d1113e2278572a23f05443d8c7b10fa544762b68460837f06ac2ea81bea237176c88cc1ab037d445e1d283cca22b01b429141b98356011c13f81b8a227019c0ea51118bbe06ee0d581baa1bf06ac86f50d983564362887c10921d521d633887ad8f5a21d23f5c8990fd51fbe0d5804f0bc206fa3d1c7eb0f4621b433547a78f4e1fba886c64f0ca215ca885c6ff0f0144261d48572a20f050c19847f78fda226c3fb50f983e606ac88381bd0b3e168487c51078012002c0ea85a9046144163298230838306ac00581c0a20706ac0e051018fea1eda87fc3a5009e17841e450fd874a013c2f083caa1f706ac2ea81ba8feb22643fa50f983aa004c11850f7a152063a87ac0bf10e61eee42587baa1e714f427950f18f7243be444881ca1db005400d80daa1d71bf417950e9813e092c05f50e7835606e2872c1ab009e17840de50e390e21f9644487e4a1c319740598232a1bf177c37e82f3001a070242fc7a710be167286ec6590461436e3fa889910d9436617682ef001a168c0e050d7834e016415081c6a1ab1efc869c8a10fa943460698b7481c717643bd40e181c2004c07150cf8dfa1c5a866c1b1219705dc1794d6386060c1c6b14b3580ae179c0e34ab7956e182c59a50c98c6e08242e7828aa18f05e40598572a18b142428380ab015e15ca861c64d0752114c2dd86ad0869430638e8747217f0e3c85ec88f1122203a85dc5830b2a1e5c2b684808c832214414463f8c82167c31f50b985aa0afc4dc4b2985860ae459450b78b06136429d85229adf07940ee8d6ea16b160c25b842b0905329620583fd0a45328e6518ca50a451abe32d823088471954357441d8846142c20e50b3874a13b42ee83cca16306ac2f081c08cab195c32a8572a15f10c42b98655091142b62a5816ea15725c406b897ca15305dc0bc8024a14f213c852c89d107d428e2138440907306ac0d6821e8f23161c29187910ae51ebe3d7883889fb140c27e8788a14316141ea842b096a120a84fc58309760f54243509d8b0613042cb509b8856117284cc6ff05e51ade32c82348d6b1adc2d486b4a12f160429c812f032e42560a890938faa22843e450918e720df2847c789211b1f7442b88a6a1171cec2dd5089816208ca843c6470cd542162f286490d3d420e2e88636a10319dc34485baa0ff19e434585ba829f04640a7507d8a3a143483dc08d083d41e629c8744a0ef0d8c83850758af6149c2ba858ea0e715dc2548590a0e304e40c9506f8aee12a4220506d8af612cc2998592a0d715dc2bd84a90b1714cc2c540a5814a02a42b9506980960702833c1a30369) (ReplayFast.packedGroup 6 0x430e2bd91c8a15f02a48614d6f8aea46523e5c5810f952cd62c290ae9653011c85848a1860a4a8244ec4bd23b1226e2bd91e8836b17340da4899835a4572448c5bd2269223e0d7915c910b06948a9487d8b8e453243bc1e31add21be15f8b2890d7079c59a41958b0206522c9c57b0b25071e0d281c6838b06940e24227834e089a114c1a704510ebe1d183ae87630e8c1d843b387460eca236c57d08d913a626984e889cb134c27245918af616423c4c57f0f1106662c08198832316040c841978b02065a3c5c57f0f151e1e2bf87868f1f15fc3c744738afa11ca238c57d08e111ae2be846a88df15f423747ab91361eaa3d2c89b0f49206e44d881a8fc7226c3f14861913621ba417c885105d1f1644287c48a0b224428247f391221fca42ec891111d20b644e882c8fff22843ff4809901221f2425c80910d5208640488208f6b212c3da459d913216723d0c8990f41216e44c88768b3b216c2ce484990c216723d5c85d0b3914164248504800f1eac00352cf8bce07260d281c8a59b04e40c9c581032516362bd858ca597006c17951d38a7a474a3c6c57f0f194b263909078a0ef160483b518b8b0e462a93cc54d24f1424e0d89092a2e713648b95121807244828acc1a722b1453e0d7914ea22706b48895151835e4542867c5df219d43ae0d890ea8d5f06bc35750998362426235bc1af0d6d0f161d283c487970e941e55089835e4222087c4df021d06f60d581bc83af06b40eb41d9835a0762116c1af0459165e2c1859683ab06b40ea41d3835a074a0e8c1ad03a113d626c84f489e313642784435875210d21e3c3a5078d0f261d283c88907161424143e1874e0f8211ac1af046908be0d7822e846306bc11844858b0a1212240c5850901121e2c2848689131614244479f8b0e1e7a3cbc5870f2d1e6e2c3879a85e706c417942f183620bc2176c1b105d90bbe0d882ee8f33161c3cc479d8b0e1e72963c76924791c063998700846706bc1195157835a455a870c1af21c143e613090f8a13b150c84e432b8e3a0caa962c7c902a147ae3ad875924821cac8f552c3816e0402960c11902994afe1eb8522a57b06442ae846ca577005409452b98266162e299857b02a247842c552b78a66447c83a52b5a50e490c1e452b38856118288fd11f10b14ac62a4862f0ead470e269857523854abe3b4877ca55b487c3a252ab807a023a91fc4d90e2a48fa8c5c73723154aa60c4877ca54f1c5438791baa4e3046493852a58ce6486a951c58507aa148a950c3071e014a7e2028522a2470b4c36b481da24620728f7c58323dd4a762ea863aa53704fc0b7529983863d52414c88509fe20a41fb458f8af6163a94bc53900fe183494ac15122d61d1a949c7570ef617fc33086d2a523160409781929107161c40788111122221444788830e8e1b5c38c86910f2d4a3e2018096a51b1f340a8528ba2ee0e3a895c11123a920ce8958832a513202c1c652878eda1dac2dd52858ae21e02413c891104d4a0e8f08148a50349340a8527f8cfa19cc2dd527d8e8e222c44fc8a10afe227c3c4527ba2fa1d1a93cc731067e1d7a93bc7210e8d49d61a986610efd208e92a882289cf134c27344ef89de474c1dd868ea4e7493c1c852718e12463a937c07d1b1548ae2c0922aa4db193490d526b82ce361a934c82711221f0a933c6090c1a2cca932d2550f7d220636c888f11222202931c11109e714fc27952618ebe17bc291525f8e5a1d6a3d4c00710961ea28d0c581234143760d790dca4bb04bc0a6521189b248428c0c5810e32140c8c0832ca4b701e40a850718b020dc483852598b020db483851d987aa476240bc6410f9d1f1e40b87c6a4af1f343e15255914220ca882c07900fa26820a9c1af220905260a984fb02911f4e3e9857d08de205c41d52538eae1c048c4525189861192927c14d249b1f3440744f389b213ca8e9c4d923a545c626c9170a4972164924c8150721491e4428882a48b143c290875aa4871a0c3bd52418e5e185c3ab523f877613ba91ec5870e5a1e6291dc2bb06d20e3a279c71309e5200e40188a12473202c1c75237902a0e3a8bdc58122f547462c082bf01a647441c6508f8afe423a917c539245d467e912874490af15fc8cf47dd86ea48b23eac57b06e6034c3ea819711421f7442688570b1e229c2a88788a46b181c1fb5233885615ca918c11d0049486690c874490ab14c442a47d58faa227c0c9855f0f1148be0a6832ba2d61d12194c3290a420caa8f9d1f30e81423e8478192a45b1ce48dfc587237d48ae0c99229a2f20e3a913c47901c14896852888ca1e71364879522389a60eb427252219142200a3e8c57b1116223c44a88a11122215c3ea88510fa2065c2c980ef02a14666269857520ea1c248cc521fa356222a90ec3d1108f22844238504a4371ccc39b85baa4330c140a65217a3620e3a90ac55f2345484e26c812324231504279520f8e061d12906c583098e150c2cb520b822248262ba87092329205640b881490ab41d442a8857112a481e3848744a40b0afc1c75203914a20de4428836a40301ec0a851ff80f6364a8fec5350c0e1d1a8dcc57f06e646e28fdc589034147e62f8863aa39713648e551f7814a00928fac76b0ef947ce27f83f6a3e31cc43ad51ef898a165a8f5c62323d616ea8f6c07b029547ae339876d0ef5)) (q (ReplayFast.packedGroup 6 0x1f1c07f53fd86e64fba599c4af093a2ccc3548b2ca7f715d42c653258d5212021cecb17033e2c844cf8b1f073a269c83a88510f9a2c6403d9325145547168e2858c829f01ec0a753f985864fde06980fea7eb065c0698b02a7e701ec303932ea7e30db49f7c0d3032d07c630482d300f207c21cec39d16414fae30e9184a42b04bc08c814d231e1f242a990d320e1464e403880523062d264519214873b2c5c8c9839d134e2d244cf53838e3a21525a5c04722052d265a48b4b163d470e38e8744969741b442790a523852d2658b835b0e0612cc8368853248e4e0c9f58b4b14662d2438e812f0faa2c2a9f5cb1706b612cc381906d10a6491c9c188510f9a1c249f553ed8e3a1f5458153eba5ce28da316c6210c5a16ea9c1c75927061e0a8c9c39d134e464c47f88fd24da0e6458693e785863eea8c9c99f2572464c58f526da56e0d6c3b4877f0bae46fc936879aa5731c0c95bc76906b61df21cec9a727ce0e7459049ab8bae1c5a1cec39d0e0626ac4d28b4b20da28cc4268851025e434c8d587cd02a2485403c8b11066a2ad24d5d075109a214486991ab10ba464c4d6896f242a267419a8339156a4ed44d551c5909e2c5685291c4873b2c7c4cf839d0f06198458a833506722ad483a8853248e12cc16980790db24adc304812f146d2c562ba84b325722ad41a1907510a21f3408c9353029a04cc58a53e7873a0e5c4d38769237e1e6c39b873327ce23fc47e877f0efa175c32685baa7cf0e5c8df87190ed24b1c3ee839d0efa1c0c9f389a516222d2483693e9a2fa4b229f3c57520ea213c42890a510ba13a43a2811913554f9603c858aa7c701e49da889522d205429f0c6350ebd4f7e07d819127bb02dc0b8818ea57301e42c592b9025e28a29edc0d501f52d1606a8190934f269c4d285331689269e2968527134d4f6603c92b6a7af01e495c53d590421fa29e9cfcd09c63a829e8c6ad0d5616ea9e7c5d907914f361f08522a797035498553c989ca20bc22350a38af2428c41784e4a78f141445153c58756118a9c5d38b03214f0e2ee83c490df21bc0698e62a78322549dfd1cd0b1d4ef6341867d07914eee42e8744a7734de40c753b787aa12029dac6090e914b968ea84f10e060eac97253b390ba209c97253b1810604f49c853af8d521e5a952c67d25494eb602483c6a75717741e552d387a24b4a9d4c54d0c620d1c3af53a78aea149c25083ad110d4e961e585d908c14e8e1e89360a7434dbc3c0509b8972426a9cfd1bd0ef54e76396875ea36f46dc2c6539b8ed24e663968796a72f142c28f816ea72b18ac2dd5393885612229c8c54d068e05ba9c7c5e1222d4e3641b8852a71714042365389891e4b4a9c1c66127054e1e34a938588e211bc280855d03214e0e2ff86350db20b4c55a514da29a42b29c0c64d0d1d4dfe1d58703239d1f4e09780d50fa605328cbc3ad0af2465c273537da33e13a29bdc11126e14de602483c8a6ef480c3c35375825e03540a593298f9a4ca29b9c82707ed45362a4851f0a42107c8a6875ca51b4a3499453718a6e1c0c27a83ab26474c8c1fa536f8ada118a9b6c1cd0e7617f29b5c7310ebd4da60218090a6cf04bc29c842701aa06443ec87db10ba1f3441b814d08da044427f920f23a94d9602e8090a6971c749a55363825e4d8606a857ca6bf035c731535d8f321e5c1af8691032e11bc9adc8370fb54d6608c918ea6af4a1c2b9535588b2032a9a9c53302324b429a8c4e902961c0c28087590bfe0fda9a7c14d269b140c3a2534b8d2a1e1a9a4c043007a11929a3c56d08c2117402483caa31b46340a453458ab61e1a9a1c55f0f114d0605280caa67f434c8d59215a42a41c299ec53b0b2d4cee21886a309014ce632285bd0c2619b499bc86110c94cd638e8786a667034c1b98197211a1e22998d1a3243e4b22997d30d22d649da996c03f012120961fc882509c94c3e061930ea65702b486e53298fb220d42be5327a61a45ac9645325825e053a991c50102a14c86279871303121e0a98fc53f09e61c4c08891cf02960eac98ec50107e94c6e01e80cb0026024298cc71d0f1144ae381912aa62f195423e8434a62b0f542415313a4824a1c3be5311884e428c073846ca29b1c0c8a6530f885e117a986c13302a14c2e1e8846ca61318443d58864a60f010c1e351f38c0e47ca8a6c3ab09c9050e0a1914ca60b15142cb50a7a14e1392981c7770ae54c068698196a5ff139c852884f0b1d20be4178842a5a315d4968488789ce4294427858c8f5f1ebc443523587a248d297ec5330b254bee2ee83c8a44b489427252f98856120297bc42708d94bd62ae846ca5e7170c83352d18b1a213c85292d0a5e3163485384e8a5df195435952ed8ed21e6a975c7a910914ba62e983c8a20f072c88352e5a5ca1d0296dc85d25b64b8c1d5870309e94b9e09792c0a5c34b840a850b1809e42c2970c7cd25c14b9627f83f2a5c7181c3a452e190a2164a96fd0d325bb21342c952db904e217430383f309fe1d1a96cc6a925af1da43cb52d5a54e1e5a969c42708d54b4638484e8a57b01341e452a18d2e0dbc3c6444b889615ca8f4c713239d476e1af92c6a3b31cc43ae51c987aa10628cac03f008613c28aec14322a7018c291514d82820092864d0c90c7d15f62be92bc89df136427750738af641ca89ac57b23b5) (ReplayFast.packedGroup 6 0x52e64d38638a96f097476d54b5a58e25244a6926c869f0d041a754b38c9a176ca55910281c71c5407191cea0873bc46f182571e593e4e7c98fc9047208fc11e8f1f2086463c7195433a8661d1a7d6c659045d3b160f38ec49e93081c8734f399e920a4414f8f389e933eb41478f48a963176c83454afa62e15caa56c5db037552ae0078011243527f625484b313f94b5696a877ea95319f438a877aa94f11bca52c54f0b19528e3199426a94315dc2c6549f8a6612bc03d859323c24c32a4ec85120d5526ea4b84c8a933001c1d854978dee11e437854958096013c278542d82721c842988371285a4fae9f5858ea9271dfc96a877ca923130c34186f6a25721743e6912aa85314f48e991710e060444a14548f834a06a4188548da48e1b5240bc5390c0e01ec0a8881707f1522e29c814ca7e714e49f9512b8a7244ac964455b8ab611aaa44c3ab07f144ae895814ca8531c84a14521fa0fe1dfa3c3c745243e1e1aa43c53d22e1517e29e8420a887043c012543f808a012427852d58ed24a9496a520fa4361e728c7c047288541c605180de941314cc2c749cb8b460bba4d5c613111b212c3f44341a31e50fc1a0819f28be28244d587090aea046427490a5111a21143d8934e93570e5c5048341231e50fc1a183351356272c42a4bcd8b621c5a504c397066a463c1a0819f287e28241a189ab179a517c838920f290d41c6445889521a647342c78553176629948388c0a979b1c648df8bcca90f0d6ca26c77d0ae21dac0c782ef1ffe011ca26546d8b1e214442e87cd2431463e1a18c09287e28241a18341066a463c4ed54598e520c3a8c7cbb9026604642ba852706b60e5c8c7814d13561f24a36945924423adca42c2f9061d50fe0cf8343287e303aa41d3d5075d50fe0cf834113ae067c5338341033e517c1a18335025e30143848119231e05342a987c921a64a441af89ab287d52068bf858ea8ff1a343bf547d88f21332a3dc42708dd51e6381922ea8ef1a143bf547598e21a645cf54738ed60bbaa2ec6910f2d467e8cf84e491f316c4347419991f206629e4c579075a4f2204cc13901324b329bac3d126e950ae1169466a81b1f943dc4a09868204441a18335072e067c4d5943f281a5174a158a09281951c6342828ca87f50fc5dc946d982e0dc4535543fa8da517ca1f546d8e4251b4608946f90aa302aa36c72106e2282442a8a64a8cf519ca37946d1ec609646f3546f8472093c1268deca8db09041218dfea8cf519c7758dd3048e3b52a33d4671ba2094c76d546b847209441268f88a8d309041228fc0a8cf08f411d8dd8820f041c0a24f6b9f8638241238f6aa577002495d54658096518e2ef9102a8c32d4c1b98a4ea8ab51541b88a3aa8ab0db41b78a6ca893002c00d812893570d6c37dd2b70ed246fc3bf86fb135550366078bb91812149ca2a940d13b550fe5dd871d287d5036a06814ca6631c245e44a09a86228245da89d7180a299c608870928924cc2a2fc531141150fe5da943f17655176390871d1775516e0978099252151665dc8729182d4dd603d9374a85751645d99459181650ac4ea54598a6250faa15c531026650ac45188510f12515e2a8858ea85714c4a155455827204cc4c24a098a5614e450454538af213a2200c4110802148aa28c5ef0bda148aa27c57509d1465e2519196a89b510c3bf87830ed6177c38b544b905a1112417c579088a20bc27454498aa24df24d3c5d1134d511e0d3823903694796120824d1ed93ffe7ff944723ca3fd2a23c2f905fa3c627ffcf311ffe40c2a1fc709287d5116341868501955046a08858ca887176c1409102a883161c1c0543f8aea4df28f1d1e320d550f6099814ca87714aca1cc7090af24df2a1bc3ad09cd2f3638e8721179950d63a29433a2fa16324e5c71d0e42272aa18c71d0e422f3aa17c53910ba1f343a38503029950b62a98551211d3ffe17a8ffea8571f340a65429826648baa13c3d5097a1082a12c4b30b21508e1b18139284344d41c553e9a7d2163aa0fc3bd024e45caa0ec50b0b2d506e04b8d5a91f723ec20c54198f5a19b29a3d20d098a1a0c9a391a8a82f1a0c84d54158672504e39891aea823227c426540f8d061172a06c7cd10a241d2a05c5490c5e10629f6c00b012147c619c91f0800f208400353518d2e1e324d3c5cf0f05269616180fe873b2c5c0cf839c91f34d6c238439d873a2c5c4d388f9134a2c844cf8a2b26a204bc9f68b24a6a31f7459349a59642267c47c89a7163e1cc419c8575164646bc4d28a2d095e01ec44d8119109e214485288270f9a4d424d2c575025e0ce439891af163212bc03d858a91f3269c47c8b21281626944b7899d27ea26b2a05cb1f14565026097907510a21f349605407814e08c29fad07527d74cfc42652ab861e48843e451c5897212125a3c06125552cce3748758920712a42578b2a91f3267c5908b1f11f24adc1ad87690efe175c38189a70aea1c5c2dc85b724da0d7c4818a29162b04cc9ac49038aea23fc58a87d691ff04bc9fa48fb8086445a47cd2b706b61da43bf85d70e06269c39692c70e161e5c1cb864d120623e447d8b33115e22c48dd89a891f723fc5a688fd237923e647d88f9237a2d1a599c57516664712481c549235e1d7c480890327d5501619a82df0741500e03e80fea8030eac22f53ff90b2))) (q (q (ReplayFast.packedGroup 6 0x175402381bca9fb492c83a4d3b86d62772651ccdb0a2e146428d85091a76328a690ccfb048632b2680cd0104ae3482a7dc5f103a53266a7d8c991942093464a54fba9f6333c1298cd6a9f7093c12c8d04a9f317541078041037953be10194eea9eb53d412e82591a5d53de2d4868ea9eb335c12f8ce29a77097469d54f3842a1bb417454f1882a024a675ca75075a29ba669cd0119d6077466954ef8be201840eb54ed8c8e089aa73cc8b29ce0dcc52e54e78b0e2f7a94ac12f2529533686d915899d317dc0e94cc980ce0742645d4cd29cd32261b98bde990f321c6748c8b03be333a643cc8903ba078c6434c89991207a466454eb81aa2dc2a74c6450cd92d561b5837116a9539e2c38b6d06d628eaa72c4692109323668e8cd31a02076c0ee81e919d633b464654e380c20752685c06103a133b60308ce18be2075257ccaf919c233240f58cec99c307940ee8ce095f3333c68581e119d12b1e2b19476957f16142c38abf158e16142c38af8957f1a5c34a8abe95fb16142c38afd15861a6c57b4af98d322be2a70d08d0f1d537e2978c1ca9bb0dac1b28a4e95f31a5c57c54db86e22972a6cc37d0659535e02b93c8a9ab07f4a69c0610bee0752a68c2a50142089aa67c58706f953362c3836906ce29b2a65c057039153262c280e0a98f16142c386b4a98b1f843f581c4a987192411354bd8d8a52e62f28612a7f7016415793c8a7b70dac56d53c98bd2071a9d9c0ad0d6d49b629393faa4cf12742c94adf95c62b842478adea3d3071c83ec6131fef212c3f84ff180ba03727f5c5f722253fa603380e49a3b347468081eb19a50c362a6875e86170c34281830a82af15242a68094820f055c0834f73805a419a7b8c65304ce453a7b7c5c91e96438c33649ab8bca170c4d58f4b8066419a7a3c40921fd16662cc859b0cd93d1604f828f044d3a8e7a28ea306023bca7a2c2f705ea3a0279cc0d5093a4b7c0ca4f338d32126c2374f058a421e5c3cc85f7064e0762757ceaf1e0a0bec7f44ec79d8e312c24a8c609df73c2417d8fea8647042c19182f09daf129c76b4ef78922125c6244ed7893612b46234ec7891e12846284ec58a7e47a2723c6a707b612026c6c49327b535d629493c8926f173c2eb8756920b14bc2c949018192063a47ec5350c0e4eca47acdff1dd609747e048ef845e08d4053828c91c3010c2e9840f07911e1e32985db04da1a3a37dc71d0f0d0a7609184f085230d6c96386fb0b0e0a4493683a9237e144c3b48573074a143414e42978a62164ca46885285230a441ad8769036206ac0d788ef052e2404007801d0196116c3bf4297852e0d6c8df8737258e0b6416e94b911c10a5e1488907035e06b40d88f391ee23ccc14b8f5e91df0d6c8df87370ed21e6c96388ef11ea459c3bf48f5835e0d6c0d881ab052223f447a89019baa23c247ac00f003a52f406548ef835e0d6c0d881ab0522238447a88fd11de3bec7f88f73048223c247ec1af03560d6c8df850d05b20a0c1d08341030e13c247ac5b5003a0d6c8df85130a1a1da43cd858723521aa449b84351c8d23be2da85a706b61da4477868f0efd23be47081af035606c4148835b237e14742868769258e1f743be8703297a375448288ef1202181c47a909d083e41f447e8071115e14c499348e186b60a440d781b1035606b44708d751dae3bdc6b98ec69aeb3b1400781ad0362005c0f08d751e8e023c7a281631b193b160d781b1035a3d2c7fb8f731ae70a7c4834d698bb217743c14d679ad207ac0f281ef1acd35a66b481ed03c235ca746ce8d1ede3f126b4cec51ad13dbe77882591c153a367468f19049e38aa746c24d04a6378a706c6a909921bda6c6c3011d192d3e344877e956f2ad49338ab7169d35d66c681ed03c235d26c6cf4b03be36326eacdd51c1a3dbc12c8de89c1b09041218e0c9bab3b5c77a82471ba95306a608ee51bf209647c754c1a7e6091c1208de2a7e74fcc78c4ddd9bba3c441218e229bbb091c1208ddca96f5304a5b8ded048a3762a5bc24b296d53067138f1504863e22a5fd4bf048e096477054bf9bea09046f054bb84964092a5ac9171236486a8b3c6db22cd02ae05580daa95f1da43bf52f183360e727abc45909993b2e0af808e9d6f005c00c921a9d0b176c0de4e7b8a4e4bc249bc35b05be0d041d047d38f8e2162148c35b237e144c2868769258e161c37d8291035e39ec93642918b0e1f749638769237e1434289835b0df639ec936891706b61da43bf87d30b0e4b1c8df850d0a261bec73d926d11e21a3434281ab003a06b439b879b126e230c742828302fa061ca578291120d3a164a481ad05b2241c8b388e103860db43048f569cf70ea41d28e478ae60a760bd84f085230a7417b82f51cfa39ec1488e84853b0a7417d8f0f1d960a5c775429d9c8e3adc14e8e9aa96712dc2cb53f39c56090c7c751718c0e40aa49bc943128a49b23e9c2370ed21e6c8df851306b61dfc28692c70df6038ca59864d295652eca5a917106b64b1c37d812302221da43cd8691237e144c2c3819f02f615cc21283a9085649b449b88b3118624fc24e85390fa545c63b4835b235246fc28687dd09e245c40cd83a524da22cc48b894327e624baa5ec35b0ed21dfc96386fb237e144c286858708b645140c084f0a977193411b85870d1e1b7c7d6934128cd) (ReplayFast.packedGroup 6 0x1c0c298906b109a2144869885d0f9a1d1438e835b0fba55f29c1d44d270655ee2bb85310b1e213486984a92b021c74abd55818fba27729c1d06b109a46aca2695810e3a53741b9938316c9560609792710fba302aa26d44d2b0226fa96ac76925a9560629e90f30e0604bc2bb85310b1e21443e6885d109a495486984a902a21d143a1807109fe17fca13936317615136a2689beaaff0b741d0544d8e7e0d6cabf8703289955fe2bb85310b1e213c8528bb30232514a706ce0d0de155c6529957112e555f609794db2afa0d7cabc557da80a2b6aab8c07b2ae155e6abc8196aaf71a4c4d7557981a62db2abbd0271f42092482b55758d521da43cb92a50efd55ce1af8a4f137e2d4c9f7c12f27dd4dc69b8934caae314c42bb84a10b1a214441383ad07ea14042c5556f891e30d2ab6c709214d4d3e298858f10a221743e6934ea82350445ed556b88ea1332aabc5770942555aab4c7210e89429e25083ad214e1632ab3d3f116d1520638e9480aacb121424483d509a1558e088925caac343fc27a541183365042aafc4a9294155763908854a82329a44ec94112aba30343ee906b109a46ac60a871d29ba0dcc5b4555d942215dc3ee8a170e3a14c42c7884d21a646acaae89b889df14f4277555d86e61e24aadc55f2ab3034c0ca555787de111aa08cc0d20d6555c60a92b70e065042aabd42d176d53766678788a823214442e92c9176d1ffe8f08a088f671c0c3c0469386e6034ca08855f03290ace6058bed05631c24a73422986c62eea09bd4dd14d902ee06984ab05820d9c914838f09f6140c09c81371016203c40890d30ffe21743e281950e8e47f407e80ff02ea182430080bd017602043d987eb0fea532c15982b10d2608a2aa9c6992aa61ebc36a5555a872140c938550785821c7434b83692a0d554e34c947aaaa3002400580daaa9f150c25d919aa453034c1b39229032d5176407881110ba491c3a286d50e325172860c36b113e13ec860554d859e0b2455a488191021d1a90cc12f0e3a0dac90c87aba1a646ac3d5532786aa0b241c851a386c604bc99392c91116225c86988152345552e0768196aa930dac8bd855f10ad468e0cb80ed071d0266099814d01321f242af91ab234548664059219071549c62bc9270a897047c0938024a43314e444587c92431227e38e836b071e48ac405855f113d1f0621380d5032203f42a9944b0f811eae1b58665a632157c94846638cca198c3d55547a1a646ac0ca855f26314a5629c87469cdb14e494a46278c36189c8eb4e5d9dde51847b44e539cda394c1208e5caa8b08c42d09102aa870e9c26d8522a44b14ac91251cb853a150497d91caaa8308342038050aa7f402c809843f1c39382670484e31b893e66a9f8257047a3e62a9fcfcb04963d9aa9ec13b021d54eea5681bb0bbe1deaa9cd00b1c3a10ec807519f8e3a467a7e1c1b1035a0cba7dfc51309ba0bcc1974e9b9f7e3f0c2718e9aaa6f405475a84e3201554d61ec806eaa67108420d85d3222d481e02e803d012532d62959206996732d465985228e871d0c27c8748aa631a543c6920328f5539e2bc852b0c0e0eb4912d2250e91467e29a8579075a1c248cf4bcd8b422f32a1cc539023250e2a1bc579286d3dbe12e8f6ea96b1ce4a5a54db8a72496a8cbc529232d4c9e29c9326a65f14e499752e38a5e4b8a8e8c36723a134163298d0495fb0d94a6d4abf957e2bf25aac37316a951a6a738b5c9e8b08f47a24ec79dae3b1a77bc49b1ded3b2e01f8ecaa5431ca49504e7b8aea39eaa30c23928d14fc609c93f0a8ab51843c29454a4ef14e493b530d8a724c32a8fc5872a3d0f2e2ee83ca968f07f45a351678bd6459a782c06b1e09041e02f81069e9301047a4552f815a08b244ec587113906d60d181b49133099c44c552d84ce223a43ec03510f9221e2938575110d54ae29d84f0a47f14f491f55298d2a156c3c55527907e0652a92c7370e66475c8dd879aa2671364899446b892a0f4423555238ae64c5e0579316aa43018c1ff83e0934b01ec4d2551f89b60e9c2a6872d0a45547629d91cea5a3413c7e786c120a13b3e29892d09b0f1ac42444d77840e06f26b3c0db091121de6b38d8710ee3b3c0f48d76aa371e24a8cc5030325545e0d994b704b652faa8ac4a51ae9544e4778284aa23161c26d83a71a5f1ce4697540f89720e941d4940e853b150414e550f874a0ea434184629e7f0ea41d393249b0f359c6c38eed03be3cfaa05c3a5074e502a9cac20929fd472629f84f0a343153426d83a70e6234be09f85229a0b099c3474cf3828a148a678d10305b2446266bc4bd23910f2e27683ca9683187c9ca4b0981aa034c5844b318b0a160c66b8b4109322cc266bc49d095e2cb2667c5510abe4682665cccf19ae33cc1268cca99af08ec66b4ccf9a0a333c1208cf09a1f002400980ca99c734bc671824d04b6343a671cccf04aa338a1e6c0490bb20f32a86cc29094a307aa85cce71a6e09346894d2799b6349c1268d08aa0733dc1208d2aa9eb33ec1208d369eaf16142c18f56994f16142c18d411a923d5c6564ca1845a08bc0059502992b53d46508c9504b6329aa84cd491a6e096c673486b834a21aaa83c38f22ee1e32a82c1af046216cc0124cd78472335a697cd2f1a0a094466b4e85808e3a12a81c5a103795406053822ca9ff)) (q (ReplayFast.packedGroup 6 0x2f4703432388660c8c08887dd13ae14e4097814d245e1f2439090d3270510ce1918111070600ac64c8433066a15ea219c323022232641ad812708664054887871519e23fbc80382f51e193266a18935313ad10ce191835b086e10cc3c181870ec254fa219c32306b6049c1c1802b0d76136421b8c990d1619e40c3817b1a4a40543b0910f0e1e1dcc2b983a927c60a0c0d5911920fe073439d832f028610cc2669538a7c702cc11a43d987b244ca64cc35b024e24a40c38c9916421db4117946691f3168c47c4c9989b2061c0bd8b2128ce32648dad0e10ae540361268f2ca0032afc6a54f0b835606bc1414eb185ea3c2a200c53d239d0c8e2008323088f0e5c14844438886153c2234401864610041c1802b0af60d6c19a8f930efe1dac17783971d623af27c9cc1106e22ed2200c383005610042bdc9d7025e14e49f18ad488030c8c200835b066a0b64a18839713ae14e40978745245e222c44a90d322d205442bd818f02e2064407680e71c1515ee6b18437018a15ec38782ef00ea3ac680d82f71ff110066b18437070600ac35d868f0ca60e5c1cf8b2100ea3e4a1f3c35b295d0c8e1c1802b06b60c8c1f384010e2a3ac43bf8eb5200e15c40c780c5223246d2758c35b070600ac0dd8b210cce3ac2200c70f06b6401c75a946d031e4334a4743e7a1e64032191d4730646552a192c18f0ae21dfa191c2d9086e0d6c1c1802b09b20f9c912870f0742404c3bf85630d763eeca5086cd0d960bbc1918325201e404420084d087cf0b641ad828507ce1dfa758ceb120020c04784554ba8e60e0c0158b210cce404aa39c35b28e6063c2b881770efa43aca50ceb5200e523e17b8feea8e70d6ca36d18f1d6a46d480342239f6a0bdc7d54219844608642f89082a65f01e4304932ea5d3101c97453e981a60b0c07e500d8d7610dc26884ab2019072e287850d065e3f0c0e5537187b2021c20f5353825e48ba986c0d508d94c0602e808e941f283c1d689f6a5ab40141808f0a82830ca4198814105e54ae61329258a3c317740249116968b04bc5a24efb9df63ac2284c5090ae5358e2eb85d909e9314e295853518a515561ec842089ab14f4a51402b805613542aa811123c2358a94bc48f2941478609c906b23c2522a2aac55509a92f2629c80989253176c881409986e2026226ac02b09aa24a44df802b1792135292cc0a701952f26abd89298a62044483588510f9a497226ac4d513ad249e280847289ab00aca08925906b61f74494892709aa55545e452778bbe446292cc12f0a72044403a8b67029a034c98087c880eb30441b98b66805700ac5338075005615562aa9410a44b43ccab04b4986da2e92423c7d916911a4e7c78f6d049a3b922c5c7cd29b515ee87983c909e915564eb835b02721c8429c8941127e50e460284d518220dc404c9193061e0bdc26bd01b072e401a26ad2d5256d01d6015807514cd128614283e78eda23ba1a7cf491e3101d601589d7005650445da87dd06b604bc29c8c110e3a50e4602834f17ce43cc381874500ea222c44a8ad521a645a416f8335280a05447dd835f2a950d3e29c807b252e054456a87b1066a225c8038eb5060a1d12195cbe70c1a2b52188c60d0af20eb491241cb8396009203ac53918220caca6d402b886e15dc298858b06121c840158075062225e425094810b1a25fc428885d0e8a1c0c1a743118a6215dc9e08745196a1c0c9b84075862204cc3908309086e41ac428885d25921c0c03a834f89ea43fc1ad877d28e63ffa188c1330e420c24298807521e61c0c9a940758a6215dc39f834f06b651b4803402b8b1600ac29885770b1e1c842988577109a2144349885d25721d12015d3e90a6241ac42887cd24ba4c34015885d25921c0c93b872102722134910948f109e20b4869857727d615ecaab84a100ea0f9c1f788470ab2155426a84d724b20644220809d05fe1e9418887ed10d5555e95b8beca7d341ac428885d25921c0c184873f21e60d3c298906b10a21f3492e885d25920d6c1829006a6e343cc4bf53538aee4fa2349d0d327d61a4a6b1c5310aee163c42690d314af4fc44d74693a7e226f22c5c69312ea1a4ca088a570a6215dc21b858b26a612842c6884f10a220b442e87cd26e21d143a3870306b61df43c185710cc21a140c7931b016e463caab8d631ae14dc6298956ca6a714c421b835b0fba12a48358a8926a6214438e8a8110ba1d14381877d0f0613d42b8867d2771162e298857714a612a4ab8906b00f62964428858b10ba209c3e69370aadb140c90046938d2655ec4df54818a6215dcab64693a822520483588510f9a04bc52b853102a21f7403d906b10a21f3442690d30a6215dc25495730e3a1a4c5af557386b655f2a40ca57025e15dc25493110b154e0eab98290a62301ec5d64a57a706295c4ba4cb3930e1c742988577095250d252bd38314ae4c4487991730fba1c0c29e85310aee0d6ca4085310aee12a4835885110ba1d143a187190a0617fc9f2858b144a01c416f833504425014a138fbb201e038419380ed07f632ca988c4a926a6299254bca4501ae2a5a52bc5310aee12a48359353109a213c4288a5924aa20b442e87cd0a7a43cc8b9870307561d143a1850309fe17fc0a88071284e4c4452b544d82321c24a295383a89a4e0c87995812af5560e1b989aeab03) (q (ReplayFast.packedGroup 6 0x528aadcd5b91821571e28195baab734eecae08b66ab4f1c7444f95a389f656eaa1dcc05287614ac08895bb10524f2aac4c73b257d54c606a84272b4d52261359258a7970afc1678ac0a77b08dc9a053bb86462f62954c0d306e6551a8cfd19502dd4306449829d0c82522285fc5410246472c8ca89bc9cdb222c44b9221102a0c3c17b838a941717641e249bd827e0cec0b749b786ba562a162c2c5071122063b4884386ee1e62419c36b0e3a55241c584fb2776203a414c13f011a0cec85642b19ff23af417d8f1e81770c8cac48e6d01c626f40718e6d106620a405d95a50a6a27542bc8709108502ee4ec80bb056226da414c8292182467c90688810e3a0dac50582d52a620e3c501880f10ba32d2505c71d140a42fc505519f93ee27bc4f8871d06d642fe06a8cb52a8e222a414d0c1233e42fc4ee89d50e3a0dac414888b196942fe4fb89f113e61c741b58cb505aa42fa8cfd20d139d43064ee919f13a920ce4198e6d01c626f64e7920d2b71220e29d92a923a922064de8a16906714ec73680e3086e0f8c44088330996165a419c0e31cda22041f188830ed252a486087030e1e274c45988b510661c64ad1488391020f8c4ee871d06d6220c86087031066274a860c53b2a3a47543bd81272779220e3b1931913a6229441b93ca9103129429a95c521821da4ae382d50c0e220c1c7839106be0d4c8df877f0e32198444055c7ab8a2762860d5c705aa181c86089bd817626f2ae3ca172b8226e2ae2c4bf267939b607189cc90531c748d5954710521e32418c4ab017a20c4736559f8a86567aa98c4ab01aa54c2ae1c5530aa206548469318ab830dac15f80d3071e551c40555a7832e4d6cad348338a6a4f2c4198744ab7f0d4c09c9548ab7b18243a155bba17e1d12adcc9d9017626baadbc65d086956d616a8390ab670afc09c9228908727544e983ad2796210c27255b190ba4d32ad3c49308d94f2e252842727955676a24818eab0f0c5c29155538a764752a2ec54307aa12ec20d513b874e44eaa1cc2cb06aa0e429b3c4a50201468e05e82c9020120c607e87c7106145ae3df80fea13f12ac1619552993355549068c3a8f830f449b142b38a7650fc64c40e381c6427c3e082b30a8645ac3b485970efa1dfc24587030bae19843b4853905aa468ca2e838f06be46fc3cd864d296945ae097959105aa227c5b64817a50e561a159d09f05661da43be8703025e56448b542b3a13e04bc25582d5113e2fb440b82b28f83038c84f812f06a60d749bb94390a864d9c2cb8189091612ecac882d50722202c869959d05aa04bcac8955516062fec05e86670f8156762cb848b0ed214e48ea87031606199ca2e5367825e2c9c05e82cd0cce4c9c255880b101e204486987cd248e1f048b786d926ce300aa1cd59d01c5427e097909f241a569a84fd59d2432427c09795912872562c5b4509f825e427aacec35d287304bcac88b03264e203c3e6916f00f62d7a9bbc71d2a9123ee25d83d50a8623ecaa753678bfe01c4aa740e3925624b409785390b061cfc9bb8bdf0ed255545eb84d90a764cf4071959d09162f6c40b95b117a212ec5ea842726ce03540b8935d0ae61ce490d834d0ca2404a9bbc5390e3a50e45eb853b2b3a2f6c25595b317aa1a549b380d528f6157c9bb55b3825e14e4ace8bdb0956205c5e884bb267956769068bd1267a129425f959cab631984333877f06ba2c5aad7c3ad094a1654825537fa2ba3b2a1f9c85d104e1d249bf83f2ab5b203c1c755ab8f8a03fa917c5390e3a0dac91755a986d60d9c5b641438182050a8b5d16b16bd569eac88b68a13f56445b64e6d895602f4333844490530334348909e8f9f39b441487ceab4b1aa425f90bb0b2d568e8dd8796ab431ce43cb559f8976165a40bc81722d60eac381951ca2d714e403d860702a245ac3a1559d825e2f445ea807b01aa0f44946559b84723c6231bc5cf0c6d2d363428780961b2d3416082cb16192d365d082b7169956662b7818eab2f56445ad559586ce0d8c5ad5593825e564615f9228ab1f1c5434587808ccb434c8d58664829b1c8429c880b101e488442e87cd061e4b2417f814cab1b181c25186d6ab171da4a3b558986460682ac3c77f0efa1c3c83f4843906e210aac2cbd906d63042ac0c571031d55f65ec957b86ce2d9aab9c04724ed0f660a183d8aae33a8c7808fe505f63aaaab6d0b303ad361e2d683a70b660ea46c3432383360c8aa1dd43b180955860518d1a96932d245e75557827e0cc2aa5c2751e91346e02e80da998f339c66382fb1a350c8e0cf8322aa7f01f44ca538f809e4e3aa9cc6dd0f2d51ce6b483c486470c8c4eb5257a4ae03faa36c04b22314ee68c98371061d48be3a2888b21a646ac9a1929086470c8c917538385862d9a9a9c0791cd94cce20a863ea45f55546024d638e123012191c19f06452f26024818e82130424179432386b60c8c381878306b60c8c3818437245e4adc3be85710ed6358c0888127023e2f2417993329ac713d48798d6327714cce7ff8335223548be1ad83230e0648bc08f877d0ed60bcc80382f91fdd48be1918703086e0d6c27a90f31ac64de4692c18f0ae21df25e4c9d718222f245da4323833e0c8a678c12f2665074e0e881d300d642ca64cc53b23aa4beca95457b881246541e44181830215ca219c667059a) (ReplayFast.packedGroup 6 0x4b6c92e81112bf950bea4391d3022251e296dc5310c0e569c2568851285e4b6a9e2c7d120da21348d595ef278957f6a438beca8030d7ca0055838a62164c42691ab13ba560cafe5401a1a604bca0055798d1a4a1448054dd8ade05f423154018cca55e29e2cb6529ba302a443c68d120204440c393c5110d139e08881872802139ab03c81b10c9581616180d31cc1580e06a938494af1f7452b49c58fba27128f9c07b23e557a65af93f11759559e06989a4aac701f41fb54ab885612d49db54a7aace2eda3e8c19b0a621f7495b82910e060d7c3e884b30b26213442890d310ba529c52bca57137d529e09792c9032e034c5a947d185220d7c95b87030fba066c29889d9176e04bc3e892c8908710ac34680c90efe1e0c23084b510851f5e3eb90a50b0a42841ea94a709ca56641d580c302fa451468d85070835529e21584b51e7e301aa52c0d5093a04bc29894a7032231ac3ec90d312ca1f3442683d124da316c63f9563290d359e341842b0972426c7238461031646a46b4928692cb1f6c8698837109a529423648f78ada118426188438ae215b4af4818e8cff0a443b4877f2b16223c5f793af0ce619f4ac587690b0e144c28e879529563adc9a0867f254a007c1d48d6712c919fe0d5946711ed16063cb87990d220d7c33f81950aa615742c6938d08dd134e496892b093a1da42c3858110862eac28987190e661cdc95281390efe1dec0bf818b0ae6134c5e985770b1a2134869921da7e22d72269c92d125610b42dd87150bba2f5c23284d324da130c426921d17a1529e24e85770b1a21348699255294d58062a9858c86eb1ce41ba879ca94f109c9c5c0d527153cfe1da9487030e117a313d3250a3a189c9d7467f8fb6434c41b884d294d189e25c856d0d5212149928e47113a3cfc3ce80690732036c37986f5003a19fc313863ca64b10ac25c9324ab33139427483ab0222566422f55ff983a04bc93855fd8e3a1e3434b89aeabdb12b4af64f599b5a3c8c0ef8f58a11704fc2a083bf0a461cd484555fb8936306aafcc515027a47daafbc3db0a4557d63819568aadf129cab747018e0246eaaf9c769235152a63b494a92a4957c638191c2aa4b54943cc55ef8aea0464384934eabdb125461a55eb8bb2445a841d41118550eee1dd8bde8c6f462c31b90830ef557a623183cb809a0f2a69dc6071a7614d43a389dcabcf1c243e555a7895a164aa2dc88b2b4e22523ffd45b24ba154c3ff55e590121fc29e0c4f125f647529dfd5210a4549f69df88128e8f1c7493e87470aa24f0293ec71d24f9578e02590e6abbb14c4aee55e182720d8c0cb55dfa36241d2028c54b024a0142aeec80b1026569e8d591cd2b4d56561b1959484530dac11455db817627b20f1c1e329ad5766a2590f2900f14c41b1942325ee0be440342d18c120b4436b55d7809649daaead1c11645574e08c8b1ea3830d9c8e055d1936203644f755cf8ed2490aae4c3d1091a0fd23d7c6990f5d20ee41d87df0321537638e837329b951ee24780d928f5571e303860d15c956e6adc84ad092a2ffaadccbe309362fa2ad8c12f212a0642ad3d45726314e969d2845eab470d8c09c922aa1ab435407f55978b4a0092acac36716a545be3e4916ea85f0444a17557d902a0e32a1dc2d5071950d69268390877b029421a406780ce036a028c3bd232a50fca4a8050a5a7123496947ab8a620dac38e812f0f56333c924c84d2492423a9fbc60d0e854f761da829ca61f4aec99643d9876a521c98783d8a0ef0afc9fb43d9a83e0f64a2548078e4204e41878807239a460c83b53bba17a0e2a9a6c38b101e358c89a52f7aad2222c44a90d3239a41de83b92498aa6163a91bc68701921182914c8090fd1481629894348f5f1b5c3d78470912f492444b50c1893e12c44f74e6d89f64d326b1c4fb2b61314e1b3920487e7181c29a885d07e613fc8fe4b9985a20e42575c2cf071d1d2624792f6862314c4a1140bb8176067418843bb86e22eaa195c36b2b4d0c4605d83110e06484c602870906230eec9dd80bb086e0c44390836306562f9c29a87451116225c60290d3102a4b341c5817106a62f22195c3631cd90c461888d6327750c8e0ca93dd01f90c4605d83bb277610dc1888aeb07764eec191832b057e2d9a195cbe7075a4cc4abe923710890c461dd80bb03b62f9c19584a50a6a0c4403e874921823012575caeb057e57245604aeb95d642fc629922917312bae5758ac10a6a48a2998c52b0af213921ddc3bb277602ecaca943b266156561dd93bb1ac650ee09c937dab222d9a736c1390e4214ac2bc937d1cda1d12998c70324264cc26b1cd632b2a2d6cacb82bf2b45358e28187212b2d0eee05d8d63017650ec1dd8ad5180a048c41443bba7760b3ca1d95b90e7202ec2a59511027e161c191893f180a136414e913325460eec1e783d717fa475c06a8493084e11b441d8815071e0d7cae7879ea87756e49dd80bb064650ea914c3672b8e48a2a1dc5790a5650ec56a8829022257545b3543b89c21ce416795cf0ed21e7c1af8b672ba650eaae7d57d059e0e3cae8880f09f613dcae755d5a6fa0afcae9c50324515746167838f2b76203c28184ff2b9f2174ac895310e861824ae6cba10d522e426b1c7032426358a5e4c29d2396048c5e455cb9c16362c0738e62ab9342fc5cc54a3811a))))) (q (q (q (ReplayFast.packedGroup 6 0x48c1e08703074a0eac9fb8acb10f20efc87b90a906ba1dd43bc8b17177a2d6425788fd17b52d664de83a5027e359c5ac8bc7195a352412b8d12978f15cc29184492a42186c37b4bbd874a136428c851d0ae610b484543bf853a0f041df80c92206032458b829d08ae116c061818b02fa048c2a08bbd02261db411884af2aed2ef628c8ce316b304fc19d89bd03fa0df41984b138e8640541f781671b752c4609f833b29b1248e33080b708a611646538d3f0ae5222e2d285b70e2d21e604189bc9067571c3a147d58ece214442e884f214a033c01587d51066222c43c8bd112462b863848bd6924714c449187b2924b30d49da8ae0924720a4088944f17ad21e639c8587027e57cc341818906ba2f4441484c310f20b8423086f70ace3292445c8330ed2033c015876710a221740c3818b2be62f4441488870e061df2443c5310f6520ce01580cf0ece1f54428885d109e42942988bd117ae15d438484e909a60eac419811110521ecc43cc68324a120ce298802b109a033c3b387d517ae213c852870909a60eac5e8854b10a221740c3817d03160324063882921ce20cc2b688790f671ecc5ed48798d06130c22e4833962e1cfc41982e90efe2d3c3be950b228a137438b4833a4aa14c434184c30f021c0c3a188330bfe134c1d5909b08ba106421283cf17aa035424e846c9067470c61f47d5853a0ed45e847b3a76a2b2a3b3c02b23f51396413885d0a824b9209ac0852159033e09a8807019e14c427287338966164a272c5890056068409a853110a221743ea8bd70e1255a2067c0cf00562f6a09ac1352282162401581a1019e14c42728111024605ec39984b30b26216440a876723822d623b3c68d06ba221c73d856d0f651cce29891991795139609a80c90d1a0d742c4802b0342033c29889012af215bca6e870308c20eac2458593109e21448528bb709ca134c5d94135a282033c2988733026a12cc2c98859102a4c9c5874733819e45042c4802b034204440c3815f024606240b08733096614c42c98859102a3b3c9938b108e672c4c5e583551d9e363c07a8e14826b04d42988b1306aa0e4440991cd20ea164c5e584af290e2ef2272c29d2426521c1d5870311fa2eb2269c57509c904d616a82c91625033e2698807019e162401581a10d0614c439f81350ece2eecae788810e061c6439987170bba1194245917f0b251d9e26c829d077e2eec2c387692be622040bf8573085a52d209ac18b2be62eea067c4d306d6162401581a10d0614c409a876710662ecc83a8709019d20ce90981230e06063c1a988328ecf0dac29881710ade3ce423084b9176104d638e84d30b1200ac0d08531031604d490987030ece222c3a24767a5522d4a09ad5f304521a0c2988bb320ea213406791ab0e064c643b18780819f213406780d12a8d033e38e86bb109a213c42890d323564aa4aa390a510ba4c643c680cd01aa033c3a0855f0aa21d9c34885e50d3e064c43c813517122f1c491892509ca13a401c87a489a700ac8a0942d17be220428e93250a62134c5ea514180562eaa3ead5f5242519fe21584b908c1044e26c9141053900ae2c483830336044c35d802b0faa19fc4e851d39e1a0e7c778467f82260d6c341878323521dac2b687d50cfe066c298873f23a61c5c6b4845d0916164c42692a9135d474e089835b23521a0c3c188f7030e1f5433f819b0a62521c8e992a9109a273c8f9c4af0b25474e3ea819b135d47168e685928fab19fc38e858903360e0c08986bb005614c409791c50faa2d828e2c67f0226066c1c1835b0d0646a43c188f70eda061c06180c90462474c1ce86830f0646a43b5873f12220e7c38b91c5134e52428e9d487238b04bc38e85310faa441e38f8b5e971310ac8e2467f833619fc4ee835b0cfe16240cd838302261aec01595f313a126e62c2923292270f04278467f8b12066c1c181130d7600ac33f8bf902260d6c33f812f0a621cfc34191a90f0615b43b588f7030e1c7c5f684c3290e11746b487169223401c80982491f011f4624e80d527bd19fe2c4819b0706044c35d802b0a620d6c3b482910efe57cc1cc8b61126a24cc33f80d3254a12742c04113833614c43e881131222285c4dc80d306e64aa442695c30b1d2446097858903360e0c089802b0a62244438e87d512262e2438f942f16f941be34883cf2725244e38e812f0a621f54af78b9a922304bc2c4819b0706044c01587d10a6231acaf78c7f0e3e316c8e9948710721c0c0888c79269e154ca524839885612d479f471f895e01ec970471b81aa4e1a089c4b30fa2044c0cd9582822704bc3e8853102264f14259906d10a2217441387cd0e364974088871f0e3a50b43ea87450e0643cc5ab471fa0da21443e68531025e12cc42e88270e362fb429e912b1775044e3e8811327891c6e03d91f326f6052a089c12f0a621624259906d10a221743e681130e3a1f5438d925d2b4e1d1238dd2db285e2d7a089c12f20da21443e694db10b21f1c42e884f105a2134a0084b30a621624a3c92db02a24974038807300ee044408995a70e8a1d0c38c871f0e3617fc3018adb066a20e45fc835b17da441c259923f283e43cc8b9870f074a0eac0a090f7039a02dc2dd93e920de190c489891108524baaad3c1110e060c1c18290f3244a13441ad8f10a8f341b442887cd0a62) (ReplayFast.packedGroup 6 0x14c44e887470e8a0e3c1c585770e060d4c2c7884d23560d5498c878d133e1d8c36287810d0a27625a6c62506d633d4aee871d018e14c43a2838b0e060d4c5a692131a5234ee2bb858f109a46ac98c87630ef934a638e885517e12d361b595dd07160d4c38e853119ea1d1438187ab13a215dc2c7884d139e46ac1aa8d3b2632267c4ec8763169933d6298945a99c756445c64bc390aa2f0a312c0c7005614c42c4876719c6152c6948bd30aee163c312884d109e21448699255214a21745eb870928a64cc408883ab10522b2c3a186090bfe1d14736908309fe1c7466b8cf49a53338c2a5853109b2484c3818bd30aee163c312884d10a204fc869925510ba1d14736871909fe1c749518cf5987212a49b04ce399c62f4c5e8948117ad338e29892130e062f4c2bb858f0c4a214485f885d15961d0c3068bd0995b333c09785310e3a19949244ca7a0160fbc8084ca592b62d7cac68b6898f30d9c5b04c5b98b62fe4aee8aeb159d316e1b58bf88e7b17cc39e41138aee163c42690d3022518965ef942d1755033e31280ce9797011ca44468986ce065a30cc2ff061d13a65ae947b17a90c8e15e80fe822748745d540cf8c3216ea063c589005606842748531179641d42c980c702460624af984b3180d031e06780c709d2162401581a1179641d429885930b1e154c3b487390b0e316c089832306a605fc34491d116c91a2626c93dd0ae610acadc43238916063c2b7846108be1a3444782e506460e9434686890ed2484c9ee83c10e1e518cadc879728ce23c49e84113819e031c2748589005606845e590750a62316c3b4858702fa062c089832396ca0d9c1914c5b8ed21ce429895f32b9e0d4c381879906be4d325e5c4e90ed2033c2c4802b0342031c298884f10b2429440a8bcb18f20444091818918b61a343c08703289e2d948e08c0698b7316c5e34c79819e031c2748859102a2f2c428885d109a434c2c4802b034204fc2988bc706a631e40c7817102ee32945b48bbd2af21c0c87587452b7a460419d8ab8994b0d9caac4c79978e032462dcbbd06aa57525e5c7690e7257cc1a9879906be0e2a5e3c95b07212ef69938b0297131a34145495b85aa0afc5b44323980e256c25982d50b26213442c90d30f8e0c8a5acc4db22112c461238f6c92b7034c5b247d5856e26ba39ac6a9171113a606787670faa1cd42748c0b20ea214442e8843982a12cc3848ecf25c656f4088884289d3031c3ea87350d06302c83a88590f8e205442790a50aea14c4384932709d2134c593811107560d74a6e909b1202063c6018b27016e127406a8923859203f2488c4b3238a229a39ac0c70faa1cd438495c116c923f60af822090872fb44148ada8fab1d9c063853124264f7438189110faa248c8f993dd24261c0c3ea8923053a0eac426885110b2434c92a88fd102a210c63c846b264e2d42491c53118b620cc39948fd895a23f2488c767018e14c44888593095e1f549ee8bec9223031c3b387d50d060a741d292130bba1c0c9ee84d9109a214486992551066210c6018585085612e4723846102fa253c9ab484390ba12541e88e6d26c120ce428885d1cda56445c047d5a4261c0c39ac5310e3a0dac39a871d0a6245fa39ac58f0aa24ab43c444e58e06513a235c35d10850efeaf78c0a84330dac1c540c78a62031c2c9907500560efc3b382190d0610949ee846a8433122c2328461085612bc10c83b5093a306a1dfc531018e164c83a802b030e0efa235c4b31875109625784b318410efe2578bd7290e2f4210cc49d1861031e067802b0a622134427885124aa42943b387d5077e031c10c817f084a12bc2358ae1095e0f8c298858916b22ef41d584d311fa30ea235c18909ca181c5ed44258ed21ce41f1813f0a621a0ca8795cf0e061e5c34886a90da22f5c26983ab08c610942358bd48da31da43cb86a90d4a161c26c8541254e148c00b83e08433031c1df87d50ece2144067802b0a6257cc257821915c200ac42887d5077e57cc42e88330a6200ac06788510ece1f541df80c72be612bc10c83e310a6491c42790a50b120cec5eb857509a6513cacc83ab0222133c0c7842b02f25374330868d111e2c5c17294671252002404480db272e12243488bdb0c0e1b4210cc541053a048c1e084e52a22063c30395c702f205dc4ad8734818f0efc3b485870faa0f8c3b3885110ba033c015818702fa062c06180c9018e044c58b84af04321c0c3c0918f08b245141198cdd110f34a41208cf4843357cc39f88872be61da439c8587027e0cec7e182e512461e0444588790ae610ac226946304323abc0b480830dfa148c38b859f07c121e628384df0e6b21e401243bf8faa0f8c3b3885110ba213c85280cf005614c42c483bf17ae1c24269944f27ee0eac56589110e6a05fc58884af16b22ef623184650856133a5acc7770ef2353482c8d4f08952c465eb870927ee2b2c1d585310d06426c23185670ac215b4921833b07c604fc39f8b59162243ac37e80150e2e167c1f0852302d21d0c1f78d9296b31c643a24b139dca3cb41258de28e6b04441d5873f031e05dca6e8689162643ac38b8735162124463b380cf00561f54428885d077e2f5c38493f715960cec0c580c301922c5c257900f08b21dfc3b6823112210efe015892b0faa1d9c428885d019e13649098541053a)) (q (ReplayFast.packedGroup 6 0x188e652862313aa41d4883884c8c47329431184b3180e41d44268ecf16d1188e2998593109a3b3c38d884d21a604bc85080cd0322154c25a83d50a661524311842500e2108431a8ab8994b0ed47624807896612745ff471b8a66164c42690d324aa3b3c5b4871b16c5053e1db8ca5217e21443e68807211627746058bed025e14cc0a7508b876e329485f884d2116441e4d78ecf86e63b3a845c3b7194a42fc42690d3025e14cc9fe9106972f01e45664807876e329485f88510f9a209c3e8880713ba2fb4299807b263d201e29f8ca5217e21342c481a1267e201c6b389be900f329485f884d267e434c2c481a1025e4ff45cb88069acf1c4c8f84ca5896612bc5f44b978e620ce4299812f10a21f34413853f0ebe17fc5af807b07f2052c1d581112391201e29988510f9a209c5db8bad262212cc98f43b7876e213483a87d10b1206844039135282a302c4ea87671765201e884908a8f8303545cb43b7a2821f442c481a10f82130c317940b0a92201c2158e47214252ac66b94270d460edc1dc93011a360d0c00e91dd235d201e403907513aa2fec2999266900f130c2c481a1100e274c06a849d01c239e2403d0d3025e201c99f93f116d9201e29988510f9a213c852880706860ce40a880791591201e2a4862f235e1d6428e87310e0610644038bb28f8345042c481a10f82503c65288b31acd422e83a8d9117c93296299812f0e3e446a3e0d08f0f8242fc99f835b23521a0c3c187630e0632944d7908f2116353c5fd51418b12068488487d0a26b14fc261862f076a521c20e84190a3a018c3af83431d95446e86989cf17da04bc9fe8b5ea2130d6c34187130f0542fe6c885930a66273a3e0d25521a627745f687c11805423e24e84af17c5422e097925521a636fc9d184e906be2eb4a028acc8fa300ac3e8908b109a41d460447d180561f44845884d211d426e299906d0b26127463b508f93b641b4609508b8056434c4ed8c17025e4ff45b547d18b1206841ad802b23521a0c3c188f7030e521c3e890d3109a36445f547d180562fac6c888590f8e16240d0835b23521a0c3c188f7030e00ac4ed8949129a3ce40978d670fa23002841c9db1e7204bc299814a9e732fac03d89da972b03540698b948e8f04e43a34ecfa1a6556c6524d8f81aa12746c785930aa6153c27b819526b64c3241dc4fb10753abe09184f29cf7154c2c8483b81aa20ec23741998f320d7c06a849d0b0213ec27b935d0aba0662730d57d10b12f1e99f8bc692cb0f444b24e178d0e118a6ecc355071936fe24e811289fb06540cb855f09f9364625789049b1f12742c881131099353e08c8e7a8afb127406a852f11360f44426896524aa15f269fc6310ebd1e3686991ab0f161e342af95189a770dac4058813226a46ac8e6945709f934a6144911b050532968d590d306e613f49fe4c7984ae376262dc72f0ebd2f1e42685909787008c0088128977b01ec5744b858c3a1d7a5a6d25521a603640c8855d1e652b861d483a508c525566df80f31cc1249603d8aee92431e3427f95288d130364344491f8a66508a421d38d08d920ce31a8420900f0eac26947b38f6657b461047b3895a57ea3d5c3730d2e333c3c588a70f3f47348c18a090aa64a423b3c533025e0dc439493eb199e154c84747478e52423a312c14b0222063c48080b702020b4c1668ab489cb149c2724623825e447a274c0d5093a2134869812f084a154c0c844a78bba1172212c12f27c90fce00c801f074e036c24142d18c461d62089d25521a603540cb81950a024bd2063c12f032d00ae298802b018e18343b481130ece0fcc39c84e9084a15dc2c7885910a620549238bc706a6189425391c112b60e3c1af879f0d22329416882971572198419d88290f02443c8ba462598a62da2212cc79084913a639c87690a621e643cb835f0d221aa421285770b1e213442c9255102a0e2c1a983552b162ef4a3d8b1c884b14c4212880b101e204c89a90d310ba4734736858f20ea1c0c2a99213032a034c5c24425871e0afc5b043f3900e14c41f984250aee163c42c8815176e0b54aca838e884b201c5d743f3900e14c4440871910aa0fcc2c78577123e24845e1837729510fce428885d0e8a1c0c9098bb282271834063802b0a621d9c089873907e62f4c2bb858f109e2144852885d17ae2b84a40945317a2044441487b30a6215dc2c7884d24aa1da43cb86910d5213a21f9c13f0e72161c29884d92426150409187032a22148c1e78bd30aee163c426885121a6495442e83f310524a8c73684252ade4d8449244258ed21e5c34892a7271225521f9c541242616243688bd1210610941f941138056031c298811317a5183606386250e8e1d9c3068bf90f5614c42bb858f10a2217442790a5109a4954869854b1816201c25488550e12134c5dd850309fe1d0c1d5884326c217fc66b8c028f5714c42bb858f10a22174426925521a6152c26c92130e064bdc3a28e6d17761c6427f813f254612a49b08c028c1b2fe43068bed2902302a306c53117f215dc2c7885110ba484c38192f70e862eec85f88330c1a2b6a3a3c6250a621c741b595dd19ea1d141c5870306a634ec06386250e8e1c74298836b19ea2d343a28703242657741c7942d00562f0c62d833b011a20a40c3837d1b2203cc70b474786d633d4aee871d0f56) (q (ReplayFast.packedGroup 6 0x3fb61eb841e9e7f007c00880ca9e73007400780ca9e0f10c42444b75859e0b4c5ba4eb78d8a1b2c8314eb3887e3dba758c53128653aae3f791190baa107a740d0730fa71f4c07e4e7b8356565c88c4e178dfa0bba25cc42b097248da6c7c5bd0bce0fc436486129acf17044358ca5875e322e40d87ec98f308445a7c167011d227605682349077227441d44fb89f614041fb4a579fda3ac48024a158a62164a507d255235611ba168c72f0e5616ec8c282d0940f1aa49cd49c5890212141ee80da934b15343ad495f84d21c34179801b2a8923d602081be917307ac7a5429980b20a640e348b79dd23c1c0f28ec8913b227445b824d049e389a45bc89d1c0e096447a489d84b609741288dfe907720ec44e8dd304be23d244ec25518f120ee7778de104a63c5241cd0b32799196e32d822e900f4954869938a8faf1da43bd47d1941e28023cec36926a11e3e25889a48e6b12a48db93f088df11c423784ff2689147624e8625109a39ec28e4473832e065428085030aba157c23992030f1d1c6e1d187ed10361e9405c83ae8e1b00340058269046216c4179462b805216f421f858d87de0eba2a7c26d125113f67558eb306063a021e7c72d27510ede329914e82970dac27e40fb81f6052c0cd8d9120ea2f449ee8bd6845304fc398858c81f708a41db854d0336214c9238199125a24ac2a780fb17b612cc396876908d64e6458b86910d561ab41669185252503ee396842b264a1cd444e93a9079e03345e884af0a5e03ea2a7c22903362f7c2a7884c876f08a40cd802b17b908a60a585890342213486984e714ad06661db81990452127484793dd20ea2fea1dbc859102a213c85283b7033208a424e8807211e4f743178bfb0a4e15d438682290332201c1db819b0e3608a424e8199211e4f745fd85750a4e201c1db879d033615f460193eb17621cc4315479d83362f523c8c377258d1c6ea8f872d2b9e22048de858d867e3f0a114c58d03320edc114926d1d5e2fea114c71b0b1a06640cd8bd5076e08a4396885910a62054923876927321a443158bff05aa0e3493a86d48b1b163438dc3b723b608a2386c15b02b205548a64229833208a4386926d17f64f746c88be28e1b216440a884d0332066c114857d076e2f54601933f17621cc431591c717fd18ae9d48aeb15a113f68d590d309f915f65ea836b18050e5e5ef869517b508a62be926d0332066c1db82291b1e0e5c605836b17ad08a60cd82291b1d189e0cb819509f658022bec199033621342be81128c4b495486996028afb56a45ef854f9d9e2d721e0c2cf280503ee42c87c710a2209c07d8aca872f0cfc398835f027e0cc4196854d09b20a7490993dd02460f0438682f302de005404981cd169a4efa114c229077506661db814b0e5a16240d084e703321da4963835b256e46a44e2939906be0e5c1cc877f0e2604e4326857c8333052c396876927321a440cc451d8b22164c2a7883a87eb0354869925502260d7c3ce8691270903ee03e80ff01f60fd416380b70756385c58b43b78a3a066c0158bdd1802127406a8625022621349368c0927ba2fac44d83b70aa60652312c36716d5188e24e858d822621346c7451d89ce00ac2c481a1029622dc45c8a070ed20d6c5a7877f235219dc4dd8a1524361a640cc44e78b12051c09781a10296139c3968769258e0d6c3be91a927321dfc1af839707321c4c348864d033215f421586ad0b1a147424584af09660fcc4af91848b1b10ac85084b507e6461400b801d01b5147629992df028e04bc273814b0e5a16240d087dd06b61da48d49399258e0d7c1cb83990efa1c4c3bf864d0d2206642be870b0a664a442a9851d0b1915f62c480e10d6617ac3af8549099e188c2be90d3109a49b45c7960518dd15f60cb80d316c514760a3814b0b12068427393990c4e1cb40978533109a214442c90d30f9a1f1c94895e9294e1c6c3e8817100f64f444dc86250a0e18ac3af44e78b12051c0d0814b0a6600ac3b487dd06b61df43bf91a90e06322c21584e7091612cc2be8f3f18fa529c2ba87d689cf051c0a5858903420a44645835f025e00ac27390a1107203340cb90d3109a49b460444e7828e052c64587690b120684148835b169e1dfc33b842b0a3a1e5c356877d005625344a484e70b7615d43878c088a3b143429085130a3a3adc3ca879101561222645c02b028e052c3b4858903420d6c8d4812f05220d7c5ca819721a6213484d4137845204da628c56f262d134e29384d296d314a4a1b4b4d991651a255cc65d27c5259624c93a2904b14a441248338a5a48523e8c943125e559c483471b928a24c4ab389088c4f1cb499287350d524ebc28583a707ba1e743b780db072e00748c4875e8c4712cc2578c508afb12cc2578c5889d30b3407f44e7825e052c2c481a100562fac79c84af113615f4426885110b2300486987cd0f8e420c08886271826139c9ef80ff06ae0b3459244e781a62daa212c61d0ead0ede29784af01aa25920a7c53f1acd052e1db87d10b1206840a785490c46277460a812f0a6641b4259884d109e216486990a50f8e052c605857506b613a4601842b21420f5425a84e7019a4f7c212807110662b6a274c84d025e2d345b6414b90a21f34426925521a614cc097854910720ed4a438c0302224d8c274814b079e2b6c0388635083d) (ReplayFast.packedGroup 6 0x6744cf42bba8d20aec90c8a2a857751a458182bf028e0e0c581836928f24c14a3d94911a7e0b8415d5491a11628d2a3dc7850d760b941be8fc8a8f32c0c8458a36a8d3067c58b4d3f8e620cf469f54618e6218c419e875ea34b4d8c8d2542f8f9242fa994c365258b4cfc91c4d3f8a8a34fa921c49f248524868d592550d2a127c49052659d9e2c0a921c36b08e71a5423780d508e547b60a6838ea29345247b951158e06428a882c53723d93e561e88f949e9b035424c83d1025e4ca485f4f3ba92a518a724c35f245920e688a883899db01ec9214ce9882a134259fc20319d92ce639786170ebd1cd62bb87348b1b00bc2c64b2f8032008c0a2954288e301ec1e880d7093203fc9328470965b3d340f58f3a85772ad458182bb097e0384a1789a39612035c51849a18b0e33a40e9856927310f0655a954d220a0f044d08b2d165e04bc089852d25890f0659c89a301aa044c3df83c0967304bc72480d516722cfc847c119211d4ad60b18761083d049e29f8ec50e2613cc92087570ba64ac409392b4a8b7044408c84f314654c4e76287131ad24c4aa27c99d027225ba9ebc4a927ad490e2bc9242a86f52b48888782a8670354312916aa85f2ad49068097220a3572a13c4c52679495e21e8f6e87933b1499085d90791392603d9257217d20f61af81192bce28e496b8a2d146a1a443548a31107a28bc07095f301ae12640c48e48a80b0e1c8d8926ca8031da4a4953fda3060df29fcc64d0dbe1a3a9fbc9c501c14fa622b92e8a7c7120c35c53df8ae61da421153d58ba64de27fbc5e71fed4f162f2861310c61fac151886a9fef184c7fb90d6a77f069c05080550f414ee642d869ea76b15048e7507d83ce41f29d7c01505e541f62f383ef005e171c6b3886b0cce41f29d1c047274308dc8735137807244da9cfc2372161072602b85e703ce07229cbc5d516954e4e11b804121cd4e3611b8f4882bb017c0ae808ea3d307842f3805923d14e2e2049361012147e60ff91f88cd32074334538984261d441a851658dd245926bbc0411aed4e1e02193cea6f70814a5650698bb641a491250db8d1e1db405247cf825e14e430384b100f61f3c85f460d952a18349bd50638b92436c831460d8c1a067463353858422025a27dc4fb217d0536099814ca6f72804671c12f19c544ae099912aa49b05249268386a6c70dac3c65361a3960f1a237c7df11521f6c41b80d50d2a11ba9adc5490e620cf49f053538b9a0ec49ea81b4a69b13e40a8483d907a2da29a3c35928ed49ae9358fb6a68b3b3c3df93f8a6871cb492f876927361c2c3af877f0c9a2d02998c1230a8205ba98bc35d05c1494e3969252a6230afc1c6530d857e57741c752d389b213cc3898ec50ef6013422793ce907b20f492a92d2a5ef39b4a4552f5a49a05220cac0d306e606523e9c7d30b21475638a91d4a5d704bc44f52e58f9a56b21c4c35f07114b8e2e987569eb31a349d04ecd836206b4194458d8b821632002c5e90c920a8c00248858fd61fd486b859b110918ee28b850b0a3e1444a288215080a18ea0d9c1b31d9a079c7ac41b3836607b47ac4f9586d604bca984d7d9f2a0fbc6be4eb18e3a3ac2970c02b01754b7e1da845ca5ab40bc7c782a31ea923de06488f6879313cc762812707914b36870865322c208c2891c60922454ab626e82f2a553232405d89528f5f035c3d752a3985629dc94fc0bb18850b1eaa68b17058e0b345725293ab2a293c93ac361147543c687880be9a5f161c6975153827a454a933c24b1da946a609f8376a2bf04ecafc4f158e3a32d2779c60926a53bae32d8fad0f2d18e631d86390e62457a76dcedb28d651847b14edb9dd63c5411f8eda91431b8c8d444fd89fa228496a430386063bca928c2f914ad3f9678082fd1fc9492610490faa48712941d68824a46f127c312416b82d6056c291521582c64852919c02d299645248334889840a222290ec2731e91485601f821126010d2e1a581d2a407172412e8f4aa4030a6c34f51fb827e0cb28f9c3592afd477693e838ca3b724dc34751d1a36e4c128e4c06d03a947161018092a36f1da43969539273d44261b0838722f244228d4d1890ede4e62861c4dd27a134ee4058d3b218646ac8ccc4f9268517b63be87590eb617b4943518da05a3c641228f8ea3071da496b879b0e720dda8c0d21b25ad129e26286830efe1e0c9a3856d094d44a61b5878d25113fce41f92cc9e2f46549e04efd8b9e1d6277ad12911093ae62f89112977b3ae403c8bbc9d7354fc4f84ea78c8e5342752c43907d60eba744c2370d1d01ae287831f00d50d2e18f834a911309cc0dd41d7882e4a7a035c88903ae01ac2914e838026002c0494e7f9cfe3fcc752830305ea3a9a73fce7f1d063c5c17f8ef49d070bdc1828efc9cff39fc74182f91d113a967f98ea505fa3ae27f9c30706020bec7f951758026002c047514da96e52fc12f82491ba1450636094e8a27f1afca745135864253ba3aac16d082e025a208c755082218fa88dc7f10ffa00160e38005044d442606c8139032d441e2a18596a17f14dc900509b8a9644ec01280850835423e8c68b68a1170dac76782bf2471420e39493b8a0c7091489f4ff586260bb277fceb505f63fba754cff51d523a2c17b8efe9d530c0417a8ea89feb3c6475d82fb1fe940166ce83ef2041)))) (q (q (ReplayFast.packedGroup 6 0xe641738215034246a49c84069873201940d082e70426085403491a9215901a6034955107320b9c1098065034208548d4933101c20334a2d93d705ca0ad4480818f09a202dc13e89c50ada1e043818dd717e642ec5488a8d096615d43e950bb80562fda6ebcdd7181e4b845418aa129ce2aa2034c39905ca03842c285eb27661e4c86480c902fa548a032c39905ca5544070945b00ca16542a2854306fa42ec35b847d0bd644b48644065aaa2516c06d806500d20e6407085852729516e009801d003e028c87b542f8f4e21c29e9d3d32b41502e287813f0b2e06829f0d22727c14ff62b9876906f94f861cc93fca7af0e642b893c2a7a7489c2cb512d82fa44b29e1c3772b420df29cac523212342441bb512d8b0a27142f585730caa44b23fbc6490546535c3fb8226a6ff0fa45964e099c12380a971c27b05c90f161e293c325c545ae15f8ecf01a645aa9bad3d127354d8e03f935f897e4c129a9c3ad094a412a6c3c019003e036c6c34daf87de36ba487c01f0032036a486c90f12ba0b0c486490f85aa0afc487533787de0ec27f4c0a308f23fa2448c5bd0bca224499b8612a66b1b94a3e4d3b86d634ea035c52100d54c7e9498b5c9acf00bc6b3471f8a6e1c7a596c03b165932861348ca0a5cb14e4a1e528d815a346a072c53701c949d62bb93d6a3fb00ec9a94eeb8e723baa752c5c71d49478e1b192749173093c45c50a78aee429a73ac4df1ce9399e2e68e66927308fc49c475586260bba10bc2170ea90fce1d483f29b0f361c03f4c518ace31424d4c0411351427e13a93949d0b0a0474240b3816656da841d40f00fd415e15f82b9162d3efe29b931e90f3136c43c4831859a20c27dbc53323c53d1610b95408fff14cc3ff4ec98272420a740c0d7213d39d628a8fbe87e70fcc03f4e7186ba55e2733c03b0765396e10194e29caf1cbc2f8830c9baf12a47404d8d85aa568c1c7855310262f1e8e6942490fb083493b46718b8210fc43e86cb103a19c2596c5cd290606d258cc049079a116ca2f93ce94231724833493985260284a76410d821a43aa48dd3d31fc5241678482571bad22de48d8905116d246e5968ec8920b07740f08fb691c727f450884ab13f520d62e48f728d73118426783b908c511ce71c905704ba3c9a072c49926e901fe07288c500fe24e44a0819d017622d449a909d1e9a24c2072c07f0056231206ec835114613ea03fc8c500fe03740cf892c80ff03742c1894d1272039458c91a1025611cc45a89510d7225147318f451a7e24d4498890911c60f44246853701b201fc94646b98b06468445a873101aa127c16a83f50f7e03fc03c807b11c64d6c4984473929a037407284730b0646841d288b5128a3b147318f45127a24d4847893088e7490c49c40e581ca246a0e1c49f08e5039648480190b5a076400f80e506c60e0c4a680dd0a8a160c49c85b301b20ddc11a8e571cb6070c1518e6711c639c41a386b90e5a2cba06ec0dd128111be24f846e918315dc5e34625920a4d8c42640dda66a25348fe8019003e03742c48939074a0e9c73a84c90a9218bc20f8071118223141d28ec5093a24d449e926d109a216431287c70d22363407f80bd056a4b944794e75874a3b1424e940b118a035473a8935127a0eb449851fd8b12133400c801f01ba24e424e91fd11894cfe1b0838e91830354460533583322312989c07102a14b9634286f092d316dc2d28717256d230606b88c091ab235405d8968a3ff3cb471f82431f4947f606a8e78a36f3e3c7e2823f205945a6a9594652a39453601588c88647035c19151378a920d0c9f050a78a4e429a871d51722990c0e52b83031fc9234e1d28ec511a542e62a684db074e1cb469788809e8b131ca054e638a8a47ba725c0e71b392c663988b098b061514aa148f5841e23d2580c6450b9219ac8718f729577375c6f582451c3128ce1538b6c9463174431c49cb8b7e0fbc89b49ad84c235da4d4c20b24ed268e3238f44933b03a4737499b84ee4922272c11109c9208e93b875688db0f441d684272b92208c23649899336262403d8aba933701e403e89b0916322c41d28ec4916314fc98948af93964462437c1330c810aee0cf8a2b0576067458b886f133a224e0979591160121be4379593160521be09c883dab22266a320c07b0a6e4b940a84637825e4cfca1743c18ed218da15dc2bb0c8206743b495a10fba2c5c1e08b0310de1aec90695a501c2224c37286df267a1dfc0c4883d1612392cae9899e907b0aec320933d245a1ce41e08b0312de20f4519489381c2224c51882bf26bd224e58482bf1cc521be0ce8b1716060b9443789a92b2628d2437cb03058221bc58c85430b2e489c25d89a31cc521be3b4873f07c6181c31b8fda8783190459287692b421f7458b819d16064c1491383c1116222bc4b791b701a642e41728e6287831da4ad09305244e48b41af87dd033a2c0c44983c105ca21ba449c7dd23fe22f445f91d08c832c0c51c819d033e26b4ac98b168ab745748ca808e89f70f4424b86950ab64cd21e4c07b0c0e12c48fe8893112a19048b484fa878348340cf8b17260a34fc24584c5097e0f241e051ff962e28d416a85830a8a1cc4a2d937f067a4d6c7dd875f145a08548ff537f956a0ba403c8d111b164dfc750508f80f6423a15dc2bb28d142368468194a8d3) (ReplayFast.packedGroup 6 0x382c6e080f11c712ef65de941a971f31fc9458c6f0d2e2e3a63fd47518fd4a2e34d8695173549f62b6877c89d312c4274524b8d2a50ca8f2c5eb0ebd42368469350a3770e7c80351b1a37654928cecfc50732406a3d7c2c30f5d3dae2988f6aa3030cfc39889a49cc33984a12512986b2425634694aea0533a347f3c2330d253e36244807e9f13302c1b48b649ef70d94299838b1ef64672712c533234e389409988a3114e1f348e6815101f2164a7bfd095018d1e361b986970f193dee2a8927c9ed71ccc794d1b1238d398616a8e609e270b549254e3b8d2e0b048944e25a516469a4cac995131d377e71d8e251e26097c6ef4e2584b609747124e3b9c763ca412c902890730c8418f88389e2f367478c81ed20553c26715902d04963e3a781d1850f053ab67568f0305f63f9a55dd4791efe2aec1218f0896b301fc2c28b588e031c048c04eef8a82058c78b4ee18cfa1a0c76291df009a4ac49e74edb9252518c3c14ed58a1614342fe4b119bda3f145888e0a9bdb37b47c782531bf11a4e3498ed52b363f1276ad1e504763bc272ecedb1cba3b5411d82551dc13b5677782491da9397676d946b04b639727b0c0a704663c06357877e82d315e40b44ee9801649da76cc88f0cb61dfa126c24d1e023dec11c8fb4849b3ba47b0824d1db13ba6120823b1dd13a6637985eb0ded37de3b5870f0ef937d67b58df51c5208f47c64df584a608ec6fb422384463a626f6c23d14af08ec715487990f237b46fa823d14ad37d66f68f8904a637d26f6c25504ae08fc6f655218ef21e52168c54d1672461416889a4aa3301044945517814e541203ac07514cd53a62a08e9e9ba7477c3ad47958f2a374a79dc04129f2518c3ac4e9fa1623cea6e6cdcd047a092c74f4dcd9b8a08fc6e641c1845e08b42d081c09e773cec8e752678e62491419851558472093c6fc4e07a9d23bc26f3c64d0db645526e9ce071ba609749334dd39ba609146f34eff9dfe3c320cac19516d5543ea28863ca9ef3ba474c82fb1f5553a67b682431c15539e7ef825d1c1553466f18ef1047a3b9267fc25719fd0436861810ca987185c8c24905920a3ba2a5fd015296f3ad41838f0ca5974b2c11854b58bbe2d2a5e6d0e1045e08b45e680b1039552a6809918f1c3904360868572a94f0ad407c80ed12a9529615a904304a2093c71f549380f6287a9ffc4b327fe41b214bc691052d1b6625986d8a35b46b495054918ae251fa893c5ab224d2bce25984a915e526564c883ad132904d609e81348f2715b43c98488a9070c14ab44a1589162852a3dc84d20e5381e3ca8eef1ed2090c703531f903a19ba844d08923694a4e949931f17560db452e4ddba8f6520c76e824b1bb5520e12e82451bdd51ee7178f1d04863e42a3ccabb0496097476c5469aa3a4af4aa95435a86a0542991c537104e1f34991545f80ba11e49fe545b8d7a53a2a05c5c7006a0eba99cc6bd26714ff605680dea7af4f5c9f0c36906d628fa9ebcb8106ce2a229e9c5c303da419a151c6490546089a9cac59f29ed4ab604f81df04861fda63dcc57075a31ea928c5e71de9483e27e810902f546ee3b787712376483a911c1cd0661466e09f8839066545de1eb816aa19f0ce486791f0a25b44ac42850ed801a024a867c5d10ebd43263ae88f509f9431602581bea187137c956426f84de223a7fac29b1fe942ee2049306a15b1b04322843f0cd90a660f2829884d309a47d648b7843622dc55a509183ee538a7fac5e903893f963248fc10d8a17943fe88090d393f0614a94c2969f01041058b4e8b33207c43988690b32184a7b1d6070c25312626c84df00823122713c20d037d0a662f382989bc3010caf54dd78b8607842f386129acf0f8c04b4d438dc251f20f1c29b03c531661f78d6698971934359403f807e31260af81288a13141c2844a8d8bd24fecaf2869e94af08ec713487990f2295c6f382491bfd295e12f824b1ec521e67038f69048e3f023cac795049e095c11e8ee08f2b1e546f082391be91e5611f82511ba111fe3e98c2e88fb12bc2598c4a839713642b94065a7c201920b4c529244501961cc9091151a4b5c546806507320384354879505ce072c0d0847d02d20d1c186447d8a9602348cd41698732072c0d080e1151a11fc0b484d90a8234bc1bb41698732072c0d080e1151a1aa417387950f2611fc23e80652aa216141bb91a906763f0c43c93a526c205a480748798146061c0be88790ae505a66248c591a8638f4697816914ad31661f883e91a7a36ac0b48d2e9893087c62b8c5900562a1210fc4ab096631220e5c39901c22a3435482e705ca1e4c23e83f300ca43b4aa88585267a067498281290b2e43142838d1b00ce15cc0bf83771bae087c0e590cf04ee1dea6ebcff5040a3aa2546c39906f9295e6da80f520a511ee2c2851108f615ca3e9c60d18d901a61c791770f150196070839900d20192181c18709f905ee1818fe514ad01a61be909125b101961cc82e506ba0e64070806500d20ddc1be817b0ada56820bdc37d06ee05ec3e985692b411f4e2c293fc860749441814069a44e0fcc070847d00ca05ec0c3839905ce082410982e50b0a0ddc1be90912766502c3c9828b1f8615cc2e790c280cb0e641738213042a019428385150ad205bc0d0837727a60df2032c39900ca1f4c034837c8fa7)) (q (ReplayFast.packedGroup 6 0x2dbe4ee836b2af9156e2ad92c706be4c1450ec48b283627622add39b0e5a15143b492b1295e4e043488a1d258d0eee5ed930509160c5c2ad89cd07762dbcacf935b17aa0e5c565807905a650ca5b7cbd100f6367404b833d200d235e11b935b05d10eee1bd83bb2035156e18b8545260a1da4396939b255e4ac438592271cde4344963939b27060354484890b27a22dc218bc545062e235c4ba8a69249e1cc469b82d5200e0e4419e880f14361f3403c8d9d0292156c08c8a6491af0c5c2a287690e5a4b1c9cd94af255e4ac434893810e16287446b88d926ea29240708a9b14c7035c7374a1d86be4c7218bc545260a29dc5318b77200e1cc44bb8d331a6e0cf450e80791b3a4a3c8ae85231d962d3c18b8ea894c7231c4648a710a8a1da439694af255e4ac4330870b147a4dd47408a7280e711dc5d181a116de01cc3018a631826305c71d8b6a94c702ec3e9871d13a204bcaa4460397ba180605d8bd280e7297453480731566548cabe4073a49e25d429c80730e3a0b541e48391112e297c40587032b3e46ac3be8a630ec64d2a039d007061211fc16a84ab1f8a0e44406880f105a21743e6928b144a084410981fb040a36748158f551e325554039807b00ee180c30092cf24661fb433380bd10360ec4221529fa8ea29928b8ca732b3e29ba5bbca7b06f6294457e901a96df11dc5d181a122e22dbc5bb8c1318574b845fa4b7785aa3f143b4877f2a860b9491695a106be1a4498e4b6f88ee2e8c0d0917116ee550c5b7938324592dde94f8c2a96df2dbc05d8b76a707034c1618fc500ca39ba94ac9e1017627a28b8d1710ed21dfc95785d71a6634dcaa1958d245a56847c7869127024e0c52492951f8a401c032831b1cde0a847aa538386be1da43bf931da8762044923866105aa3f1436a806504fa39bc0758e2aa2e31da43bf866114ee29c48b8959f14e63a0451e517194ee29e41e0917114dd467608c852d28a52e8e0cf8ba298f72a5455383ad15112e8e98e8ba300ea406c8ce83812b2e053c39893831742559c89b947318f64082acad4d51ea92e8e03a919d2b2a565c05d8ba2ab2f31941618b86ab2b2aa41618a46a63b067c98e558d8ca62ae4a8fd16104694c76148835f263a467223bc19d08ed432e865857288ef11dc0cd8c8088ef066c3b4951f0a8e165c3bf8d332a86568469785f508ed550e9499542aa3f066cac5854d27364b1c39687691a6634dc3bf877d126e1c2c9c091a906ee547c29182290bea41faac5ca672b07303c9708bf288ef193423b541b825e0e2c405880f02261f345ff90bf2b3e2fa29edc0f31b392e669ed836b13ba2e6406a8079283555fe534957f182955e6abc8bf8aaff0dac5ed557d86fa406aabcc36b17a5440655c9124942744047e049fb93f6260405d8a1299030df46404ceb99d629c227dcbdd17b62f445ea82cd09f5441603d8537104e1f348825577846e0b925c8c6951721323664691c8aadf2fb4acf8c02aacf0b0c15e8afa95832b041618afa8e8f0dc43a347c181a61f02640c07520352e8e64082c317452b7603d807915b90e5e1cb8bd4a5bf10ac96f531da7063032882d31d2209556e47a8d9ca917500459152238e76488a83cc38b20f2203c28187cd291555661bd9008aa9b034c06a95ccaa8f0d845b35545a79e0a3247ec16111f911de23b86b2aa870ddc80d55418cf241fc3168fec95870afc56144fb8c0e13eaa9fc361135d539607595b08f5f127c30387ae912f225c3a2530ba6161f6a85ec53b296601fa27dc6950dae21fc92a91ab09f541e61c590bd20f1266603d807d1331516e03d807d1315224635e889091ef1a1c47b52018bd24802919c1df2465502e2de945aa19f1cc486753378b824cda9f4c6c329c901ae28a806a9b1f079c6c753d3805a4f4a9e2c43f28154dee13b937a9d4b00bc75248b98b8622e2489c5411225314602493e88d4b158462846a1a7361a843528a0700fe461238dc0290e35436e06090daa56b079c9e2416582ca4ad2986c3692619457e28d915e81c7051c071467184ae19c28f4c5c323d1539615494e4836701c40d953398bca4ce294ac2d525294c2e41b930aaa7303a46af5169a16245a2a43cb951496035c54e442f8d06130c21792dea137161439d95f6885f10bca4383b50986047484d530b884e4c2a7c6c3a707523e32977c9b925dd54469439476a37b4604114854d2a2246f26c6c3631b1945ee097917aa6171234985524f86f604dc80d4913824a244a2adc4d90ab5215e372902689f3215c1c5850309f2493aa94cc1516da1a64601446d8a52123423644a18d0a51dc16d84a0aa4b0eb4810552386d629aaa51c54b29454c461b4931099af18bc66b54db8e0635d2a46c33d0eb547ee39891faa8f317d42114f079e0e132a8f3c76323cd51d652f83ad14c14be625b92f8a393148c85991c8a8d71a44a4654258c160fe2a0dd5ab10214ace25b92b2a79b4b5c33c921aa3130cfc03f854d0e5a161c31787512312494c26e82ed26e7005409d93cca6a30a14ab98288a56324dc388877aa52b0afc5244ff386c63fca799c0d71e6548d6adc8c0d2b722f9cadc849717f927ce24a89f281ff01ec24c80fea11b0dcc84640dd896203744139234a5171824a6d8503252948d629c807b24691ebe1e887ae89ff13fc9b94c7fa0e621347678b6498df) (q (ReplayFast.packedGroup 6 0x162478c85cd1a3640b40e88fc501ee409c20a902b117207ac3f4884b01d2104ea5e8e6f205e0c9e36e947c83a338ac05c843d1a3640b478c81d1048654b47c741d19c5602e421e8d1b205a263478c85cd07c601cc2c490d10876409c3758403082a104c266902b2a5a3e3c878902f0bca1c1c6998d3700ba0c9c0ed81e1200e3d5488981d1063e42ca193c6491a6634dc0da87e10fd61fd400282271eaa0a9c0fe91131992406c19390b28e0f40bc32485cd034638ac01a83a31cde12248ac856f0ff2063c877885f02220ec43838d6ea1e34cd4a6a8e6f1eaa078444287e10369434601a90f1075d346e78c803507c62e649e2825d10421ef405f809b013a346c73750ab882a517c815940b205d10f67158d9d087a19a221fd1131cdd10f621e843f1a0b4dec803443f887a3674715803501720f8c81685c7087e4f1440f882110d21ef4682823704963e3c87c8f552156434481581e70bce039c3098e6f0d7a4cac81750d18dda082417150ab8756492420e4d0580e6162407380bf1cde03d404f90271f1e4cd403290f904c240bc80d8f55055a2c1a21ecd9d1c5602e41f18f19087a40b407a9027172208dc121888f1f1d2e464c680730b122e4481593d30fc21fd40738e6f266a3dc48178f8f00ca192480d82a7044d2e4637580730b12173c6828f8f01ce1334737847922ae2e4221ecf191b3a10fc12e8b2d1e2e077c7aa837381ce455c73740b99c560dcc7e2843d017240849838043239603a49b28e6e817310f41b98fc51c5642ac05c4929846e24a2855c04101d239bc02e80931def082c80343d387d20eba05ccef707a638ac21e83731f8a3a3475987e10fce1fd43dd80f7204e1b7481780e91cde434405c8fc12155434601a90ad81d239bc05f809f21574a347c74eb39e3206d445c81db03ba40ac8038f550b9e53bc2f8863d062a1d447ff43d39c5610f41b98eb3204e3bdc1e98fc500e61624264899d1657010402e9497041e024a1e9cef71d6638ac1b9843d00e201cc78c828d205a10fc7e28257165614bc35d90270b8e162426480e91b22119c737885108f2525c413902f0bfe191485683f71ede21b41e982bd27713bde759902700e616242684ecb83ee534a5bcc5eb16f13ace7158373188f03dc7e24b79841e4a72354c0f31c5519a60798fc48c57191c7c7443d86e63f149ed8e2a86e718ac1b99387204218ac715866906e61bac813843d0dd240ac4c686df00e600d41f485c101d612741d78e6f188e20847b88b790f7a3e3c78c8243017d0dce33486bb0c5638ac0398589205a0dcc81386e5099240bc3228b791e321aa4810804326c2025c626c211200d2de61038041012e024c031805d091215bc0af818e8d5338ac75981db1d010dce21e848b00e63b2c37780eb095e12747378c4700ca1aa45bc901b189a0dcc53e4ecb842a3a0604b8e0d82ce401a334c62b1c5601cc2c484d1204e10f423e462b9c563674706862b205a1bac642462b8d76367407a90270dda1b94817902b1b3a18ac81090ff1e323c5c12e8b008c5719142de843f0cd218aa4c6c09f013a26347c74e3b81ea3672706cd9d1c5601cc2c484d1190b03d48134c75a04e40b437b843918e932062ec937898eb4f54810443d887a10ec81693872041313e34786530d252e8e38e8896973310f421f9027172b10248104b91a05e4ab47aa4b839b3a3c6478b81df0b9e47e47aa4b77a05e517c7374b739f8a40b48db825716e308b40538e2a96df061c75d4ae3814639ba550cf550c8a2a32301c60312f1298e1f184c8944314b497349a185323d524c6cf711cdd128e01e818e879f08dc06543759dee313c2518c5e862f0c5c34b8b90862f31d434c8ba480e701cc18b8375033a4834aa183cf1a7e025c6ce898d00f62e5a4c6c0971b3a2286a2d89ce879f0dd4aa189a1114226341e747d3825e02ec9bb87d2931b0df480d957906d60d9c05d8ba88c07576c4fa43cfa41a06743018d3f012e0f3c6ce89df00fa2632450c19d1141255e4ab897900fa25b250ec97b094a25e2450d20d14ba0df480d8a61143a12fc07088a11cde401c1908f55055628ea50ed20d27ae129481349a1aa860dd4906819d2b4a1ce40708e6f0c5e22844d08d3f012e367406989889343034c06a8b9501762e0a4abc079292522860708e6f215634cc69b90071142035c5208a3f092601ec8138d9d0b2a025c8ae821101223f1401e80e91c5522860708e6f2156290c53f82bf00f63f149c28d9c8c5f18bc06994ea8c5f29cc06b8a3c8ab7276c05d89d0879f025c56e8d9c86eb0dd464081a11a6e0f3c2ad95430452468493c93cb11423f122adc1a1079e1cb44ab895915c6220493c8b7311420af47e2437586ea32021ddcc67017632121bad5832a861ce496c83ba862f067c18b807509ad0c5e0cf807308ee0c5c0cd86bb06ea281c07084c91cde409c2ad863105be553437a455b812e03bc6ce43758e5a46bca0a862f0a9244dc1cf902b13423f147aa81e515a90c5e039847706ea066c4c08a8f0e5a0c5c3188343226e0b7c9ce8e0d150614fc5059525154111de0cf958a86eb0dd435483bb948e2a640708a62862f288403c8d9d1442296c5238d0b253101ce23b8ba3034201cc18b83bb0ab64c145b7957f14392dbe245924f16de55f416a812f06d6401c1c8833d101e2e643e690bf2add) (ReplayFast.packedGroup 6 0x40ac37b85bd07fa2bcc0fb8f54863f409c7e2902d11c2083c8108af308721bcc3828abc83af162408a902704021bdc63a820f095e2b9a08acfc5007a40b47a390210b8e52247c791b7022a0f8c20a840b205639bc36589391fee1fe47aa88670c26178c8484115807a52247c78fc5205a13442648467165639bc08a893920561bc43fc86a70f4e42444d041158d76083ca7c84110dc209ac030902f25aa2a8204acfc500aa02e46998d371e3204540ed81eb03ba401c8158f5500c253bc89a8315063e075c01e809502c63aa2208c03d29e104568168fc51e32015405c8073022a10447e2902708fb558421dc0f11cdd10461f182510b92102420a9021205606d436587e90f5a212c309859b0cd504568168fc51e32094408a90270d9a074437b8201895211f20e8c5c911c240840da8439034f21d43f44115a05a3f1478c8251007a162426884c908ce04540d38e6f03a2496498d8f8f26c20a74149902116162c141d68b0683a3162426884c9205a00f47e28f1908ce045437886a32a25045635d825111c21b84810902f036a19143f0885b24023d5403091c480ab02e402a8047022a09d40e881d583b6439a0e8cd9d205a427c8158275008e4ae40658f8f0146191c73781d103aa3d54150907d165240820eac275008e032c00981f3037a167c0ea41d1956a07cc0dfd2511ea9045605c8055008e36740398fc5022a076c0f781bf2055045608a82371ec246da08acfc51b3a162408a80811f8a367410083e303a2102e816902b0b7a3f1436580470146032c1358f8f0c8e0ff47aa8fe9205e1bc4a5e85e5052a1334431846727710ff614785e70c26212c88d42019f8a08046ce41a7a936134208acfc51b3a40b40408fc51b3a07442c48d9d18a240842e38d43205e045432286c10f46078a08acf550be207e488940559b3a40b405c80731e32172402a8fc503d2094441a87e9109604541f180ed1cde069c81586cb297a375c8178f551fd202020d3c08101da39bc2c48d43205e1b0412881e9160104566ce8073017201542c48115034e3f14100c4d10992525c0e8c0ed1cdd069e78c902d022a3f1412881e9106a1f843f580730b121344370902f03c63d540768e6f1d72080480341159f8a020607c902680ab40b478c8055048a3e3c036c0a700d708dc11640559e3217246ce85891a6634dc036902700d620d402a87e10fd2314402487f50f5a212c81592b91f1e02041f183fb03a640bc3729335099a39bc23a88851d4e3d5480d85f702fa2cd42b987930d610206813858909a21aec843406b9e3236746998d3703b63c5c0ef86ed1eaa401c26684d10be2104403583d503a2148a02ad0210746409c2e48d9d005a16240da87e10fce1fa43da884b034e13441f191fd0102002c0628ab5022a40ac0e9902f266a437473780551f1d074e35e94b8822b084c8034081a042409c2c48d9d0b9206d43f4884b034e13441f191fd0fce1ed43f083a3005a409c95c8f8f24da21643e3858909a20f8c15a80b701fa015602a93bf010204545b741a78d761bb4372902b205e0fbca5c406d9e3236746998d37091601b48108049034e076c78b81df27aa102c1fe8f55200e54cc2f8806b2266074619081d2834f01242e48d9d106a1fa43d684a909664ae4315866c80db3c642e48d9d1a6634dc1f584391d4a2cb440f81db1e2e077c4398f55200e44fc2f8902f00d61b8ca7d81d5062a01b45188ffe817338ac05c81a7204207442ec843b0812409c3348707188d1c16149828f1cde3d540fb8fea8cd3069c810843b11c240ac05c8409204e07442ec83e31c563c6433482371d1a090c9fc8f8f205e3dc43618e6f11323d5415791e88cd3069c810843b11c240ac71580b90812409c0e8804300e6311c2e18e2b0066263433487b90fca419c0f090071eaa018463c4669895202fa21dce2b1b3a19a40d390210876074413b90b0887738ac6ce81d10cd23c647158d9d087603d45c8902688773c646ce82431f1e3dc4203c0e71cdd07460d3902101720f8c715902d03a21034204804311c22e648138407188e081c3f74031813e191c75d866d006243d2203d02b205a409c3648e2b1e3209742038f5508760a3437b8b3a887734cc69b80eb1cde07f48898cc9260204fc859440783c2375c446920283a340b47158d9d0cd2069c8108e2b017207446ce83e300e6162421d9027080e40ac2de843d1cde4cd481786bd0c1e3e3c95a8f5503e61fba307c2612a5d10f60738e2a887738ec71541d19b3a19a478c825d1b3a0f8c03985891c76409c203902b1e2e039c7379335205e1af44d541a7817238ac21e81d1008210ec7e28d77205a24a405c843d07c6074421d8e2b1f8a35dc81690ab082a40ac2e0848b006a0e8c0398589229e3e3c0d3809f21a215dc0748e6f064e40bc36282950c9217947e08fe50ff2219c877885f0c1e0ec439187052409453e020854ea1573f1471580f7204d35de1f18b990b8e4f1412b881f01ee43440748873204e027c73790ab1f1d10ee0e8843d087640b468dc5db0e0f09dc6bb443b83a210f405c83e31c562e6421d9027082a40ac9c693c5103e21cc2e380730b124344a05809d205e4cd4737443b887608dc1258d771f1e16848a780eb1cdd10ee9e2881f10e6171c868913f013e02748178f8f1cde098499541d1887a38ac05c83e300e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc04d90dc810300cc7e282510b9200b4001843703ba28443f087e90fea1eb44d18080812b2cfc016408181d245045bb8f8e80e740b47e28f1904a217240168003086e115c810803b00e640ac36581eb034e2842039cf19007640b47e282510b9201cc7aa81dd14221fa43d69141205e020404a8f8e8103029c35b407380c2080c208402d805a36747e28073010102a685086b280e7000c22c86a8805b36747e286a9205a00b47e28073046e46dc8a8902f216240842e38d9d000610dc9cb902b03de0286802858d2c0e074a039cd9d1f8a0204816802d1b3a3f14001843708ae40842e3807320561b2c0f790050b321632039cfc5205a01cc81781ab0baa1b842f5844d08ae34cc69b80ed1cde11e403f94dd0ae6475c21140958c8e171c3f487ad0cdd01ce22b90210b8e10dc8a0886d10e21fac3fa90ef03c616347aa902b0be207e4a7f826b1f1e24e421f402d9b3a3f14001802d0d523f1478c81e9086e116422d902720420fac08a8b2c805b36747e286a9000610dc7e2902d1e3217241288d9d005a07a450887e90f5a45048178073204e1b3433686471f1e03248a84073800610dc7e2902d1e3217241288d9d005a07a450887e90f5a450481787e10fea01cc04a8e6f127245447c740959e323f14128932b1fd23e3c7aa828f160501ce064800280ab0edc6f640458dc22de2001c0730172015404a8003008a3c641038e84808b34dc699800304fa025401e80cb014240ac05480a302f24ae47c78045204e0a4c36f8201272a4c549ef42938b86409c737902f0d8611a432482a9210a21ec433829303b638348ba42938bca2a343098f5507c607f474140a18dd2173c86d4045808a000e04a8003050253e48158e8503ee3d540ed85db1f8a00f42c48d331a6e52240658f8f0146436c1478e6f0d760a643f88809014203c481340a1a9f240ac2ed8f47037e408481785c1210a3fdc2338a628007025405090271f8a00f400180cb014610ea001c0950142409c78c8fc5046e09c40608f8f052640ac36781eb0006193418f83e3052a40841d283cd0bb20c9c7aa81ad00c217dcaec870f0b750c9e0f5828f0b86179c6eb886310ca1fac3f181c70002419a18fc03d288a0802001d02b0b863f140f59027205e1bd410083e3297a218c43287f50fc63f040019066852709c47c78237007a34cc69b88e120420a4c81786db0402101420b832703b6459c803874d063d0c9e10083e311c20a548104293807a34cc69b829307c6101420b829503b607748038f55226a0c7e0ae8522852b12a45964293807a07440ed81dd012601847aa41d1a88e1f843f587f5000a45647aa8e6f0406481a050cf191f8a00f433080b70b12122c0e8902b03d6028492c80cb1f1e1a4c04d80a3052a39bc81782930dba4e042688d6907c60c7a050c58903a240ac0f5848b0cc202dc11b82711f1e0a5481786dd28fa134473783e308120a4c050831fa042511c8fe8b2d0fc215d493687f5109e089c416864b08890a560e8902b0b8607ac14a83e3081252f481088650fc6511a14ac29503a240ac36281eb09924e1c2339021210a48a4a2341d18dce33a204acd331a6e025413e81d1008e3a1484f85db03b607cc81593f9205e0c7c81386c3205e3d54023948901963e3c96a80a30c9239bc2348a8c863f09f437590db0195074678c81d12056170c78b831f204e367404a827d1a6634dc79f8f39064e107402485d916324d041eb9286864f0fc42c482011902087c36f9021205e17943098865103612a42c641d1812a09f46998d3703a2459218fcf19012a011613e85890dd613349ca80450c9a4fe42eb877d0ed21ac2022c27d063e175c818877d0ada559405180cb008a0c861838eba863f09f46998d370d1e07460be910c812b463c04a41bf8dba4e0204acd9d1f8a0254040416d8636406a04acd9d1f8a3c642c48095205605b41f181bf1fce4f4a0dfc5c303d21fa442580ed082505b678c85c31b3a3f140f484d10dba40bc6409021200a52f443287e3036a045607682370d260edc73740959e323f142e786e7012a08dc627409598a240842e685890dce13441f1848b03d2198405b8f7323fa2cb43f0857524da1fd442780ed105a39bc2228327085240bc7e082331f1d015605c807300aa0254aa5803d205a34cc69b8f19037e076c08a902b03c2401c7aa815d168e01840b1816d2ada0c5475441158b123c6408a902703b600f495c8f8f048a172432388e1204200ec21c81d107c64c7c1d741d191c2408421c803d25723e3c3238201240e1aec3718e6f0cda5334817411583b600f46998d37022a40ac0f090071eaa05745a3806102da024cab684030642148a0dfd02d007a4ae47c782450b92162418f902703a240ac36481bf07c6313457986ef29aa3d546eb886510c2421a0dfd02b204e40b401e92b91f1e191c481820105b61bbc90394d5037e39ba0e8c21515e61aec0e8431f807a4ae47c782450b92191c08a902b063e0f8c204902121e206d481787e91096074a18fc115205600f495c8f8f09a21b9481785e5063e481c0498e6f00c23bd47aa431f807a4ae47c781fd05b63d540658ef515c504563768ce8812b02e402a80731f8a025408a88f5205607947aa900700c22d3a0ebc3af00723aea08ad02d1f8a162408a90270d9a00f4a448f8f236e191c0eb83e3063e) (ReplayFast.packedGroup 6 0x367421e8001000a3dc4737800308b203bc8134029800a40bc0008003086e08dc13e82670d0e38ac7c7898d0c9201cc3dc87b70fca1fd4113915925aa0a9c737901b22ae40ac2e18f4b03b644f48034005800240b40028237005200b47c78245069d00b611b8f49046e40b478c825d16e100a60028237205e40b40008003086e367401680531f1e092c7158047213e40ac2de86bd012a07540144095a13e40ac872845703e6409c7aa808187e24ad2029cd9d2a0238ac203860f000100b678c902d000a09147c7825d00da38aa014cd9d01424082002d02f205a19140008003086e00b481585e50d7a502c43688710fea216c8778005005236740298f5501023e3c96a915905461a7c737809f08ce01748388e2a8103081c4d682610bbe178481890212242578c75d40538082081c6998d3721f201847c791591cde444c98080931a1604fc2a590b2805300148178003086e502c43987bb10e243bc43687eb0002163481080291eaa079c43593fb25aa183c73740298002000c21b81f321f243947c782751c56027c01480be800b40bc0018437281621cc3dd88710fca21b43fa87eb00023c649e98d9d00a63e3c8ac8e6f00e638ac02a8f5503c20012039c033227101560fe805d20e252ac9034053800610dca0588710fca3c649e98d9d10e61eec433886d0fd61af40d780531eaa07846eb920314224fec0da83e31c5600dc7379021014e3aec02e83a502364da2029cf1927a636740008003086e07f48b68d0b008a38ac01980bf013a401c7378315242a3aa2022c265280d00b6816802d2ab6000484f8e2b205e000c21b802900aa082413090fa805b40b48178001000610dc78c802d1b3a0114715803300a601567c7809f017e1edc3fa915929da39bc8ab92d480a73c640018001205e40b40168d9d008a38ac10a928d1cde03ac81386ed082a4ccc04b90070ea2058c1909030808b085478c85c90c8a10dc6998d37008a3e3c0298e6f22b21ff480387ad042e44fc33690270d7610542089333012e1d348a940538b920174903841107c6103c8139021227e00ec40e83ae808b0994a80402d9e321724817802d1c56014c0228f5480a700040ef8f730fc21faca6b93fb055a39bc032901a808b0dcc000402d8b9240bc0008003005a3e3c0228f5525aa015c0ef85e92292071a022c43722ae39bc8319158805b029c0008265045900067e28045204e0204815807300aa014c0168003012a3f14367843708b63a1481081db03ee17041f48f5503ae179c7c786130e0a218c43287eb1036071c00083ae81030454039c05320523c647e28081205607ac022902700a6000c21b807281033c6402990291f8a000c016805300aa011481381791f1e02547e280811eaa077422d9021036a1f8444280b882f3011481380531f8a08cc04a40818bd6396a02ac053005a015411b95192051015602290271f8a40bc3638053005a000c02a8115205602047c78649012a116c742902103b607dc1f485c107fa3d52040c05500a6453c0164055808a409c0298fc5000610dc78c8055205607ac039c0f71c56116c02dd37f2041015678c8045204e3f1421d8045204e3f148178053005a000c21b80551eaa077407b8e2b08b608cc8108f8f165a0f8c0e8405580b600b2022c053000611647158fc5133a014c02282370006116402a8fc4808b014c039802d000611647158455204200d47e28437010240bc022902b02f23e3c04f80bf0f721e9c7658f550532069e9138e6e82f300b4040902f00a6000c22c8e2b051e3f12040c05300e6176c0168041000611647158455204200d47e2843701023e3c1368ef70379020604f8a13017d01ce029800308b23a3478c8e2b08aa408401a802d1f8a10dc040902b00e622e2040c053000611647468e2b08aa408401a802d1f8a10dc20a8eb300e71f9c3dd90ac80b7080c75c40539f8a014c813809500a6409c81681a7205616f47e286cb00e600b4001843700b63b2c7aa81e50bce0a4c07881791cde3e3c135932a80b7078c816902f0c8a014c0d390271f8a40ac365802d00e6000c21b8081281621b442d805b1eaa079490084992671016e02e902f008210dc0fb809326020f8c0e987ef2041014e81681a7205616f47e286cb00e600b4001843700b638ac12b8053205e3b2c7aa81e50bce05e47c7828fa8be2672029d02d000600b403981a700b638ac1478fc504ae40ac36584370c8a1794a05886d0fd61fd442d82951eaa079414d8299000a48040e38e6f1f1e119c02993fc852b010403081f701250a3e0168fc51aee2e5202dd02d205610dc22b805b051e0a4e11b9151236d0a3e2de8fc50d9610dc7658f5503ca179c0bc8f8f03af09ac8a8405ba04240b48158fc51a6234d481781d71eaa016c0f1c23716e5016e14d81e5034a179432283a30b7a1b2c99c940b07da0f9443688710f5a1fac42d859d10ce20047fa81c70d3a1c943b2861105ae0d9402d93c72631075e020902d00c207dc049808f07c64e840e9c5bd281621c480390ef02c6075a0d3c073022b23d40164045882a0112039cfc500e6409c08a809482f3191c1479419223504567e28073204e11f401640b9aac239ba04ac0f71c55020621d902680e740b47e28f1904a2000c21b80731c560a3401980811eaa025481586cb03d622e47b787e70c8a191c3dd902f1f1e)) (q (ReplayFast.packedGroup 6 0xa8e767880b26210a6629c812f28690a5662e84a518d907fe61184a5185906d6492899680cf038403380af0901045608a81fe82db538c2fc806119c2342c19c81b502d90a4e06090a9030e510a147c45909a100be017933684cf124c2548c3284cb3b1c62b8c65091a31ca113c1770ae5087e08582ec840746146e941ffa046365c1f7901c83fb3b5c1ba41f780824462009c01327d9079600682ec81470a04051935483c7371c71084e31c51077e28a816e83af003c0108128800b00142fe41d58ee6014a0e9c5d71df9074634593cc838f097471541b5a4f2395c0ec41a79f0e52ec71141a3808249da0bcd36f0efd05b63af8549012d0576258821e822f2b9c03d8990822b045c80f83f11b29040e08a8102822f0fa41f58d98822b045472a829f1cb1045615582a51e69040e7358f5105423e0a050c0a1204902fe7c18f0f048a405a05cc65b0f3502a672782451cb102867c382451e21026e0698956812b02cca8f407380e60af45ba407395862b9202dc237045d01562a48055009e15247f6804100a901662be8a7280ab49dc9204053877a000a01fc5eb0baa18f201dd3b30cb22ae49f14035830e0aca019c33d26d500a63c19573005100c63988348805b144c2b4879680531e0caeb8324800b142c3ab400382fa15ca000c00100523414002800100521b7c00184371a6634dc78c803103b6401c0198d9d29aa3d540f0902b0b9e18ec897916707c6105c207874d2042148c016803b0b9a0ebc7c788210f7a00d4715824300e500d601e815c80673c6432686df00e2077c78b8b831eaa17ac8ab80a880633c6401480050002000c21b80311b3a00b47c780351c5600cc12180730f721f9483381b50b8640848158215081e44ba01ad4d51eaa3c6413e95611cde00d481585e700aa322c86b40358dbe02e2018c005000200a40189027006a03d471540358dbe09f48dd82e480633c640148003086e115422c90211c5617340168f8f048601cca068f72805b00a4a968000805300140008003086e40b4016902b0b7a00a4715803f00b6076c0298d9d006a409c23286c90bc243944d6946d046e00c47c74035800a00040298d9d29aa3d5401f805b03b6000c816802d205600a471584370dca489c02c8e6f1f1e0274150824b29da1fec3dd90e9006a2e54740405b807e000c0008005205a00b481580291c5616f421b80531b3a535410380411eaa179c02d902708ca1b242f090e5135a08dc7c786471dea19b4737887100ba219c04983e30c25016ea6a8f55040e1b949138e6f00b23e3c323824b1de9016613082e280a7000c0008005205a00b481580291c563214016902b00060004002902d005238ac2039227000900fe016902b000a000478c803f1e2e0784aca403f80060004002902d005a40ac0148e2b0066097421b92030fce1eec05f809d1cde489c81380f51b3a01749a480a0805300fc78c827500523d246ce4029807e3c6413a843700a63d540148059204d00a60148f8f086e115c8108c590542069a02ccd8f10ca206c2c690b12041014e0f98feb1cde03bc42b82e2807f00a47c78647086e091401f8d9d29aa3d540f094d51eaa179c0148f8f048a191c2de8ef51cde01748388479204e1b2433688710fca284401b8ebb242a401a01fc5bd086e4f4c3f387e9103e1eb42c6866d20421b2422b9026805b000400286e3200e084c1cf82e68053196402240058002000c21b902f000a00a468d8d9d005a40ac01f8f5503ce014c71580e71cde3dc496a8c592042115464240538bca367421b845908b6409c81090050d8617047b1858c807f000400280291a36367413b81f31d0a38ac07a805b204d00b60008005133600a6002902f0002000c78c8053005a40ac0148f55007e39bc7b88f8f048638ac22c845b00aa409c810881f0d860fa44348dd6807f3c64016902b00523d540f081a3000a40bc0008003086e01649fd87ed10360154715898d0066392c075902708aa40841d18e670f4a13840818117007e3aea02ac5c3086e116422d9027204200ec1e94029a05e00b481585e51e32170c02980050002000c21b80291f1e090c715845908b6409c81086c300760fa41d78819103e216c43493e90c2639bc02a8f1680533c64014800500023dc473782331c56392c0fe809500b71bac171402d80a63c640148005205e000400184370dd2016c7aa802d1f1e4b541218e2b08b2116c81390210136367405cc21505c5026e2e6803b03be015c1f58ca52791016e2e786e91a6634dc8ab81ff0be239bc44c8f8f048638ac22c902701de367431d94ef168e04fc31c40539e320014001843700a640ac2e1809b1f1e02e47aa81e100b638ac039940d1e95016e21b845908b6016c81340b9800a02e46ce902f0c920004001843703fa401c08a8e2b131a01cc3db87f522b2089c73782a702da332208ac061007a31e205cc003086e4f4c3f387bb103e01cc2c680b881373c6402980290136001205cd02108b638aa04dcf192056170c0008003086e08cc0a98e2b0026002c04d8033017e1ee43f290671e2e028663c900680a73c6401480050002000c374802d00a6076c17140539f1e40bc55a821503fe36747aa92d5255a535c71587ed08b61f8c0da9020805b000400286e91e3200a4016821500a6401a04ac0eb204d014e1cf82e8805b00140008f711cde) (ReplayFast.packedGroup 6 0x1cc407f83c506ea308461d89e7075a04646e54375897e34fc04b837513ca29d460e82a518610dd64e6832782322b746a9413186ba0aec07b80bd0312062c0ce8327026e04c2193c2bb059202f404e8545000e1cc419386bb0cce382c71f82e90ef25232193c2bb017a13cc982832706ea301c69f8bbc86eb151439883c5059202f41ba89d9211e2fa21bac7310916151425f8d3f012e0dd44e78529075a380c6ac86ed00fa1d5c88a899286eb04648478b971aa50c9e15d82c9017a13cc906935b05d23714603811913b10c8606a81130f7e0ace05e892282d318640b442ad86f640da155c2cf24dd0a9603d80d508da2f5a14cd5391ab504c61bd8e32825b07846bc40f7800e03dc0ce89d081ef02740038353031213cc5f880f717a60aac53040f7876e30ba04ec35b033a02745ee809d000e162407b82a481ff48345ed40f7813a160c07b835d162e02f407f9169031605fc0c48de32aa61de43ba8e3f039609148708df881ff038caaa8a7481ef001c2c483fc81d344143e180fe813b02744ed809d000e0d4c1ae82bb05922fdc05e8c172a460e1c40588110f8a03dc07f80e9150d03fe03d936681ef4834acf837518250276003809d0b1203762ad8974813b0d7415d82c90a72001c2c1858906a61f4c1c8880d105a027499e853b1d3e122c0c5817f0312554ca9587030eea0eac5d181cb0c1a438405e8df91bc60914221409d800e0ab4193860c800f0674003405986d64eec78a400786b6001c4e68007213a016421490c1013a03744ba89d3258e0d7c39682d506a60fd494440dd81ba25d204ec059213a001c21489cf13a602744ed40dd93a6490c4ee409d8f5e26ba02cc059000e27641ae82bb0ed203fc214909d098a1a0c0c5846521fa11cc4e7849913a50166003835300b20d7415d809d1cc6276204ec9d9284e276c4ee85350565016684e89ce800f001c02c909d013a4c1425b818906ba13cc07b80dd1e9a2f5207bcb17059a1aec2038c1c81bb29cc21c8a3c813b160c04e842b2966141c0c5817f26064aca04ec059000e0d7458b82cd0d76427404e80dd07822f7403d86071b6a3f6c04b82112021037625886bb01ba13ec21e40dd94f229cc06e8a7a813b42745e8400781ee01641de8189260a122c21b835306ba13cc15d832100f614dc16a93270532203c4088501025a04c441387cd26461f141fb8149074600e427481010c0a046404e83b3119e001a1dec0f703124c1425b848b00b20b5435d909d06a60ef4396835d258e0d7c1c6880b082e0fd45f1441789e62a04203c119080d0ef698284b7213a2fb452f924317c503de07b805906a604842148321153a10e45254321825e0a6603d8537250256d2090c07b0a6e105a07bc0f700b242741a995b5101e21743e6876901fe04845f58be50a724b9a090ca8706422a0207fc583267a14ec0bf81890396112427840f780b20b5484e8a5f01d32fb49758bea80b342740748059184229dc21483bc81eb42d4aa893a480b303a402c9305096e427407a8a691e9a2ffa07aca852b262df202cc58300b203d429d817f031213c4aa984490eea072a07ac0e9213a0d4c609835d05760b241c8880f10ba1f345f4807b217e0a642818cb5154501660748059213a0d4c2cb933d0a1a2fa403d8c1306ba46fc15d835f05920a6409040e9a3de14940c4818b098a4cf402c95a51cc6427407480f7025e03d403d843f186e30c408c870926b23afc6e7855329c903d60978c231836307406a81190e124d6475f8dcf0aa603d4ad840f794e629bc53a8499084503a684e80591cc613140c591ef0a1a56941a9844d08ce01ec07f82b50876004c7f88c6f01d203dc73c4467ab262d7a226c0591cc61314ad2818b213a47bc286933d06a6113403d835d2b9e1a0c15d80e108ca42c49d584732692356c0758d5e889b2a0454381190e1241e41af91be887f035424c8db11cf2004c7f840ff80f60a6460080d509320fd407f4121950a2a8c03d81192499016602c9305096e122c731909d2afe04846108a77077b3d3461a412186a60ef4090405980b2305402c835d17b60aec60982c925d629a202cc37d00b10ab61a982ad05920d7415d4373826e0fb202cc18b213a10fc1b9805918490dce0c584c5213a0d4c60b835d0d060aec33f846506e60b2485893d708e601ec24c8299153d10fe0c5843f089a01661ae84c505761a0c1b9867f08ca0164858849908e511360c5835d098a4cf41a982bb0d060dcc16482ad2a4510fe0c584c5213a0d7434182bb06e64f5c5e840ff8f7e03fa21ecf4d187110ee6d88d5b01ee362a21cc2c30d3211c2214d4b30a1642d425b933d08564274aa8818b2749108e08c8ebe882f12c4ada83c90c0e13fc4074415893e492a02fc53b232a017c048437388c2119487083728827330c68b82fb19b1017e02f8063216d104617284328817127c8c3440785ca3a82202c98701762802201c0bb17e10ff6616860114e10fb65ef83e596aa2bf452843d3a38245e434443cd867e4a6a1decbff022629a21dbcce315290ebe0d5879486eb548c4908c0086e742c46ed434f8a725132193d555154d0c86384811925ed0c7e9398503112d0b5e08c927285671c7416489d50e12225a156c5390e3a4bac44b870914c90aae1b5811922f6157c27c42a981e203dc6a842a781ea36f2152d29512ed))) (q (q (ReplayFast.packedGroup 6 0x50445fa460f95a63bcc603460d937e2b245d98a4f025e4f6223ec4a908f9181660b8a6b13b61d9c5dc41e583ca22ba300d351046a3ba447745fd8a7a44b22f4c5310c1249ec3994423809a108a2e6c2bd05a62e822cdc3d707b6132a2ccc78324ee0a32202c4051431150e2a195328b1b3f246d380f31c6515f66dd8dab09c635922bdca2500562bfa2adc9870056286229ac0c9120234a402582828a5704bc27fc57709fd1436767947a89ff12a49f244fb9ac6214227cc735175113a6a18898114b6291c5568aa902660dbc95088a310ba2014a4292c8898b2e341b68bc4891b443c875848d02dd129e5b58bf70e6a2ee20cad0d3032912865b58ecf182d11d623a8986891b0054876447d89662a4223cc2d3280511d64c18973254225c2238c9752bde29aa236c34705a111a603e9424864701f419143c38a9a1a843968a0724be0f0c3ab4467867e504a226d18f2ae61e0a224c6bd1fa5110e39792be887f1a4c7b08e8c887b15248fc443b80f20b4c9ff443989b226e2219d5f10f0510be35386a31e0510a6214849b13e510a650284ad13dd108e87f9544882f1a04a894411857a3eea190c493064102063618080880f010c9c543b3a1060eca1fec3651c4909962bd90ba83fb07f4132422789be089a193c715064d0fde19f91fa87eb001c25343ed800e51da1f2c45b19010f1600392ae8787185c8c443c19dc213ca1dec65b17990ede00395108767244c21743af800e12821c8c4df26e50e263979260858b0d5416243758a8a4ac21a7c7790cfa19cc38040b99dd60ddc05c4327878613d2152c36b054908be1b5822e863f127461342cda94a539c82142b39c0e4554a68425d9bf2097477242a5871a08be4058d3b21a646ac2a985512a3506fe1b38b02824315d473040fd8a4e537a07bc4af09523062074c70324263012072c23d1f49027670e8fbb04ae404a003c35b033a02742c1876906ba0aec0df80e506ba027400380f702fe062c15d80e905ca1514396858317a60e445ed40e9833a03a44f0897713d2279c4f287090cce067405e84ab1aea277cacf80fd13c503a65e980bd024208bc0718c3d184607fc6218119075a0b34074422f8a86567c2cb848b045e30dc07e8c42845f150c2cb848b2b3e04bc64c80fd24e230c207ec2cd017a035421380fd10621efc2a98806824302f453b8a7914ea12ac333853902321c244178d75084e45c207bc0e506ba0aec04e8007033a5694906807f01ee08bc4f089e913be278c4f280bd0a5612941d68120845f08bc05e82b3063e30dc1528c22863f04bcaff92711e9a30c2159c22f14e629bc53c8a7519d6124c29b8120845f29c460c8f4d184d03961ae82bb013a1da40ce858301ca06fe99e853b11063a7c0bf818b0ef21c4c0e590e10f2a06fcad086e505c906fe1a68aba81cb03941ae82bb013a1da40ce80070b060b2411782b30a8a1cb498292c727364ac4245817f03160d7c0df89d1017a0c7c190832708ea15cc1728c96864f0aec2088a04863f0aec208898285670d7415d8007033a16240c589d1017a0acc16bc0bb13b50ace4c2897f13061c243338e430ef238fa117c0e506ba0aec04e8007033a5694906807f01ee27444e789d5094a02f429483ad13b6274c090c709214503de982818b01ed03961ae82bb013a1da40038353056603942a2872d260a4e6c958817f031606fc5ac877b0e1603dc26586ab26ea08bc17283ae81ef4e6c15d91d10dca06ac07b40e58592039416b8121025e0dd45f28c070f9e3022090c327063e2a940908a8081cb0b24ad280e5069e04bc1ba8be51e9a2fea1bad08f24e22faa1a7d5a501ca299418fd08f150e49c41a78133108a294c40a8389245903965f88a6102322f840728bee85670d7415d809d0ed2001c1a98543241a567c2cb818909160c7c39692c727364ac41af93810ef61c0c1ba82b306421f2c5fd42b3a58e0d7c15d82c9070e203440890a50f8a0acc8ce8a9686eb4b1c1af82bb05922fc43e58a8b0232038452082e501ae391218fc18b031248341ae82bb0592001c2c4835305ae02f41ba80bb063e0464604437586ba0aec1a980070592483416b80bd031606241ba86671c7e4b8c70543759546046418fc2e51b890b5e5f8852d063e04bc16b431f8a5a2a4c3848119063d0c9e542908f154504de108875e82630d3480440ff907e4fc205ccfad017103de36e8fad0f2902760cf809d01ee06741ae817f0312062c15d84f3026204dc4f58c3f017a046407f837b07da372207fc2bb017a02742798c3f13d60ecc62280ff1a7e025c1934137813a0624279835d0576062c0ce80bd18160dd409b837b1b9204644ee4375813a06740c484f306ba0aec60580bd031605fc982800706ea027439882bb017a06742458545000e160c1db8a170cce0e44174935b067a27dca6d875a876f027439882bb059202f42a28007076e0ba49ad833d078a2fb43af807b075a53cc6ac43b7817a04646e243758e624c142a2920d097e34fc1e28bed1332025c6ac87d118f60eb47a68c7082630d7415d809d031606240bf819d01ee001c05e813106ea1aec33383b307ca0dec6e48e2f0ef223e471882ef05fe383a1d9c2bb0d76151400385830e620b941c8c2cd0d7602f42198c97221a476a1bac0bd09e60dd41f2837b1b922f5c08c89cc86eb02f427993050a8a) (ReplayFast.packedGroup 6 0xe04a209129136e4adca57870b0e26385c01082af0a920a5a157c72d0ed24e74597918b20fd00860078021035604a477f429789a2057480741f18ad2158ca289286836f1c443b6928729860eec37886a7099103b60cf80ec832b4a1c90f40ed81da303c07682970fba065416e82d914d6066c1c181b7066a03ec157419581da29ac07682970fba0e0c0db853303e20d7c667879f114e305c3c5869101f612842a98577032a2e2c42691b90b260b0c24586850de50cd607d84ec855f0abc161cba70a1a31a2157c12f0a661ccc426878d0c262b120dbc38301f61552076c1b701da0b640cd82970fba0d6402a8075055e1a149a387830ec61c0c47b833513f64c6429c88a310ba470a157c2af0e3a0b0c52393e715510b0e5b389d70bfa3032157cba527ce320a0dbc531033603b416c82970fba0d6402a82af0d0a47cc9a3878306be1d8c3b681b70e0623dca8981ab05861c7467a93190e82229c2ff91cd142a1bda161c7030a6200ac2ad88df152a4a1c2bb84a920e6073430d920510a2088428187cd26250abe298819b005603b416c82970fba0d6402a8383055e0d7c1e482c319ea1824346843287930a5c3ee802b01da0b6402a8a4d27ce1832161c71d0a621ccc428885d12ea0f248e18a3b0e060b0c34b847114be3ed47dc90f305f2449c0848faa855f03b416c81f186b201541d040ed83e20d6402a841107323eec1578685268e1e0c3b693512a26227422681a301d910460f882970fba015403a9008855f173456041f180560a5c3ee835900aa07c41cc8477055e104434293470f061db4300441194921044511447780562934208857a83e300ac02a91f303e229a4157c2af143507c60cd802b052e1f742ad860d149a07c42bd44758a821fbca4a927727690d5ea4a943f05190a5e14b8477149d0a5e0cf829708ee11d42f48357155e2aac5598a4b0a6611f21abc2970bd211dc0cd835909f20d5c27484d689f311dc14b84750e4217a41c1949f09f21824542942910aa2a8a27cc477052e11d42f484f9293e14e4399847d10a228fc42e87cd25924b943818111023243cc52244f986b22934306853900aa4cbc39982c3144a214416c885d0f9a3ed4a4192e488fb46b43994475852e11dc0cd8985130214c42f48983122211d214bc19f05220e64894878508ee066c1ac89b7256e52bc3818661052e13e45578aab11ba236c525853308fa1ccc0e882c328d6214a27cc0550c1a4b247dd889505864734523907314810a5e33089b712e222b44fd89fd130a22ac4c182c3052e074223bc60f09f2066c02a8477070247cc5db819f16b62f3c60789c9286217f2307c4f900aa11dc1c091f3033e2d9c60693f10fbe22a49508c1088ef13e4894847689f300ac5dc819b09f244a4015863b0c5513e6015838301f61554299876709f117a602a838123e50abe38e85e883e341b4429924710a21fcc259912308760abc0f8460d870618248948ab0840312d496f415d840205722feccf10abe42322ccd0d5018d05760ae8c57094a31922c5c0c5030e4f020a1c0c50285128650484a1109915560cd855b137614344ff447188e2299227ec4a9095e29f214cd5cb01db0a6407680f31b8113e627c8c6c894f440411a417b82f6424c27e44798c3e316a221c4d7291e3ad220cc3a7074a1062043c0870aa9043e08e810e882f152422143bb8e5e15245c2436d94ce2d9c1b68bb486e3198436c436f9a12341c8e4435786ae0dbc1b88a4686af2d24556434396ce034c5334339896211e219ac3bb155901561ab819b082e0b743429347158e1e0c3b688f7066a0ce41a1819f0ea21d4c3a593510dee1bc459781af085e4614a89805509910cd61ab8417268e1a143c188f705ba26dc0cd819f066a299c381858b14d614cc38187630b3229b219ac19f094e303c20b8685268e0d5c3c185fd066a067c1a08715094e26dc7c982dd286230443b1893f12822ed4943861b0de22d9c34894e127e1129e1ab84170d0a1e0c2fe8335268e23dc30685330056129a306c19b0c0b00ac4ed45fd86ae105c9a386850f061db416e86008b331c743a286fb112a1a448e68a150de5162e4c28cb312f514ae2bb920489db14ac2bd44478aee15d45f84417833613b419c8343033e166431c84ed068616640cf8339088e066c1ab84170e263b1427987ef21263ffa212c67920fe477c2124417882e3e4c6028c1115aa275c5da84d7106601e4097852d0e520be49558150882f162c20b87670c19105e56d84171775162e47189bf13a223044ee44ed888e066c2c58341066a13b40cf860514d629a45338a6112ea293c96d906b0bfa297a302c60f0c0a562a307c02b2b1513b61ab80c90d1a51fc192878309da4dba2c5c19f0c1e299c22385990c1e066c50d838314d6162c304d4111521162e25986090b1625ec4c385771d61183e0cf8599088e066c307452b943214ac636460f8706562c3088adb13162b64567871d025e1c7c3238fb7159a1c0c08890f32bde183a308c611182618644ed46118c2217a4281871d0c2627722ccc19f06ae0324346839f28fe11ac2cc856d0d7118e650d863912e9191e29886110e8a45f4399441793ba49d45fc41b78b4206dc20b463b8a66129a31cca67149e49d4530462b93b600ac4ba4619825e184e2998079223e41b22c5d06d0bd22144281858a8c23)) (q (ReplayFast.packedGroup 6 0x1bc4689812519cd0476055813f0a82136408e90b30bee07342f884751a3a484c3bc86f120010476055813f0e760cc41c994cf01561cec09f85ab065e042490887750a8213c426c85a900a25624a28810d278211441ae84d929d2422415988b681571cec2d585a900a204fc2a084d9015653a40b181eb065e07b4ac494510a4622dc1ef92cb0b5e16b42a084d928ce39741f293b509e21dcc08e91f683db04fc26c854103d6426c2c18cd32a162ad445b861b0c422cc42678d4083d71cec85981cd191a07fa0b1c0ab29d21cec09f854109b20cdc19d8163216617c418d8b4d19b60dbc6938d3903d62ad20b1c33b067e02aca74854103da07bc0fe8271190e2be40b1840f09e109c605594e9067607fc0f641fda9d207f40ffd50b156907f66438af91dde1a0c31f41ed867602aca74873b0b5e16b4028813f0a821364a28852307be07b40fe883b156a21dc0b190f683fb07b4055833f067613642a0813f2b12514439d85230bea53a47b086f11cba2adc55a8f2b1fb607747ad41ed80a213642a0813f2b121cec29183df242616bc2d6877303da0f94052923109e107b602880ab067613642a0813f28a21cec29183df29d216bc2d690f702c621dc7468ab4815707b405581ef8ac61dfa0f6c05109b2150409f95890e76148c1ef81e98b5e16b409191cb215224020d9c1b31f9e3f5c35f8fd8836706cc36486c31fb906ce2248fd082db4b4436386cd20b502ce36286cf20a902ae2a084d9027e1cec028868d015611d4140833b039a02cc197816d2b12514447e93c082db1594887818e815702ac346868500a204fc2a084d902da56248e5416d84e208dc2f18ce71a2633eca638d4b0c9204942f88cef03ba3bd4a648cba824b352c28b936d1a8a07ac55f40ab8d1a0a0c05580b38d1a04fc2a084d924224ed421195890ac61df2055c0510ee602ac2b28123031d02ae2a084d9027e426c059873b0b5e16b4ac485230ae64f041ef80b12461014609f854109b204944898051287e52541b681e903de02ac84d816d28e2165c00081fd036505b6055813f09b215041ac873b0a4617d40f7816d024a0c9c19b833b03d213cc028950f05ce1a1437741b39e4e0c0475f40ab83de13642a0813f0016003c0088913287e5254092832724221c3c1b681e9052a0d6400485bb250e41fc2b9828b0cb206cc05584848367003c09292110e1e00440f4854106da41fc1ab813f02da0cec19b82e709b21504004805107c234bc0068125242207a400783270e1e00442dd949506da50fc83f828b21d6196432181ef036604fc0b6833706760d64489823709e6543c8ca86bb076e07fc0f68ade83ff07fc6d6904f1e462c0482841ff9b6207fc7438f1105ee3be20ffc5c327a61fa43d6866b1ff60bd481241ef83d20db409292110e1e0c9c008800f032a13642a0813f287e52541b681e900a2244c00581fe836713642a0813f001e00440b6943f292a0494193833706764844387835906da07a41a584f300a2543c8ca8913001607bc0d9819503ff426c26586850b5208d414541b3836636c20f7c13f02da0cdc09284f300a2244c19a81ff033a07bc5ec433589b2150409f800f00225254092832706da13cc028816d06760d64a878337232a07b439c940123920b9c43b4295866a16ec83f865d051507b609284f300a2244c0ce958b03de07b414a41ef805613f20f6cb6b211629aa0f4c36d024a0c9c279805109b204fc2a0816d06760d64a8792110e1e0cdca4a919512262f248668381162e2ad419d83371e2e0b8443b831b03d207b40f78d6105ee360a0f7c38503d635b20f6d26b070a36820f4c1ed03de07a474e82f71f5d07be77683851e3507b60f781ed1cfa0bdc773438186da1504a1f813f02da0cec19b949500160b84a15436d86ba049490887790eea001c19384f300a2136409f854102da0cec1ac950f0e1e0cdc4898011001e002c0bf81cb066a16ec32b843109921bbc0fe82e9058e3f521acc12524221504a4a800d21d6331a19ac5a9213610d216ecd2119cd0b661248e4c858708ec6e184e31be10abe12982471d22138c7b3429984b2091c77241b7848e3d920b6c54102d905ee1258f6c82db04948cf414184ee00a2076ce1723ea0bba04dc72f23c9019e064868d28fe5244480936f0f061dac6b4916280ab509c1fa402180420b741cc82911b0e0b640cd80ed033e0d6402a817b0e623b340db870b0e2205040ca816d0bee17ec1dd82c309a205746d88067013506de3ac926723e2269c21e417b80420e64148819b01da067c1ac805502f61c4c70b8703201252841b694550222512495d8d6f01b62a9c5cf80d31cd105ee3c1827702f5026e4c4809b1cf10086076835900aa0e840108731029e066c0cf82990a1e3f0c157870b0e9e0cd4342934711ee1bdc0db802317860bcca50433581da0a642a4835900aa067c14b82c381921a34a3f846b099e4472157c0ed053215241ac8055033e1e0c342868d052d0a66076835900aa0e8401091f105321a14a308b39268e4d443b681af046a007c781429981da0d6402a83a1004247c438590cf0fba053c0cd8d8705320d7c1ac8055055e110a14cc18728924aec78580db032a0a641dd8479012d0abe01087dd1b0e03b48f8870b219e067c1ac805503620424866819512020eec14b4021833603b40cf835900aa) (q (ReplayFast.packedGroup 6 0x4c1446c848b01a60d9c2cc428987d23682047c54501fa01fc0088019011e024425d8635083109fe08c814884f70324570427982322da2138c21b01fa0682131c4b31fa908b612d8ef084470fcc48784890dba1b94010811f002216948818794843700840088023003e00641ad95050436088c116823180420d6c08f918f087d08b6010811f0f0652d472e42238042086c79f822308b20fca111c22306b652bc0c24223874a01fc010821b1e7e505c171421b86b60e947628021023e03f400885b70046007c2d28bc305e6440ca15839f2ae1061616f8d8681fb066c07e807f0b0a46841d485b3074e007c2d680191212036c1f9823506ee1224963892d0d621b9436e818503da0adc101c35d023d08062d9801f046206fa0f7c54d22b60c320f6c8790512047a087c10f236e3db41248fde83b3111c2c841858b5a00640ec89090b66007c11a92931eca3cf41508e5e81fb03f40c281dd80fe503c6c3418583ba06120f5c909121a008415c811e83bb03f41f9807f0032007c06d90a1074e4c942a694b3051e03241f382e4830b03f41f9807f0032007c06d90a1074e4c942a694b3051e0ea424483a700fe4c942c2801109b6007c2d685a5019208b408f91031cba06143b492ee81fb004400f80cb004242e407e81dd07e503f603f854d074a007c00880cb1b0e335c0ce829d004216dc2c291a100460bc42d6801903b224241a3863105b6086c110827f01fa057c15f822281fb2564464891d12a603f439a41dd80fe15341d2801f0022032c6c38cd7033a00842d680190b0a46840ec80231cf600640088093091601fc1d483a7003e036c24486910dca1b8443b88e511d622ec476862511d1071622c8596837f0a2c871811e82c7058c51d8b6d06d62d720b1c16306ce32220b1ca6d06d2297208fc1c503de058c0df8b1f0aea07b40e28353023e2c9c0f58b25258e0d7c0ee91dc83d7058c0158a2a837f07ac0df811f1d5e2c9c5878203145507b60b18527163e14c40f681be83d706fc0b181eb0a4e14c458f81ed9d5e2c920f5c163038a0d4ca118a2a837f07141a981eb162e267c0df8a2b02c6247c44941bf82c6267c29981c503d62c5c1a9826320ea163c2c98b1f0aa615dc24581ed0b0e1ce46c88201037e45ea0f6c163133e14cc2c7857720ea2c7c2c9811f167a1ccc0f64263823e2c9c0f58b17038a0d4c42c88151c920e2a0f5c35b038b28ac0e281ea84072c9439c81630fba2c5c1018b2325b2460c58e86910a39080e0b181bf1ed507161388203038a098c4b7944f1079098e51582710406098c0b18279163e2c3c478836303d20f0c59142798246484c2a68e9f1c2e3aa2138cb17033607144cf420384c60714101833f133d080e2c3939b295e074c326899f045246842a6809b0405080645e88bf145e0f6451641c5838a080458b87dd04c7047c59341ed9b2212745a88b3703da2d0a10cc713255d080651582190402213486988fe843306fc51541dd87060772100c8f311e2047c593816320ea41b4a458b1e838b058c2c481c503ff051c0d041a5834a06a418541fd82664b020e2c1c5161e058c27381630a662c6c39a8b02838b051c1c1839d038a047c0b18a39145228dc099872d0e3e28b489b8ab509fe184c51795f3146907160b1802b1452527c516853d285244aca4e8a2e829f08bc10c411f9456058c0158b25038a2c7c0b185890a7e13cc75787131d3e047c0c481a1029e0bb47ff41ef86b62c5a0f6c6830401077682b8b02838b07b40b185270aea163c42c8815038a2c5c0ee8a2683db058c29385750b1e499442641eb82c600ac59241e98a4e15d4794858e83bb0da482b838e839f149ca0441c589c20e0c97841659ffe1394754416385762c82092c49d0a66283c96e411da83e44ec89940b3856a02cc0b6410fa36e08ec12a8fa4819f03245c440b5a31a02d479682491dc902d6120825b1f4902ae0cd80b507ae13642a0813f2b121cec2d785ad0b5616a408780cf0766484c055810902ca533c19640ab821e02d426c8541027e56240558829023a1a14170411d8ac64c5c3bf410f89b2150409f80b52b12158c05585a9021e04743be827b09dd047608780b501561de426c8541027e56242b28123031e4f7413e9394821f13642a0813f016a56242b180ab0efe0d74091882905d102d62d58051016a043c08e82f3002a07a208ec0ab03360474170410f8336047498b80aa816b066c08e80ab0a82136409f909b0e7616bc2d68051024a466c19985610aca073c070810f05c200940b1827904c602d20b1c11d0156066c09f873b024a0ccc17081cf00a207a2092c19b023a02ac09f873b0b5e16b42d4859f05ce0df43688700823b02ac09f833b24460e64028811d024a020c1ae81e8824b0cec09f9330823b02ac172833b0e7604fc0e692230b5a047490886d106f9047639d85ab02120cba055d213027e13642a0873b024a148c2fa90b328a2562408e833b08ea02ac003909b0ef21bc40b18ef11fc23d0c7ed8fdf03c21af457d8af715da12542678fd482c704fc26c85410e76049429185f50156047419b94510ef20cec378835d058d049608e833b08ea02ac2f1830924261de409281630bd635246898ce719de352c2e486c10c8a094414d81dd0cd650bc0e241639a92344c6738cef1a8a16f4128923302ce324a092c5f70be2) (ReplayFast.packedGroup 6 0x1c2c0ca435d8ed61dcc1ce404da67a14ec00384f30e263b146fb83a502961e0c026876d08aa4f3c1ae84ee874f065408f43a5800e35a438a951c8743001c3898ec51ad251a21cec68b06b90d86401836528b103fe1b080fe872b0d9c15f8394819f033c08f4395a42e41d211cccf9072a08ec11c8cd4872b340c1208ccc85870814161439387020bdc74882471b890e1617b8dc2858708dc76d800b008e0b0c5884381870237ec11d8de88703094c1238f5e86df36746c082471ab50b0e0a98f00855f0d6c010943683c737d41578e9b03c608f474984e31f090abe15782c31c11050e447865b0ef50046008814283e300440f8436d8022205a0cac01103290d76008842486b300442364357802210ba1a7c011069d0a4e008829286970044aa041d18022074219dc01129850b4600882d0866f00441e043358022477a199c01123610cc60089374865f004493f41278022049a193c01128010c6e00893428617004492942f18022457a176c0112ae90ba6008944a85cb00445a042e380224d5a15dc0110c590ae600892a4856f00449e842a1802247aa14dc011250d0a5600892a68237004408d428f80224612145c01124350a1600890f684f7004485442638022420212ec01120fd093600885ba804b00440124229a3fe2c4c122825c844743740df421d8f66307c61984971881086e2a6875c8403390c71a84e31b9d07ae67c8d11047a32aa0eecf310486390a0ecd0c32195075e2c284cd030635020e3c1c71e32378c12f8f2c838f075c0e3902c83af096c12c8e3e83a73ec4708823d1ee906f66e68e94835f340464e41ad99ba337c2b94183835a060c249849d18c906b624f84ab0966317a0c1cc73095231820a5c0070ef903f67c090130496387200fc685023d003e08180fd001e007c4a440fd8296003c0a380fd03ae060c0e7893a830706ac0d88ea906a606bc468835d023253f408f8e9704723a2a0b2c9b7023d052e461800f029603f40b2414b801e052c0b2c02b1291052e0d581b1116624ec114852720ea245c4279423214a0d4c0b240fd835606c438984f303123ffa047cf130e65007e01588c2803b13cc10c8183011d003e49f801d078a001ca57819d0b72169c46181d30e2e4cf4459800f0dd6250c4a487cf017624bc84e8932801f001c00f81ab001e06b400b814b037a03f422c952b06a24ba4203821c83a7230c00e83c50e06001c0ce92c704320d7c45987cb12750616a48811e8207007c495401d803e061449f81d30039036e37581be803b001c1be890b118e06bc0d5801d035a06c400b80db01a6040c72882f51cc90616461894f03a624fc0038185056a07640d581b1071e032c0888ea883b324fc0ce88b283a7253c00f892b06d2241a0c2c185127d06f60c4818702950616003814b030e001c0d581b11d5103f600380fc829706bc0d58f0b28ce047a0a2c2851cba047a07ec1af035606c4ab88187049a3c2c08f401f86b603f40d781ab028a0e5400f41458042047c0d781ab0d2503f607e8145033e24fa0a2c14b0042047c0d781ab1f1e051405a414b835e06c4010811f0356003c00e814b030a1a0ca2289331baa02f417a8dd0830b008408f81af035602d20a5c021023e06ac0d682490482051478e8d731da10516010811f0356003c00e8683288a24cca1584a90dd6377207ec2910042047c07e8145047609040d591d2828b250c4a785b5035e06ac2d781b10d62241c34b8ee305ea3dda07ec1af12860a444a785b50b5e1ac448380fd0d2e3e2a07ec943129e16d40d685af0d62241c34b9019053e3d4a065c80f0f9a202c8d590d32522466492e408f8b0e1da426c82190e261f5c969910d06ba13ba03fd4ad21ce011c0f64023a21e442c084401f8042047c786900704823e0200cc0110f06074c2a285ec80230044011801f003201fc010835b2a0a032c2d2801100fe0084881835b023e0a441cc843e80ff03f403f914d011d03f64a0807f011e03f485e819f255101fe04780fd00fe250485e89350176231203fc383011e03f403f83a502961c0c0c281bd126245cc088934f0aee24d4a0b8145096a251417282d504c506f60478d9109f61c7a0c2c0fd074a0a7445a414b81fa0e9414e88b501fa0e9427a8111080224c46c8807b250503f603f80fd029612fc1f9414b83d6361a07ec8c503d6254407e892d00fe0e940c2814b282e05144a2811f059625040c9c36b045e0e3a0a5c14b0445061624583f2829703f4496893d03b2469442686910326052a07ec1eb0022008c00f801900420d6ca8280cb83ba008400885b3003e1694065818501fa1a3a0c2c021002216940f68201030a06f20f5c76900fe161426d83a90ae607ac1d280110046007c00c821b282e11ac08f950505ca01fc2c283a909b605fc0018b108437086c047c08f1299086e462821b0056088a138c35f0f321ce49494223811e23544b5421b811e222c1e241eb811e25a207ec07f07520e9c111408f81fa086c0d09363011d064e0668f8c828b1a3413d408f811e03f445a408f81fa01fc1d283a900460e9c00c8271000e1514047945d0516361c3968b09260a52cc0958145091607ac48784890d220f14a5792c70ed21c0c330835f063a2d649ce81710bfe1b4c43f90d30326232c4668ced11a50a2e1d2807f04e2023ca2e896100f6086c4ae890903d6))))) (q (q (q (ReplayFast.packedGroup 6 0x339417e8d4c82430dcc1bd90471e3e0bf47fc40ffa08e3c7c1838ebc81d33c9c82c83071d7d0166003821d00b203a46068a85092a2a6a074c00701fe03a424b8a8281ff12b424d8a7e81d3001c54c80591865032e3bc818b0451023e19f813f0859016607f805901d2023c0158bb8811f03fc074808f00b2032c00783531d5e4b1c1e18bb306be04845db40e981d2023c0658383237a0e22074c0590056080c047876902fe062c2c380cb16d60e5460484d9242613d421980b98ef208a2047c20300b20d4c16482a50172016406580ff1776305c7578c0b0a4e0cfc2a6813f001e0d4c047811f08ce51841508bed091a12bc1fb835f280902e602c80cb001e0d4c298814f0406023c993811f1026473483a90731b22302c5fc83b317d90166065800706a6080c16480b9182203a402c8c0e81d302e400380cb01fe2ed409f8383001e153419f80e908ce5184150848d032903a607f8007176a032c1c183888173001c0c581890196080c07f8bb5027e0e0c0748c0f237a153419f9279230255dc0b780b911ea5482074c0ff000e2ed439c876902fe080c39f80e9181a50e4ac5880b25ae0b241c18691246e2ff44dc95771a2103a607f8007176a1ce43b4820305920d4c96c95a12af60d0c5fe8691070e549c405855d21a64954493819680b30164074832a8197049c003813113ae55ec0038c0d040650e440787cd14423014165812f06a645ec0b881cb1822227c0659263181d072e0978c0d0b0e1da400e81cb2b1610ac5fe83d316cd04c6093835302620c4410189d905960e34409822f239a277483a89d5003a1812098c35f02624b1c1b3802b16d504c61b5812706a630544ee82030a6604bc0e782cb181649cc088802b09e6305a093c13104e20a541b589dd039e302c093802b182d0a56138813106a60c4410189dd045e1f541c6427182620e0c00383531822275cac292190716303c065812702323012098c33307061da414a91bf04e21ce4098429581fe001c1af8295176a0c444df429586be1da4007800706a656841a78703052a0ae43e591b313ad0d3e1af8333000e573cac583110c090cce1c1800f0e5a1da48df939b0d421dec440834f0db60c4c3ac431186a614cc09794208573001c1a98c0513aa2d94299812f06ce508207fc20306120d4c15c831105920ccc07f83830f222daa199c33305720d8c1648dd91016434caf080cd102647341a98ff30aa608bc1848e6101fe36fc44d8c03023e0e0c5c094a3097a4284170837f171a12a47e343338706001c0d042b989c6001c608857706c60c241c1800f0ed24b1c0bf818b086a220415c80b906661dec2ef8dda886b0d8c0038353086a37646078b67101e02ec884885d17e614fc21c8bfc8aef0c241c183768a7f001c3908cb51809138e39495be885b15340e9c18902dd049e101800f0a7e138c38984f3024e050c920818d0e560cbc11441b3a94e25540738e0482db3d7c0e9824b1bf502ce0d980b30d9605b2171c5a9085a0b8a2adcfbd1c3e08f47c145559c26373c17f8e4289a73a847d982ff1fc5111e7cd8e3504863c82162c3ab2322134a14bc0c9073a4aca08fc19b033a047c6068c13005629a208fcc0d0a9a003c08f8297230204fc19f92790e161c440f8838909e20b141aa8bda871349e419f813f230215341018779031606240b788f52aee0b32162cd331a6e1dfc1c48262852f3abc5db8c07182a149c2ba82c4823f303408f8297176e3abc223855518290a5e007854d230204fc19f92790e2207c43bf8203031606240b788f5052e235c166411f981a3abc223811f182a46045db8555980e149c162d3eb14d1047e60a8bf50ef255fc3818c0d17b63abc223800f180e29a429390a7045e2fa49f58bb7023e4d6c1628ad68a6b424c8879180832b0df41fb411f832a047a1aec35d023d08de11b9406828708dc0a14223846e088a03fc23700fd145e11b95168a1f563c08f40118022047a281c601023d0db61b6811e89ff162c08f41418282047a033c067023d13f629a811e8043008408f40b9846e02e221fc237087d0a4e149811e89f708dc68744f9a12a047a27ac23729d10d2e1a5811e875f0ebc08f41d183a2047a278d47f023d13be11b8eda89db08dc7b044e9846e3b62273c2372969070611b81c089cb08dc79d44e3846e3a7a26dc23721110ef611b83bc89af08dc96642c7846e0b1a0a9c23702a5134611b95e2897308dc87d44a1846e50da24ec23720d1122611b916488fb08dc9c04477846e4fe2238cf59023d11b611b924888d708dc8884459846e2d2a228c2370cb5113625c811e889308dc79c4443846e518a21ece71023d0fb61f6811e886b08dc5864433846e46d2217c2372961109611b888e884708dca9d4419958e047a208c2371f59103e480811e880f08dc86e4401846e52b21fac23728c90fce11b931a87cf08dc87043e5846e437a1f0c23721b10f7e11b86ae84bb097408f43d98cf6047a1e4c679023d0a06140811e84ef09dc08f43c1846e440a139c273023d09ae135811e84eb09d408f427d84fa047a064c0c9023d0316062811e84db09b408f426184c2047a115c22b023d0306060811e837708dc0dd42e1846e0b8216dc2db023d0ede343811e851b0a3408f4287850e047a1d4c681023d0a0e141811e873b1a3408f4195867e49e48c083bb0ba2) (ReplayFast.packedGroup 6 0x1da4350877c837b08e48c781bc8543007c16d86310de1065e213848f06ce036415081970c4e140442142aba5ea0e3a154c4f318090a4e097836b071e48ac405880f0abe46ac3e6934d0f1109c63b88270850f168417140058e5e0012117c0c909fd08962588468843b126419141fd858600820d8c52d03f9033e10180ce812319cc048416d85fa13920b4c00f0535028e02380a282a31e54143414ba8ce0a0a09cc1b10dfa0932096c27b0ae504163b4923d0d420c2c9cc872d0eae1b6c3c1925f06b60c4c1e1822e8133031414940918e260cda03ec0d900cb4c2c063405f8a8a001c0a58783248200d63b5832e802f01f49068a5f00fa06744ba807d00ca48340ce8055000e160c03d8099006a51cc00b83ed0efe0b2494f8d3d1b563f3426b83f31a36111a00bd20d000e0154032807b013200d4a39807d033a15c43b5805f002e4a7c6d54017803e004c04883f302a6005c0318b11065e1b7c082405f8eda1dac2b8856d0ad2001ca39807b033a160c3c1929f1b56024400a801700c6017402f859522ba1cec12685df261e43ac754405fa096120c24c84a5151500d6906819d00aa001c27084d91bee00d41d29469001e044c39d861b00be36746da8d5b025a1dccac08db7257a097c6d582db0ce2362a096c0071b3a01542c183ed0efe135c1a74113865e0a6c3bf409980ca01f404c8113033a1e141c1834d06e65562089d20d00aa1514a3083a114aa423c52c409980f614dc1b2813310de054416487c923ce0fb203ec07d00ca483404c8113025a1514a308bad1e9a2ec2096c11301320dac9068055000e04b416492eb18020c845fb412d803e1e0c381922f18022fdc7ca8bea822702649068055000e162425f935f2b8a51cc089811797d602ec5f0411380f6044c5fb93531811044e097836b0cca45ba04cc07d00ca48340ce809900aa16243018d3f13810266906819d00aa026408983a528d21c0c08b82a913fd045e2c480bb022d044e04c920d033a0154003858928e6044c2018a0c822701540ce81132b5e2742089c055033a27442cb848b0b1202ec1d682ea813301f41b58065241a06743c2838300aa001c2a294610742270ca3989c7075a0ab203ec07d0a4a165c25f830906d648340ce87850706015404c83a1069a556204cc4f702720dac04c81130a522fc4a988a02822727b4a9889ee813318dc2968be480fb211c420919302721ca41b5920d033a015403e811326be0e8404c813900aa273c1e889f9140605a45b44113a41a067402a85890226045c05d95b31365045e0ce89da822718dc90c8bea8133026476482f72a9101f603e85590aae1d1a03ec57f0e5214144234065825a045c0ce920d012e0154003858900ca26444c780bb132e0e844ca947328b636aa032c2cf025a0dac08b920d033a01542c4806500fa180c9af930513de122c089923880cb0b3c096836b022e067490680971b4e362c0328d5f01a6035411289b4825b045c0ce920d012e01544b68a1d12f2255c1558db10dca12fc6dc897d0d3625c208bc11714360674906811712ae05b4188809700aa08740968a7d092636c43728db90d3628fa096c19d241a045c4ab80971b2608740b68311093236c42ca86ed0dd636d40ce920d012e32441c180070b060d240148839025a35c208bc36b02da0c4406a80c721a6202c575836b02da0c4406a80c70fb21f34906819d00aa001c2c481171e9a239c4588a2115d1045e06a836b022e425c5778f9515e905b60ce920d012e01542c484bf26be165c292834306d604bc1a981171b6205b40788f7e82db1e14975816d094a2bd21a9c36b241a01e410e908b1b4e0194112434f9b02001c2c1836f04824ef40238d7086870674906895726be0674906809707060d446c94311833a483404b878507060c44521895706d20df46d34311a41a0c4415a812f06d6422c3208b7a862306749068097043a2b42175d04b097e0384a438e76851b20ec14642a9a45e2742112c4bf033a4d7c02a8007267a165c28584830ada0fb493e877f0e0619841128b8b245e26ca112d2e116fe2e7405e9514843b0b3c03c8d8a837b33e40de823b049234320decd03047e34b20dac1ed085e519a037c06f004906ce06483b708c903ae1f38407138902760d98db1013a03aa01dc03b015a01ac0da856d07d906d625f803b015a4fdc9d9803a81d703ac6ae403b897e56942cb80e50a161a9c01d41b383660872048d32d0946024208bc957022e02ec0da416d95e2287c57792eb131d041630d936c81cb5074243409d8552529c6d840578886002c1f2806b0ef2139c0728e0b02da05ec3bc939f09ce382c7cc83a3035211ac04e820d03ea110c020802707ea06f47b48d891e823f5c082809f07de015c2f385c106221ea438d82eb10d6089442440e58666095c07243339bf208fc71f409d89ce1de404e432b993633fc68f41df8a0e077a154d4a705510c4623581db088601049cf84e71c1636247e58f411fae015c96785c107de1c6a17ec20b27250b2e5ee8bd90056297215cc73104350a9e1f38460854b102c3df90d324aa2592150d0d3109a1f6c41b929709ee1d2214ad5d7034605ba138c5870caa4e62117c3490c620d32075c0f101d635520d9c0ef036508764aa80f9054d072e1ee827a832b3cac760830720c104c67728e97060e3ea2093d0c31a32)) (q (ReplayFast.packedGroup 6 0x12e2148c31503ea0cda145c57306060c1c66241bd837a04da0f3c8190bce079c3f594ca85071de4166426b8e2a1c3c055824c84b7153412d42638f060d743be425b868e11e200cc545000e11e400c870b074d09666d288911b4507760ee8fa884a71934145424ba95e19341474243840613e211dd10d228a014a0f0ce3d1bc607846f241f99e4e096471c41eb8e6215143af41e39a66339412d8d4683b312a408087c510a641ca0e9c52103a503de07b950c80631d5c0188758838b076426d41bd8aaa092c8328ffd05fe3b0a09bcf791d2e0bfc7d441059e5e3e9c1218e40805b067c2a2802d078a003c082872d000e1da41ba92c7273655dc38583a705ce026c19e8376825307ac0948cbf06023342094c2f705ea32f204ac215026d01ce47a89a90ebd00b6016807280ff07e44504073800e52ba016c19f078a003c082872d0a8a001c2c3893700fe165c04a802d050207142658769009a4b1c9cd870b074e478407090af2316026c2cd841f007a059c00184df018200949b88349062604a403982d50c5e06f2094cd0319fa0bd466640958a8a1cb449b83c5001e1c2c198402d805a001c03f812905060e7432985870ed20252094c5450e5a0f14007800702521d7c0f1876f0ee20b94aeb958083c704a42a2872d0ebe04149cc918b189504a600382190a8a165c1e2807f001e041400389a90ea213e49cd870b04ba4e3c26585f5083d00b603f85450e5a24dc1e2800f020a001c26e802d0b2e0adc0f1812909f2132a0f1c02d0c9a01fc00382830ad61364003819d2b3a08d203fc5450e5a24dc1e2800f020a001c2c3939b0e1611f413181c5013617d4212807f02960cf41a384ef001200340f18cf28463109c06c849126b907e6a2d8b96820b1514007810483d7345466a82fb198106f665b8cb105ea32ba048c091264106de375957680df01bc0db939f040506de0db806f09b24e3c2b484f082531364037938f0982130c25a840908ae06f4381804f0bc206ac26e84df0a0e1fbc38b831b03d60444094811f0d6a038411881f9195108c618b8d6f171d07e664780e7197107ae037939f09b24e3c2b5840e837b01bc02784d9271e15a42888507135221f421084550efd06de9cf806e817f0304012406f80de06dc05f804103f224a417e832a817f141c288841f0baa106c0de81b700de02fc0fc83c109723d14319832b0f0e07aa0fcc06f0ad606f4101818e837b06ac2b484dd09b21444283804b1892107c75585d50c6a0f0438b818906961e020dbc4d909be06dc025812902be06dc02585110a0e107c1048eaa836f144428381b7083e106c376846d0412008417341b780de15ac90e818e80df1444283806f213e09d49c6841e80df02fc03781b7004101be8c78047035615a42b384dd0a22141c0de841f08363aac2ea82bb03f21164135865f244e030403741bd817e141c47a81b70356011c26f851301820094042937110460d4469141b79796062c0de40bf8356137c28381b70462011c9d184590baa4dc405f4231836e06ac2b384dd0a22141c23189290802010420f86770575078e67c81e3193e08ec64b41e3848e08f468141b7835615ac2b380c908c6080c13683d904ee103c025856b081e137426c84df0a22141c27e8129057641ea0dac021084a530205ec0bd084a008205ec23106b606dc0a580bd00420fd40f18291070206d41c28021052206dc05e823106b6052c1fa81e304a60e4a148c1b506b63e3a0dac35b046200840da8a57036a0d6c0db8231029602f401083f503c60e4c6ff41e387ca00820dac35b004206dc123823d1f8902f601081b704620d6c0da8231036e0d6c010814b093a4e3c0f18bf1017a008403f8341070506de1ad829904620e641cf802105220abc327864d036e1df416f83e503e60ca46fc8e3328aa28cc1c642dfa9820082157c231055e00820dbc021046206da14cc23100420a643be876d055f530401085db055e0b7c744429980020e241578298871300841cc823100020e7c1c483e529810e262eb847725da091ca6081f306523df4a2a80bd098a2a520dbc2af2981030e06181b68647156c0618e0086073394673857283fb07f4157423186060e7c1184303a31e0c8c1ad830286470d6c191823300421dcc0de8389277a011c3494389a31e332a191c77306b600840be83a109da463c1c483230ae60e2c69943a18042061c1ad82df055e00041d983cf00360e821d9c2df055e061c00683a1a1d63a8a1c5ccf904823392191c5850aca15842c181831eae34ac0d6824119ed030e129823b1bdd02fe0618024815302fc054945507150b666d98d99049235fa037c5150a22137c03740bf864602fa054ce530152096c16c40a181420e84124825b1dbd0e867cf82411e490b6616c8e52872b38dc1238f9e871b400c1238e1a87171f0454f80d714990e26328927d0bae3a221c3c0070621036e06d814a870737ac6fe823b1c290dbe284859686a7092471f4299853200821a7c3e708a245840354343803600341e74337a74206ec006914686170c2c3494323864609241208f1c86473b7412d8f908643054c005854e862311443bf407f80fe052a092c69b02490c2e087918f16210b0e2d482c285d70cfc16840358efa00d43c142e386ca0e3c405881323564734a2b91a685a315341688b390b420b0e2d88112855b) (q (ReplayFast.packedGroup 6 0x40a2000c007000103a60038d9b1b2e355c322925681b7046ca9e40cb800e52ba061c0070026025c16d820707e601ac0df40b9833a2762054c0072059029611c80028147029433b80bd0792194c339817d1eae443405180a88163001c67282411a6502a600380a88147144432680a300de3c1a052c187231e0292053c17d06dd029600380b1014e193c3268651014a160c0be8129047502c600380a70b0619dc05e83c90ca619cc2d890cd221a02a6abb8238814f19dc32883c90c9a19cc2d080a7276e11640be8183000e1944329864f035a02a4a81910c8153001c44340a7a31e19dc33983c90ca6057404a40a5890a12040be847a812b001c793902704823e82047c007021d020600390991cfd015e0038057004e029c1ef83e703c6000c003950880b3001c3c14057800e06fc2288037800e1e02018c56b069d00be00381c6804f001c05a401b80363e9412f8df88037091c1a9400786b6080c0038027005e006c0658007004e00bc0c58112805f006c0178889040a177c02c402f8316006c02b8fe31f5208f472140278406006c7c08007202a1de480980fd048a139c7864007800e080c0138189296e00bc7dd823d047e52a2017c02f0036062c07e402fa96e11b49cf8703006210040f98d931e9e3ad4805953720220bfc0178fef10320f843f582ae804f006c7c040078406062c3818027024e00c400d8007056608a416e818902fe1ddc145808f042606542df8037020a1b7c04080e9012a26e4227841d2469025600d822905661b7c018800708ee176420e815c81031b7c225956a806f062400d82b3011e07ec04a8213032a04c401b8229010206dc0744095814a3a3a047c01b05c20aca013c7030036062c013820500b3023c04a402781620a649cf87030062006c02c80c307c20a4401383090172036c07981210b9602a47d1823d1fb50486018801b1b0208f46c540a987de072405487ed10360ec2079c01b1e6e08f47a140db80363e6c11e8fcc8173356c6e78e351c7a37940f389ca8163063402582df0185016600d80b0806f00c46b88d65060e36ea018c18b01e638740c5818901e604dc0a18037008223d406d89a90b461554018816706a100c601893af02ad00de07981891b9e006c6f183071c8602e4079818900b2373c6f183071c8600dc0a1813702ce048437e87551c66378c00d8df906924e2418483151c7a37940f085e725e60a7ca624121803604820a1c01b00420e6c17e82b2826f006c108820b02430acc10140f381e6080a089c01b03b903ce079801b016e08a415982e504221de40c494be81e7487405b80410406030e49480c281b7082c0fb40c3803606a47ef817b1c1502c609b8555047a134a054c91b0afa03cc100401b8036080a02fc05f20be41743608fda803709bc1ad8143038201b40c4877508220f9c03580b101520ef42b99399003502a65a693c31945006e035801b00b616c4179877508224f0c0b1841280b3384c6f182fb1b9d00c602c803080bf3adc7ef86bd0d963f8200cc007067a017c4d3801880bf0cf40f5405380a60e1c212805380a6067cabb80070615014e2a2802d033e003c003805f260a1c2c38881131672014c05480db09425184102837b06e6030a054c425070d014e98280550242003c02f871108b2001c16184bf005a067c0298d3f05c202a411983868153001c2c1823903aa0512029c4fb20e2061c0cf80070b06452c1bf812900da014c3b980a8824301541a1410d816a008207fc1a7072a097c1248df2811f4e84211800d213101660908059011e1dd43bc854d021a04fc19f829501fe080c0c590c302a206bc0e2412180b20d6c98b410d81fe385c04740ff811e016407f85df021903fe101818b011e016407f834505c20a0a086c1bb040503fe02c835b262e0d6c07f854d011e016408681b9052a068c09f837306f61632086c1891dfd03fe07f808f001e1a8207fc20300b20d6c17082c71f75029676983071eb9023e02c808f230232840f28203012b06e420084d10379023e1ad91810f2246041bd8373024214d407f40598a9a0d1c0c480590eb249140b7820f297d016602c808f03124e4409d914b068e05fc0cd81df04b6003c147837704e2074c1344059800e023404a85190b0a4ea4267819b00b2350204ac20302da06241a3854d014a085404a819b24f21cb40f740a5840605b40c493b1001e022413d808d04b60d1c14787790eea1c2c08694f72a7a3bec1278025047e145c67c80a483df385c134410d8a9a0bbc179810d0e6210c41c841d3868e074c0f783f5040507be180827308da4e340f741d3868e15344d28759041e074a180c05700424a4c80442f582c20c32144c2891b6240cc1f7903885130a246cf83f120690a261f5828884cf1c3c38a824c8187156c0618322824b099c61440d781ae049215cc33f05710b961ad82e085bf081426842cd84220b820e2c3e703890ad6298917f1b2109a61b9837b1d59095e2e99130849f093ca7b41a9a94a095c1998e3f0352095472082691c55095e12b901305fa03cc6db41a9a94a0ad41998e3f0d82191412a8e2b00ae4e7c7218e350b8a0e8c16f81db059a0f042d185d512be38f470985e503521be470e93090b3a082c3848819005e356a166c04b05990b7e9d084d1059b1c342aa424f920a093c1288e18855f0c240e44299841a) (ReplayFast.packedGroup 6 0x569402a819d0186043a01fc003008212fc37b4003897e4c1402a8583241a000c02e85670ada00fc1078209013a011c9de83ec807f175431e803f0bde121a02ec4bf283a120a001c05d2766160c02a80410baa017435186a70dc612fc0d5824d09ba4c14906803f041a1a940d7818700061bfc08d405d80ba02b402084bf00d60984379405d81ca48342ea84bf260a01040d782090c7a391c2b7805c81cb12fc020909f0de5017686281368083008402095a506f9010625f80410db6567c07285cf0b2e142c2a3933b0296017404b8217265a186c10781388297008425f85970a8e567c00e95a5029601ec4e6801713b9052e01081631b4d04e6a5f81391dfd010602a84bf2b4a0104aa7801d267a282c087c02106fa058c14440f180420d32020c04101e20ea4acf805a8083007c08780410351043e08786df02fa052a087c4bf01ca1bd47b8810e8353077400f417d884a007a078c4bf267a015447d805b04fa067425f803d267a015447d9365004256941be8163097e3f2473980f1207d016e02a819d07e500c61e58136805f00bc0be805b005e1594018801a80b7116c33a939f00b6043a017c683005d062e76a9142805f4e7c0d48151032a062c01741a9a73e068603680a480df136403790fc8283007c02c800f0e221c4c0d0819b2892079411a81af02a20b6c0a041a1803e003c0f0810500b21d2c17a819a833315b40584161811a00720a7d269067100a600781a8803b297c00e802917d1045e07681548053045c5f3802903d600ac5f54117805200b402a8589022d00a60148bec803b007452f4051a42e4bf200ec223033200740288be7033a56cc4d84051803a3634111401d803a2d5c00e8051033227040ce8be704460d9c3118be3021a3dac5df40a786ce4fba028c223005201445f3819d13ee029cac98b80814f00a454440518052088c00e8bc11b1a2a2200ec02917da008405381ff014e00740a78050814f1da4916835f2b421a4406586610446058416a91c71022491c36a84ab093e29f40538be282c305840cccb5f2b26088a0b0c19d139d053e076814f150e034c5bf414f8432297a028cbe712f200ac0a795d0803b1ce45f386bb003a297c5f3802b0b0e03b44b1816118aa13642a08123242609ac02893c11a5e0a1c0e5819882c3088c5f38b7f06ce07a200ec97900561da44fa814f003a2f8c21489f10a4e16020a7c10d13e903b619f809a80a700841bc402994be014c014822306d6080c076801717d103b65f387ff039e04442798be48053003c101822300a6089c5f3814f06aa273c5f481e103da007c0b0834701da00a40cf405380a60b54111407f8cc200da029c22300a606745f3819314bd014e52f805304522fa44e7807f03422f9a03fc20304464ca45d6836b139e24bc111804d00322f9403f811982320aaa114c223002e064c5f341a18f562d7a029c0210406014c0d04203844608a41018017045a2a1490c8226845b088c1148203033a297c11182d50446541c97589b08453088c543908b16fd089e00b80b8844700845e840f58af24d62053c42b096e52cc99e80a70a1603d210cc02b17cd080e5f393e12bba080c1c7421586ca04cc1b040c5822204da05fc0c5017d084e01081fe84170084abb4203857e2d7a100c60b0962558a0c7c00f012105b61f18437075a063c0b641f380420682092c021024a12a418f41eb801e07aa0f1c7030589055e0898bb482ab00843c8406985aa0da434b838f00d2204c2a88bc6822b055409b410da7361da4065817b0bae1c2c00782b68137003c3b4817b2736153404d81f281b300841bb40cf884e3cca025cba7155e036463b404581e60114067804b02ad033e067900c808b04340678fde805f0f9c01781e3224a0112003c007022905e6003817883c7001c0f141fd800e4fca07fc00701fd07de003826283e7001c12541ef800e0c420f6c00705d507ae00382ac83cf001c16c41e5800e0b0a050c0070141078600382d0806b001c01a4185800e06120efc007081d019e003806683bb001c27741d5800e11c20e9c0070445008e00380228393001c10c4029800e00a20e3c0070a1d03b600380ec838b001c28141c1800e483a0dfc00706d906f600383a68283001c0a041bb800e0d5a0dcc007250906de0038b10836b001c6ef41af800e07b20d6c007219106a60038326834f001c73f419f800e3aa20cdc00706490656003828c831f001ca39418d800e0bb20c5c0071929062600384188303001c7ff414b800e052a0bfc007050905ee003877c82db001c8104157800e3c620a8c007037d05160038d6a8287001c0a24137800e063a098c007204504a60039026824f001c6ce4121800e39ba086c0071f8902f6003901a809709440544021800e008427480070096029405e810c8097001c01084ef03fa011c0258d2507ca046e00394a082272ee40158a4e819f0954116401b800e006c78440b59f42091c71c40a5800e044c05280cf016a1a0cabb4113800e044a052c007019e02d400380cf087e02941cf80070ee61dac90740a5814a02c6003877e814b029400381b4814b033c22980a5000e1594a7a8302814b001c0678453044e02943be839f21d655c40c080b119f102960038453014a033a089c693019d029e3b480a6821f001ca604105800e1d443c140fd800e537420740f3800e)))) (q (q (ReplayFast.packedGroup 6 0x6a00fc009009e01bc9c790ff0bc2002c00f802f0aca04da017c0090356013c2f0806f271e43fc23a800b244a005400f80cb035e1c3c29e89bd09e600d432c873d005d00d6004804f00de4e3c87f800b244a005443e80cb003500be8bb8266803f11d4912887d002a06ac00f80cb033a000406f811f037e075c02f83d70be605aa00fc15b08ea07d4912870f0a7a26f40d5953500020bbc04c401b8de2017c08f4015a44a1c3c0d5800104ba0f5c23a83c905761dcc136828104ee14f400a81ab0002344c7b68e0b013e006c08a90b28037344c6c581db04423d0c0b587f70be63f8200ad2250e1e06ac000825d0a7a11d41e482bb07ae1dcc140801f04ee00540ad801b0b0e1cdc291401b8a7a26f402982290b1900564de816f04423c142fb80530452047c82086c52089002e091938e80130024005938f21fe023423a400b8012057c00481670012010c9b08085001e05fc00591e1297d002e000800900864d840079213247e1c3c00585a90379002e00492130e1e010c9b0800f000202140bf8159013209ac17740098036010c00491170bba06e400580370ad2158c00a9449030e00d200ac01b0086002488b85dd078e0ffc206800b006e158c2b485a3034e0bbc01781c0801300542ee84eb04ca002200ac01b001600dc02290f3002a4da2022c1870036002c0ca8045006e1dac02482110381012600d800b02a2011401b8563037213648ba84a6808b006c3b0819a806b129c0a84015802a0202017c3192b0d009e000903b2082224481e401ba70e10240048de080173d1c9c78009a67a07ca000c0010012002c058876d046e023a005c0490013002400080448013062c000c00b001200bc105800100361bac05a400b88a202c419080b1001200bc10586eb03f204a2004c06d03fe002c0178009012a028401a8073040e041400e90ff004d025600481ff001600bc04a80a3091200bc10381051b62007487f905307de412a004c1ff0016029410482070012463c00e80a5005e01cc9cf8027824e0002005c00b004e0162039cf9d209e0924098403581fe427c050402f806a00bc02a820a805f00d4039801d096212bc0ff848b181a1a0c017845d07ce03a4052403580e6007424c84a5095e03cc62f815d01ee259c0c68c67170e00d41518a8e806b01cc01a80f380e6007424c84a50416000c5f740e98412081c00080e903ce04841f582491f2d01ce079848b00e600240d0407381e6122c0838009801201ca083c0f30916041c341820a820f0a9c0524105a13e4e7c20e40f3841648340ff81450416483409283550001036e0c18589033a036c11c89d901e6124c54892eb041903ce63080bb1535036e255849f18c627e41068a8b25d60772039c1ff040e082420e405789760072003c123026e08bc06080bf011a036c085816e800b001438987110e16003c0f5800700ae05040c480f3020e041437b86f10376032405881bd23c213242b48072820f03cc02b8141000e0014007870b0e2203240f281bd038a3a641dd82a103761322079c0570282061c002800f00ae050413a870b033e0bbc0f681f280af001c0028027009307bc00d402789ce07bc0134007803e001c0838673003e003c0ff835903e5001e002800f0ce60cec38883350e160cbc341801f0e26463c8f0823301e607fc23b86eb06b2025400391af003a0fcc02b400783fe076c0fd823b000e012401ac35501ed001602c801f0cfa1a0c0cc8449231e00d4079861703fe11dc59981fb0009066602c86830cfa007c0cc81ff08ee2ccc37481fb001e001401a419980b2007c083c1070089062e8c78107864206da039c72f001e152420b8fed0022087c083807300a6085c15841538a960072093cd7d049236bc82441219b660fac82640e987e20fa46d482491af502a62ba92fe80af329c6c940498c3a062a005c6eb04150026017820a800f001c35d82db005e002400e90ff00ae002c02480a902a607f2054c0a908e6074c0da83f101d1015e87f93cf25f6015a004c00705b600bc090800901bf13540704009824e002400580df00060516a5181f2824f4e3caf591170bba015a090c127025203bc09040e981d20512003c41d000e007209ec2591b41045609e827b05e204520a1c54d0406148a087c3d5003903ae0658661078a1c0cadd838f0e32203c40892d710ba491c34887430daa181c24591070039025e06c803a80b704cc426885124421f3418782f728790106850801c807f1134070403b81960f142eb91bf04a64bb2001c0030027483400e400387c600fc01d8003097e067404b801301d60eba01fc03b000601040a1815100b60b6c01f403b807612fc99e80030082054425f8055021e4eb402483d50a85043e25f85970a16517400e80030082050cad2810f0dc6066424040218042533a11dc021059903de01080f6847300849514235804218ba116c0210595058e0108162845300841b94223804255e210cc021072d085e0109292841f0084a6c420d804211fa101c0212351038e01080e283ff008417041e180420b9a0eec021184d073e0108bd4839700845eb41a980422f720bec0211595052e0108baa827300845e9411b80422732072c02117b1030e010837c815b00845ae406b8042297202ec02117bd011e0108bda807f067404b400380aa00fc90690ff0006010425f920d003a) (ReplayFast.packedGroup 6 0x23c527813f067e012c9988187022229940198a60811f00ec047808d0b123abc0028031012604fc19f804b0e62025411181e917e102560368023041d024e2c4800500623abc046800b045207a45d9408f822e00ea046c06b011a04e400a80fa811b1624116806b011e14740e7810d0119023e2c4822d00d61a449cd808d80ba1434056403b811e0234018803b000a276a01dc11b011e006c046803100de00ec4ee408f811a00c408d8589044e01544ba89dd13a200b416b408d83e6046c04989dd011a274404589d3248625d2046c11b01262774459809513b601344ea930512ea490c4e98057011e0eb42bc82d50916023496289bf0032262ca2d860b104a0c148cb40958b1202ec4ba40938b1200b400a80dc811b046c1b58974810f00b40b1405b85aa016c01840698062058c06186b5208a54a434a869716c5016e0f58162809715341e64029859e0402005c05b001600a41b1805b0036012c60493f503d2027c60b404b86c6006c390942d1ed600c4037946e8053006c535955d14c9002e02d802900360c249098123053a1c0c70b800b14d614c43909569056a225402591cd20e62982005c01b0002016c18483630c4600ac6c68c0100621134037800b00a60ac202dc0291d5e006c184805b14ca00140aa8527006208a416a809480b7006c6c68005006100a6014801b012600c402d89dd00d2276ca9f8f6a80d3072496389d506be07a202dc01b00d226ba014c01b00de001404381330e3e016c60b8029077d021e002806f003627744ed803ba61a26ba019cd6f011a1c0c1d58086805300ec00d8001000a00a460b912b10a241cc97e8bf90916012c0d9401b813a006c56a8099181e00cc4eb8347013500ce04c8032813f01bc018401b803607ca048c80f10221f343e281490122040200dca67013e203c42e80e50142303cac5937d013a39b4381801a8143027c40590d3013a2d9c9f880ed1769027e0728a672af62bac072409d81ca027c6084033981e0394002895b0065026639f80672b1501d601882d5042900ce00280e500ea027403d8079006e2b5401380a1182202640198bb48143039404fcb672116299a03ac35f258e01d204ec0e50556046408882a88133024c04e8c0f00620b545b3933f101e1f3404c409d812600c416a954723d902660e481b1180901de099959116ce00e61b182d5071e202c86980c701a248840d2880f0f9a2034416814d2b4605d40b9855d0aa605c443793290612000401c925d055614b403b80ef01ce027404c80c900220364716409d888a11042e383a3293100e60888137016e077c04c84ab088a11042e383a300721e8440c81b1076102665fc802d17ed0256171838f2bbe2a9a049c03105aa12cc8f1805080b70d9439485331ef60ff402d9456812302dc06240218042050a047c4e102d9023629380a880cf00040334073800206fa01ac0730069006600080188117000414b404d81220132043c00103a90216000843c810300040a0407380020612037c00102c901b6000839c80bf0f8c049405987c6133a00ec4210039013e25e801c80970ed400e404987720072023c62900390116042801c8087022c00e403b8a7a007201bc549003900d600080c9073a05e484e81df07960162018c047006200d4606803b2aa600da01dc031006a303401b817b0ed6000402c839d0a76473c084800b030100de018817b0ed200d4606811f13b2000402c839d14d2003c5fa8c0701c6423c609801d0a8a07da01ac03102f61da408f8036806300d408f8031006f16240f94031806a047c4ec8a690002303401b803b019242741ce8185006205e201dc11f13b2564c381803b17361c4c5d3403b825e1f2c9ac836b0af231aa01bc70300021cfc91780bb00ce083201ac70314d200d401b802b001e00041218c0d00760d7c606819d017627643e58bf0806f00d4007870314d200dc606802d007631f41af87cb017100de0078001048629a4609939b0e161c4434882b70b12060c26680e10a3a39e40698b92806b003c00082430ed229a438981c7037e00d42f985f50d5a30ac6348ba718ee012c2138037032e303201bd33d216e122c095935c806b00040e880ca805f057c0bf40278c6a007200cc00f0031007e263801c803700041ce87d6802b0004121401189820072005d38f001606ac0c7804d0035002e00d80110b0600549c7804f0bc21fbc1028e2721fe14f403781ab0012002c8a18087013a0a6c0bf801f05d1002e2c1938f21fe14f400a8001001603c403783fb0012013c2f08e272a9e48343f781ab037e4db439d9589063a46fc35a4011801217849c790ff009e002c00a8e270fde076c102802f00020a04065954f241a160c078853d07c601bc0d5801101820474291817707f651e405980c302c6009c09e8c1301f2036a017c00101e206ac39d81be804b1624106840514da038c60b4015802a178487f938f035600043f78621037d007e057812c802b17849c781ab000206fc00a80090fde08840e685f90bee4b5c02982172011006e00581f2802b000413b80150ec2016200ac00104ea09dc0cd400ba71e43fc02781ab000211d4005801504ea081409a817e802b0024027806f271e43fc2f0800b002a489438784750a7a06ac000801f02de04d428d813b004a006c05f81ae80370004863822b0ed205a415d82210bee)) (q (ReplayFast.packedGroup 6 0x1c0358079082a073c215845f07564acc2a2814725f242d406680130a6e053c1124013819210ac22f80492602379c00e400d800216240038533000a05f403c8147001a359c2578d9110a2216442988270f8e491c00a80ad043a0af40e7844d006207840098d84802b033421d803f0061004e35d82d30c16080402c906f0dad0036056800502fa0024003800d087600c422681eb039e035c02e400d819a010411a4005800e084c014800500620034005800902962ebc009802d1776293c921808b1761004e005800d175e00140188007003641b442c88150016052c16a838f002a08a2002c0090002003400280c9010100160058009175e34fc002400d800200240098019004e0084006833d0046256c004803723b21c0c003801b09524e743898d4f1f120142011c009006e5182006c021003612a400480190026002c0038b53057e003401882db03d62eec02980d706d22ec40278fc6801b002c00980070042006c299955f109a246448a8853248e216440a91ab24aa12a40048019001a2eec067810d176100860048019004e00dc009800b005a00a45dd8017006212ac5a98a4f00d24d1402b810f00450066252800700f6004c0058009005e0084015916b0032293a015c009001600645a9402980320022010c009005a002c00c8bba8027002400985ff004e1294003807b0a6e002c0a580090032006c8398851104e1f347df83f9075a072a009c0090016052c003801300f6129400c801b20e6213c42890a5104e1f347df82790395004e004800b02960cf439880370ebd002e010800903d6002c0358309000e017411480130ece006a009c00b0042001c02a8003002604e40e780d500c9002e0108009000e002c00b802d0006004c5368f4d1805008600780090052002c01680210612001c536822900a601d402680bd006a299417c8a610af22c52014c06b0043001c010801b00160c24004876702aa0172010c031000e0c24004802d045200e402e81c3039e0084012c057260900860038039001200b431b805c8013001c01580330012002c2c4802500ee00c2004c0090066001c01480210076038c00a8bae807700240ab40338012293c015800b001200844618096805329ac0158009177200a4015800700122ee4005800318023d3400940298062002c2c48077000d00260198b6b000e00cc535812f00ce2fdc4a480210e7200a400d803b00621da41e295a10e0608c460086ad001203d4604403b806629ac0158367000e019c5fb8003002601f460040338042027c003802b0a72019c010802f0b1248b41af8033017603ac1608b6080670084017922d06be00ac003853914760b04075402f8426001a015c021035201ac01580bb002a04e2012c06f0043008400d802500ba06a4003806b02c632b2010c025035201ac01780310b12017400380bb0272022c0e7821908de3d3424f9603004220dc2af88a5269500be0038003002601ac7a681ce804b00a4012802f128e252c00d8007002e00c45359523038630040458bf709562dac76780a701a6202c3df887f0fbe1e3c454800c805f00a400d8025000e005c01882d52a0e4bac51d4025800e00a400d8a6d025e051c01280550062022c60183d316d900a600385890425008e038801c8043001c0978b450322073c066810f21690036160869706d21e2c91d87652a0e1e7436b86d50e4e16f4331861480130e9403940078076001c0ce801a800f00ec011800701260022003c03b00460024398833f000e018403195571cea0082003c03b004600240078007001a057c01e827b00be02dc19f8071011a00040ef8029011a0764530819301da2fe2014c2d5059e016c0188a1b159e188c2548ad1009e403a006c15f000e0024398833f001e15340d681a31dfe43ac006817e800f00240078071011a020c0b080891b2212bc13d88590f8e001c019802f019200a2017c02f011900ce00780710592040405b8028805f298483b8b6080530224041802e800f02346c888590f8e214441384af0052468c19f800f0a9a02342c4800714ca00140238031026e0b5496140298a5e429c1d6870307f217fc15c4009801e00a402580012426048c14e8541232a1c3c00481670192077c0bf90cd010611d477f402980e2023483a88590f8e00a45358033095241dc5b54029801e41d442c87c700e202349058033005612a4a40804502c2010c0bf8a1b016e00a2011c03b004601b42c4808d0016044a036c08d012a41d442c881500da0444904808f14d501b604a806d0e1229ac04a907510b22054047808c80db0254019843720ea216440a808d214e054c4de807f0056023a019c00100660264036808503c603f204ccbf700562982019c111006648245fb40338002032401940958096048c2a091d50156003c039408f98a62daa03fca6b1436298483984a90a56214438e885d14da56f404f404b981200ac53240238076023c0118093027e0cfc0259331008f0444398833f027e1624007808d000a03b401882d5008e31fc60540478b120014018907310a6491c2a693a71ade1c0c10d85ff008e07c403f86d881271624046800b1d5e00140aa8bb3006208a40f440238b1241cc4299247011a002c527808d0b1204fc19f804b0e624cc4088800514ca35bc01881e90e060b541af821b065a17fc1b88022811f00ec2c4808d0016) (q (ReplayFast.packedGroup 3 0x1c0a381f300124c14003800502fa002c02b8003006201ac097853700020eac112882b0f62496a000c00b00ae00240008139020600341d6804d03950036003800502fa01e4005814700ae359c6d5400b891600240168007000a05f403c81cf0016007c018821905a650cc035400b839e001c7a6806a8003001c002817d00f2003400d805500620b4c035812f0002004425b82a5039d0006003800d00360004064806b000a05f402a803105a60024016805d0b0601e4005814b0e62051c20a81cf0856117c009851f0a22043c1ed82571ace12c43058dac802700040648009001a006c016805d00aa00c4002817d05a6) (ReplayFast.packedGroup 2 0x5e0024003800300f6001403c8001005a2b6c00b80311436490c0128ad0800700140018001005e00240168adb002e00c450d800705aa0a4a001c007028e07cc00082cf000e000c1c7880f0f9a202c8698009001e09fc982848b012205c4948804d14c9000e04380088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33489 : (runProg 6 (evenMask 217) (s33489,get4 s33489 0) p33489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h29 h64 h78 h79 h80 h87 h90 h93 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R Z7737 u28 28),(R u1 Z3 1)⟩,⟨Z1024,Z5035,Z1024,Z1024⟩,⟨Z1869,(R (R Z5735 u29 29) u93 93),Z1869,Z1869⟩,⟨Z2633,Z6974,Z2633,Z2633⟩⟩,⟨⟨Z165,Z3828,Z165,Z165⟩,⟨Z1140,(R Z5279 u79 79),Z1140,Z1140⟩,⟨Z2043,Z5863,Z2043,Z2043⟩,⟨Z2773,(R Z7192 u28 28),Z2773,Z2773⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4354,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u26 Z1324 26),(R Z5419 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2223 43),(R Z6456 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,(R Z7444 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z702 78),(R Z4932 u79 79),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),(R Z5558 u87 87),(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6817 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 (R Z3209 u110 110) 126),(R (R (R Z7596 u28 28) u64 64) u128 128),(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7781 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1040,(R Z5203 u79 79),Z1040,Z1040⟩,⟨Z1888,Z5757,Z1888,Z1888⟩,⟨Z2664,Z7002,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1160,(R Z5298 u79 79),Z1160,Z1160⟩,⟨Z2060,Z6068,Z2060,Z2060⟩,⟨Z2815,(R (R Z7237 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z496 78),Z4484,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1395,(R (R Z5459 u29 29) u93 93),Z1395,Z1395⟩,⟨(R u107 Z2240 107),(R Z6556 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3009 43),(R (R Z7473 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),Z4957,(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨(R Z1673 u128 128),(R Z5577 u87 87),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2507 113),Z6858,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,(R (R Z7622 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R (R Z7811 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1100,(R (R Z5227 u79 79) u87 87),Z1100,Z1100⟩,⟨Z1965,Z5779,Z1965,Z1965⟩,⟨Z2680,(R (R Z7035 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4200 u79 79) u87 87),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1210,(R Z5335 u87 87),Z1210,Z1210⟩,⟨Z2086,Z6198,Z2086,Z2086⟩,⟨Z2844,(R (R Z7286 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4536 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1456,Z5489,Z1456,Z1456⟩,⟨(R u107 Z2272 107),(R (R Z6672 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3073 u64 64),Z7508,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),Z4993,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1775,Z5679,Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3393,Z7656,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R (R Z7848 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1122,(R (R (R Z5260 u29 29) u79 79) u93 93),Z1122,Z1122⟩,⟨(R Z1993 u110 110),Z5819,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2734,Z7112,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z4270 u29 29) u93 93),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5375,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2155,Z6332,Z2155,Z2155⟩,⟨Z2872,Z7419,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z603 80),Z4608,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1577,(R (R (R Z5534 u29 29) u87 87) u93 93),Z1577,Z1577⟩,⟨(R u109 Z2319 109),Z6752,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3104 u128 128),(R Z7568 u28 28),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z993,Z5013,Z993,Z993⟩,⟨Z1833,(R (R Z5717 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6942,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,(R (R Z7686 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R (R (R Z7747 u28 28) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1028,Z5042,Z1028,Z1028⟩,⟨Z1876,(R (R Z5740 u29 29) u93 93),Z1876,Z1876⟩,⟨Z2646,Z6980,Z2646,Z2646⟩⟩,⟨⟨Z181,Z3854,Z181,Z181⟩,⟨Z1145,(R Z5284 u79 79),Z1145,Z1145⟩,⟨Z2048,Z5976,Z2048,Z2048⟩,⟨(R u126 Z2777 126),Z7200,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4380 u29 29) u87 87) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R Z5424 u87 87),Z1360,Z1360⟩,⟨(R u107 Z2227 107),Z6464,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u26 Z2962 26),(R Z7449 u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4938 u87 87),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5562 u87 87),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨Z2435,Z6825,Z2435,Z2435⟩,⟨(R Z3234 u64 64),Z7601,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,Z7787,(R u1 Z36 1)⟩,⟨(R Z1067 u29 29),(R Z5210 u79 79),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u45 Z1899 45),Z5763,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2668,Z7007,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1164,(R Z5303 u79 79),Z1164,Z1164⟩,⟨(R u8 Z2064 8),Z6090,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2821,(R (R Z7247 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z509 u90 90),Z4496,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1407,Z5469,Z1407,Z1407⟩,⟨(R u43 Z2244 43),Z6578,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),Z7479,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4962,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5585 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6865,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,(R (R Z7632 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,Z7819,(R u65 Z68 65)⟩,⟨Z1104,(R (R Z5231 u79 79) u87 87),Z1104,Z1104⟩,⟨Z1970,Z5791,Z1970,Z1970⟩,⟨(R u49 Z2694 49),Z7047,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4216 u79 79),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u8 Z1215 8),(R (R Z5352 u29 29) u93 93),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2097 u72 72),Z6296,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2852,(R Z7401 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4542 u29 29) u93 93),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1460 u90 90),Z5496,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2276 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7514,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z960,Z4997,Z960,Z960⟩,⟨Z1780,Z5693,Z1780,Z1780⟩,⟨(R u49 Z2529 49),Z6909,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3432,(R (R Z7666 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1126,(R (R (R Z5264 u29 29) u79 79) u93 93),Z1126,Z1126⟩,⟨Z2006,Z5832,Z2006,Z2006⟩,⟨(R Z2755 u62 62),(R (R (R Z7136 u28 28) u64 64) u128 128),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u8 Z356 8),Z4280,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1253 u72 72),Z5384,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2178,Z6356,Z2178,Z2178⟩,⟨Z2879,(R Z7424 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u80 Z609 80),Z4632,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1581,(R (R (R Z5538 u29 29) u87 87) u93 93),Z1581,Z1581⟩,⟨(R u109 Z2323 109),Z6781,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7574,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z1001,Z5018,Z1001,Z1001⟩,⟨Z1849,(R (R Z5721 u29 29) u93 93),Z1849,Z1849⟩,⟨(R u49 Z2588 49),Z6960,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3496,(R Z7691 u28 28),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R (R (R Z7762 u28 28) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1032,Z5047,Z1032,Z1032⟩,⟨Z1880,(R (R Z5746 u29 29) u93 93),Z1880,Z1880⟩,⟨Z2650,Z6988,Z2650,Z2650⟩⟩,⟨⟨(R Z189 u72 72),Z3861,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1150,(R Z5288 u79 79),Z1150,Z1150⟩,⟨Z2052,(R (R Z6026 u64 64) u128 128),Z2052,Z2052⟩,⟨Z2787,Z7215,Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4417 u87 87),Z459,Z459⟩,⟨(R Z1384 u28 28),Z5448,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2232 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2983 126),Z7455,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4944,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5567 u87 87),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6840 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3250,Z7608,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R (R Z7796 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z1091 u87 87),(R Z5215 u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1930 109),Z5768,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2672,Z7014,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1169,(R Z5309 u79 79),Z1169,Z1169⟩,⟨(R u8 Z2068 8),Z6126,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2835 u87 87),(R Z7253 u28 28),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4520 u29 29) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1411,Z5476,Z1411,Z1411⟩,⟨(R u43 Z2248 43),(R (R Z6597 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3035 107),(R (R Z7488 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4970 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R (R Z5656 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,Z7639,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z87,Z3760,Z7834,Z87⟩,⟨Z1108,(R Z5248 u79 79),Z1108,Z1108⟩,⟨Z1976,Z5798,Z1976,Z1976⟩,⟨(R u113 Z2713 113),Z7074,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4230 u79 79),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1219,(R (R Z5366 u29 29) u93 93),Z1219,Z1219⟩,⟨(R Z2101 u72 72),Z6306,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2861 u64 64),Z7407,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4552 u29 29) u93 93),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1465 u90 90),Z5505,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u45 Z2300 45),Z6713,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3093,Z7531,Z3093,Z3093⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5004 u29 29) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1789 43),(R (R Z5708 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z6933,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3437,Z7674,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1131,(R Z5269 u79 79),Z1131,Z1131⟩,⟨Z2021,Z5842,Z2021,Z2021⟩,⟨(R Z2760 u62 62),Z7149,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4326 u29 29) u93 93),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1304 u90 90),Z5389,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2203 u110 110),Z6404,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2888 u128 128),(R (R Z7433 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z618,(R (R Z4923 u79 79) u87 87),Z618,Z618⟩,⟨Z1591,(R Z5544 u87 87),Z1591,Z1591⟩,⟨(R u109 Z2327 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3145 109),Z7580,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z1014 u28 28),Z5023,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1856,(R (R Z5726 u29 29) u93 93),Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6964,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,Z7700,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7773,(R u65 Z27 65)⟩,⟨Z1036,Z5055,Z1036,Z1036⟩,⟨Z1884,Z5753,Z1884,Z1884⟩,⟨Z2660,(R Z6997 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R Z193 u72 72),Z3866,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1154,(R Z5293 u79 79),Z1154,Z1154⟩,⟨(R u8 Z2056 8),Z6056,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2797,(R Z7228 u28 28),Z2797,Z2797⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4471 u29 29) u93 93),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1390,(R (R Z5455 u29 29) u93 93),Z1390,Z1390⟩,⟨(R u107 Z2236 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,(R (R Z7460 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z750,Z4951,Z750,Z750⟩,⟨(R u80 Z1659 80),(R Z5572 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2490 49),Z6851,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3260 u128 128),Z7614,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,Z7803,(R u1 Z44 1)⟩,⟨Z1096,(R Z5221 u79 79),Z1096,Z1096⟩,⟨Z1955,Z5773,Z1955,Z1955⟩,⟨Z2676,(R (R Z7026 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R u8 Z251 8),Z4112,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u8 Z1204 8),(R (R (R Z5329 u29 29) u87 87) u93 93),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2078,Z6158,Z2078,Z2078⟩,⟨(R Z2839 u87 87),Z7263,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4528 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1446,Z5481,Z1446,Z1446⟩,⟨(R u43 Z2252 43),Z6612,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3044 107),Z7501,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4975 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1770,(R (R Z5660 u29 29) u93 93),Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3375,(R Z7649 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R (R Z7842 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1112,(R Z5252 u79 79),Z1112,Z1112⟩,⟨Z1985,Z5811,Z1985,Z1985⟩,⟨(R u113 Z2720 113),Z7098,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z320,(R Z4240 u79 79),Z320,Z320⟩,⟨Z1238,(R (R Z5370 u29 29) u93 93),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6318,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),(R Z7413 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 Z596 80),Z4572,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u126 Z1560 126),(R Z5526 u87 87),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u45 Z2308 45),Z6724,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3100 u128 128),Z7552,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5008 u29 29) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z5712 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z6937,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,Z7679,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3820,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1135,(R Z5274 u79 79),Z1135,Z1135⟩,⟨Z2032,Z5849,Z2032,Z2032⟩,⟨(R u126 Z2769 126),(R (R Z7162 u64 64) u128 128),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u8 Z372 8),Z4346,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1314 26),Z5402,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2213 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),Z7438,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4928 u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5551 u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 Z2334 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3202 126),(R (R Z7587 u64 64) u128 128),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z1019,Z5029,Z1019,Z1019⟩,⟨Z1863,(R (R Z5731 u29 29) u93 93),Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3521,(R (R Z7711 u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R Z7738 u28 28),(R u1 Z4 1)⟩,⟨Z1025,Z5036,Z1025,Z1025⟩,⟨Z1870,(R (R Z5737 u29 29) u93 93),Z1870,Z1870⟩,⟨Z2639,Z6975,Z2639,Z2639⟩⟩,⟨⟨Z175,Z3829,Z175,Z175⟩,⟨Z1142,(R Z5280 u79 79),Z1142,Z1142⟩,⟨Z2044,Z5865,Z2044,Z2044⟩,⟨(R u126 Z2774 126),Z7193,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z406,Z4356,Z406,Z406⟩,⟨(R u26 Z1325 26),(R (R (R Z5420 u29 29) u87 87) u93 93),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2224 43),Z6458,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,(R Z7445 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z703 78),(R Z4933 u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1625,(R Z5559 u87 87),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6818,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7597,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,Z7782,(R u65 Z32 65)⟩,⟨Z1041,(R Z5204 u79 79),Z1041,Z1041⟩,⟨Z1889,Z5758,Z1889,Z1889⟩,⟨Z2665,Z7003,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,(R Z5299 u79 79),Z1161,Z1161⟩,⟨Z2061,Z6070,Z2061,Z2061⟩,⟨Z2816,(R Z7238 u28 28),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z498 78),Z4485,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1398,(R (R Z5460 u29 29) u93 93),Z1398,Z1398⟩,⟨(R u107 Z2241 107),(R (R (R Z6566 u28 28) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3011 43),Z7474,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4959,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5578 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z6859,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,(R (R Z7626 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R (R Z7814 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1101,(R (R Z5228 u79 79) u87 87),Z1101,Z1101⟩,⟨Z1966,Z5783,Z1966,Z1966⟩,⟨Z2681,(R (R Z7036 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z282 78),(R (R (R Z4210 u29 29) u79 79) u93 93),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u8 Z1211 8),(R Z5336 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2087,Z6202,Z2087,Z2087⟩,⟨Z2846,(R (R Z7289 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4538 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1457,Z5493,Z1457,Z1457⟩,⟨(R u107 Z2273 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7511 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z941,Z4994,Z941,Z941⟩,⟨Z1777,Z5681,Z1777,Z1777⟩,⟨(R u49 Z2526 49),Z6904,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3394,Z7658,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R (R Z7850 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1123,(R (R (R Z5261 u29 29) u79 79) u93 93),Z1123,Z1123⟩,⟨(R Z1994 u110 110),Z5820,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2737,(R (R Z7117 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z4272 u29 29) u93 93),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5377,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2175,Z6336,Z2175,Z2175⟩,⟨Z2873,Z7420,Z2873,Z2873⟩⟩,⟨⟨Z605,Z4610,Z605,Z605⟩,⟨Z1578,(R (R (R Z5535 u29 29) u87 87) u93 93),Z1578,Z1578⟩,⟨(R u109 Z2320 109),Z6755,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,Z7569,Z3105,Z3105⟩⟩,⟨⟨Z995,Z5014,Z995,Z995⟩,⟨Z1837,(R (R Z5718 u29 29) u93 93),Z1837,Z1837⟩,⟨Z2575,(R (R Z6945 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3489,(R (R Z7687 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R (R (R Z7753 u28 28) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1029,Z5043,Z1029,Z1029⟩,⟨Z1877,(R (R Z5742 u29 29) u93 93),Z1877,Z1877⟩,⟨Z2647,(R (R Z6981 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z182,Z3858,Z182,Z182⟩,⟨Z1146,(R Z5285 u79 79),Z1146,Z1146⟩,⟨Z2049,Z5984,Z2049,Z2049⟩,⟨(R u126 Z2778 126),(R (R Z7201 u64 64) u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4382 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1381 u28 28),(R Z5425 u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2228 107),Z6476,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z2973 126),(R Z7451 u28 28),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4941 u29 29) u93 93),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5563 u87 87),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3235 u64 64),Z7602,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3660,(R (R Z7790 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1078,(R (R (R Z5211 u29 29) u79 79) u93 93),Z1078,Z1078⟩,⟨(R u109 Z1918 109),Z5764,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2669,(R (R Z7008 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z231 65),(R Z4054 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1165,(R Z5304 u79 79),Z1165,Z1165⟩,⟨(R u8 Z2065 8),(R (R Z6098 u64 64) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2827,(R Z7248 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z512,(R (R Z4514 u29 29) u93 93),Z512,Z512⟩,⟨Z1408,Z5473,Z1408,Z1408⟩,⟨(R u43 Z2245 43),Z6580,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3028 107),(R (R Z7482 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4963,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,(R (R Z5653 u29 29) u93 93),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z7633 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R (R Z7822 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1105,(R (R Z5232 u79 79) u87 87),Z1105,Z1105⟩,⟨Z1972,Z5792,Z1972,Z1972⟩,⟨(R u49 Z2700 49),(R (R Z7052 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4220 u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1216,(R (R Z5363 u29 29) u93 93),Z1216,Z1216⟩,⟨(R Z2098 u72 72),Z6300,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2853,Z7402,Z2853,Z2853⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4543 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1461 u90 90),Z5498,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2277 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3082,Z7517,Z3082,Z3082⟩⟩,⟨⟨Z970,Z5001,Z970,Z970⟩,⟨Z1781,Z5694,Z1781,Z1781⟩,⟨(R u49 Z2530 49),Z6910,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3433,Z7669,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,(R (R (R Z5265 u29 29) u79 79) u93 93),Z1127,Z1127⟩,⟨Z2017,Z5834,Z2017,Z2017⟩,⟨(R Z2756 u62 62),Z7137,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u8 Z357 8),Z4296,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u26 Z1258 26),Z5385,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2195,(R Z6364 u28 28),Z2195,Z2195⟩,⟨Z2882,Z7425,Z2882,Z2882⟩⟩,⟨⟨(R u80 Z610 80),Z4700,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1582,(R (R (R Z5539 u29 29) u87 87) u93 93),Z1582,Z1582⟩,⟨(R u109 Z2324 109),Z6784,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7576,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z1002,Z5020,Z1002,Z1002⟩,⟨Z1850,(R (R Z5722 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z6961 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3498,(R Z7693 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R (R (R Z7765 u28 28) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1033,Z5048,Z1033,Z1033⟩,⟨Z1881,(R (R Z5747 u29 29) u93 93),Z1881,Z1881⟩,⟨Z2651,(R (R Z6991 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R Z190 u72 72),Z3862,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1151,(R Z5289 u79 79),Z1151,Z1151⟩,⟨(R u8 Z2053 8),(R (R Z6028 u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2791,Z7218,Z2791,Z2791⟩⟩,⟨⟨(R u26 Z462 26),(R Z4419 u87 87),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1387,Z5450,Z1387,Z1387⟩,⟨(R u107 Z2233 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z2984 126),Z7456,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4945,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1654 80),(R Z5568 u87 87),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6847 u28 28) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3252,(R (R Z7611 u64 64) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z7797,(R u1 Z41 1)⟩,⟨(R Z1093 u93 93),(R Z5216 u79 79),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1931 109),Z5769,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2673,(R (R Z7015 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4078 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1173,(R Z5311 u79 79),Z1173,Z1173⟩,⟨(R u8 Z2069 8),(R Z6130 u28 28),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2836 u87 87),(R Z7255 u28 28),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4522 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1412,Z5477,Z1412,Z1412⟩,⟨(R u43 Z2249 43),(R (R Z6598 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3037 107),Z7490,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z883,(R Z4971 u87 87),Z883,Z883⟩,⟨Z1756,(R (R Z5657 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6874,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,(R (R Z7642 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R (R Z7836 u64 64) u128 128),Z88⟩,⟨Z1109,(R Z5249 u79 79),Z1109,Z1109⟩,⟨Z1979,Z5802,Z1979,Z1979⟩,⟨(R u113 Z2714 113),Z7078,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4232 u79 79),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1220 8),(R (R Z5367 u29 29) u93 93),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6312 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2863,(R (R Z7410 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4560,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1519,(R (R (R Z5521 u29 29) u87 87) u93 93),Z1519,Z1519⟩,⟨(R u45 Z2301 45),Z6714,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3094,Z7536,Z3094,Z3094⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z5005 u29 29) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1792 43),(R (R Z5709 u29 29) u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2551 113),Z6934,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3439,Z7675,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3816,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1132,(R Z5270 u79 79),Z1132,Z1132⟩,⟨Z2022,Z5843,Z2022,Z2022⟩,⟨(R u126 Z2762 126),(R (R Z7151 u64 64) u128 128),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4328 u29 29) u93 93),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5393,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2204 u110 110),Z6416,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2890 u128 128),(R Z7434 u28 28),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4925 u79 79),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1592,(R Z5546 u87 87),Z1592,Z1592⟩,⟨(R (R u109 Z2328 109) u110 110),Z6794,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 Z3189 126),Z7583,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1016,Z5025,Z1016,Z1016⟩,⟨Z1858,(R (R Z5727 u29 29) u93 93),Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z6965,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3510,Z7703,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R (R Z7775 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1037,(R (R (R Z5197 u29 29) u79 79) u93 93),Z1037,Z1037⟩,⟨Z1885,Z5754,Z1885,Z1885⟩,⟨Z2661,(R Z6998 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1155,(R Z5294 u79 79),Z1155,Z1155⟩,⟨Z2057,(R Z6062 u28 28),Z2057,Z2057⟩,⟨Z2807,Z7229,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4472 u29 29) u93 93),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1391,(R (R Z5456 u29 29) u93 93),Z1391,Z1391⟩,⟨(R u107 Z2237 107),(R (R Z6532 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3002 43),Z7463,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4952 u87 87),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1662,(R Z5573 u87 87),Z1662,Z1662⟩,⟨(R u49 Z2495 49),Z6853,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3261 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,Z7804,(R u1 Z45 1)⟩,⟨Z1097,(R (R (R (R Z5224 u29 29) u79 79) u87 87) u93 93),Z1097,Z1097⟩,⟨Z1956,Z5775,Z1956,Z1956⟩,⟨Z2677,Z7027,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z260 8),(R Z4192 u79 79),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1206,(R Z5331 u87 87),Z1206,Z1206⟩,⟨Z2080,(R (R Z6168 u64 64) u128 128),Z2080,Z2080⟩,⟨Z2840,(R (R Z7264 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4530 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1447,Z5484,Z1447,Z1447⟩,⟨(R u107 Z2269 107),Z6616,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),(R Z7502 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4976 u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1771,(R (R Z5662 u29 29) u93 93),Z1771,Z1771⟩,⟨(R u113 Z2521 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3378,(R (R (R Z7651 u28 28) u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,Z7843,(R u1 Z102 1)⟩,⟨Z1113,(R Z5253 u79 79),Z1113,Z1113⟩,⟨Z1988,Z5813,Z1988,Z1988⟩,⟨(R u113 Z2725 113),Z7099,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4242 u79 79),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1240,(R (R Z5372 u29 29) u93 93),Z1240,Z1240⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6320,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,Z7414,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z597 80),Z4574,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u126 (R u78 Z1561 78) 126),(R Z5527 u87 87),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u45 Z2309 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3101 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z989,(R (R Z5009 u29 29) u93 93),Z989,Z989⟩,⟨(R u107 Z1827 107),(R (R Z5713 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z6938,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3464,(R (R Z7681 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3821,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1136,(R Z5276 u79 79),Z1136,Z1136⟩,⟨Z2035,Z5853,Z2035,Z2035⟩,⟨Z2770,Z7189,Z2770,Z2770⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4348,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u26 Z1315 26),Z5408,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2214 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),Z7439,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4929 u79 79),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5552 u87 87),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6811,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(R Z7588 u28 28),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨Z1020,Z5031,Z1020,Z1020⟩,⟨Z1864,(R (R Z5732 u29 29) u93 93),Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z6971,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3524,Z7719,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7739 u28 28),(R u1 Z8 1)⟩,⟨Z1026,Z5038,Z1026,Z1026⟩,⟨Z1873,(R (R Z5738 u29 29) u93 93),Z1873,Z1873⟩,⟨Z2640,Z6976,Z2640,Z2640⟩⟩,⟨⟨Z176,Z3830,Z176,Z176⟩,⟨Z1143,(R Z5281 u79 79),Z1143,Z1143⟩,⟨Z2046,Z5867,Z2046,Z2046⟩,⟨(R u126 Z2775 126),Z7194,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4358,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1326 26),(R Z5422 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2225 43),Z6460,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2949,(R Z7447 u28 28),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z705 78),(R Z4934 u79 79),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1627,(R Z5560 u87 87),Z1627,Z1627⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6823,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,Z7783,(R u65 Z34 65)⟩,⟨Z1046,(R Z5207 u79 79),Z1046,Z1046⟩,⟨Z1890,Z5760,Z1890,Z1890⟩,⟨Z2666,Z7004,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1162,(R Z5300 u79 79),Z1162,Z1162⟩,⟨(R u8 Z2062 8),Z6072,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2818,Z7239,Z2818,Z2818⟩⟩,⟨⟨Z500,Z4487,Z500,Z500⟩,⟨Z1399,(R (R Z5461 u29 29) u93 93),Z1399,Z1399⟩,⟨Z2242,(R (R (R Z6568 u28 28) u64 64) u128 128),Z2242,Z2242⟩,⟨(R u43 Z3015 43),Z7475,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4960,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5580 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6860,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,(R (R Z7629 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R (R Z7816 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1102,(R (R Z5229 u79 79) u87 87),Z1102,Z1102⟩,⟨Z1967,Z5785,Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z7041,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z4212 u29 29) u79 79) u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1212,(R Z5337 u87 87),Z1212,Z1212⟩,⟨Z2089,(R (R Z6230 u64 64) u128 128),Z2089,Z2089⟩,⟨Z2847,Z7399,Z2847,Z2847⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4540 u29 29) u93 93),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1458,Z5494,Z1458,Z1458⟩,⟨(R u107 Z2274 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7512 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z958,Z4995,Z958,Z958⟩,⟨Z1778,Z5686,Z1778,Z1778⟩,⟨(R u49 Z2527 49),Z6905,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3395,(R (R Z7659 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R (R Z7851 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1124,(R (R (R Z5262 u29 29) u79 79) u93 93),Z1124,Z1124⟩,⟨(R Z1995 u110 110),Z5828,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2746,Z7120,Z2746,Z2746⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4276,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5378,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2176,(R (R Z6346 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2876,(R (R Z7422 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z607,Z4624,Z607,Z607⟩,⟨Z1579,(R (R (R Z5536 u29 29) u87 87) u93 93),Z1579,Z1579⟩,⟨(R u109 Z2321 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3117 45),Z7570,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z996,Z5015,Z996,Z996⟩,⟨Z1840,(R (R Z5719 u29 29) u93 93),Z1840,Z1840⟩,⟨(R u49 Z2576 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R Z7688 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7757 u28 28),(R u65 Z21 65)⟩,⟨Z1030,Z5044,Z1030,Z1030⟩,⟨Z1878,(R (R Z5743 u29 29) u93 93),Z1878,Z1878⟩,⟨Z2648,Z6983,Z2648,Z2648⟩⟩,⟨⟨Z187,Z3859,Z187,Z187⟩,⟨Z1147,(R Z5286 u79 79),Z1147,Z1147⟩,⟨Z2050,(R Z5992 u28 28),Z2050,Z2050⟩,⟨(R u126 Z2780 126),Z7204,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4384 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1382 u28 28),(R Z5426 u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2229 107),Z6478,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2975,(R (R (R Z7452 u28 28) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u78 Z714 78),Z4942,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5565 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6834,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3236 u64 64),Z7603,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R (R Z7793 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5213 u79 79),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u109 Z1924 109),Z5765,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,Z7010,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),(R Z4056 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1166,(R Z5306 u79 79),Z1166,Z1166⟩,⟨Z2066,(R (R Z6100 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2830,(R Z7249 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4516 u29 29) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1409,Z5474,Z1409,Z1409⟩,⟨(R u43 Z2246 43),Z6586,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3031 107),(R (R Z7485 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4965,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,(R (R Z5654 u29 29) u93 93),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6869,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,Z7635,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z7823,(R u65 Z70 65)⟩,⟨Z1106,(R (R Z5234 u79 79) u87 87),Z1106,Z1106⟩,⟨Z1973,Z5795,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z7069,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,(R Z4224 u79 79),Z300,Z300⟩,⟨(R u8 Z1217 8),(R (R Z5364 u29 29) u93 93),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2099 u72 72),Z6302,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2856,Z7405,Z2856,Z2856⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4544 u29 29) u93 93),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1462 u90 90),Z5499,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2278 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3087,(R Z7526 u28 28),Z3087,Z3087⟩⟩,⟨⟨Z971,(R (R Z5002 u29 29) u93 93),Z971,Z971⟩,⟨Z1782,Z5697,Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z6913,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3434,(R (R Z7672 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,(R (R (R Z5267 u29 29) u79 79) u93 93),Z1128,Z1128⟩,⟨Z2018,Z5836,Z2018,Z2018⟩,⟨Z2757,Z7141,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z359 8),Z4312,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5386,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2201,Z6384,Z2201,Z2201⟩,⟨Z2885,Z7429,Z2885,Z2885⟩⟩,⟨⟨Z611,(R Z4921 u79 79),Z611,Z611⟩,⟨Z1589,(R (R (R Z5541 u29 29) u87 87) u93 93),Z1589,Z1589⟩,⟨(R u109 Z2325 109),Z6785,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7577 u64 64) u128 128),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z1005,Z5021,Z1005,Z1005⟩,⟨Z1851,(R (R Z5724 u29 29) u93 93),Z1851,Z1851⟩,⟨(R u113 Z2603 113),Z6962,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3500,(R Z7695 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R (R (R Z7768 u28 28) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1034,Z5051,Z1034,Z1034⟩,⟨Z1882,(R (R Z5749 u29 29) u93 93),Z1882,Z1882⟩,⟨Z2652,(R Z6992 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z191,Z3863,Z191,Z191⟩,⟨Z1152,(R Z5291 u79 79),Z1152,Z1152⟩,⟨Z2054,Z6044,Z2054,Z2054⟩,⟨Z2795,Z7223,Z2795,Z2795⟩⟩,⟨⟨Z463,(R (R Z4469 u29 29) u93 93),Z463,Z463⟩,⟨Z1388,Z5451,Z1388,Z1388⟩,⟨(R u107 Z2234 107),Z6498,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2989 126),Z7457,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4946,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1656,(R Z5569 u87 87),Z1656,Z1656⟩,⟨(R u80 Z2479 80),Z6849,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3255,Z7612,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,Z7798,(R u1 Z42 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5218 u79 79),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1939,Z5770,Z1939,Z1939⟩,⟨Z2674,(R (R Z7021 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z244,(R (R Z4080 u29 29) u93 93),Z244,Z244⟩,⟨Z1201,(R (R Z5316 u29 29) u93 93),Z1201,Z1201⟩,⟨Z2076,(R Z6132 u28 28),Z2076,Z2076⟩,⟨(R Z2837 u87 87),(R (R (R Z7256 u28 28) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4524 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1444,Z5478,Z1444,Z1444⟩,⟨(R u43 Z2250 43),(R (R Z6599 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3041 107),Z7492,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z906,(R Z4972 u87 87),Z906,Z906⟩,⟨Z1768,(R (R Z5658 u29 29) u93 93),Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,(R Z7643 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,Z7837,(R u1 Z89 1)⟩,⟨Z1110,(R Z5250 u79 79),Z1110,Z1110⟩,⟨Z1981,Z5804,Z1981,Z1981⟩,⟨(R u113 Z2718 113),Z7086,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4236 u79 79),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1221 8),(R (R Z5368 u29 29) u93 93),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6314,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2864 u64 64),Z7411,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 Z592 80),Z4562,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u26 Z1530 26),(R Z5522 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2306 45),Z6719,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3098,(R (R Z7538 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z5006 u29 29) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1815 107),(R (R Z5710 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z6935,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,(R (R Z7677 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z150,Z3817,Z150,Z150⟩,⟨Z1133,(R Z5271 u79 79),Z1133,Z1133⟩,⟨Z2025,Z5846,Z2025,Z2025⟩,⟨Z2763,Z7152,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z366 8),Z4334,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1312 26),Z5394,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2206 u110 110),Z6426,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z2891 u128 128),Z7435,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4926 u29 29) u79 79) u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1605,(R Z5547 u87 87),Z1605,Z1605⟩,⟨(R u45 Z2330 45),Z6795,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3191 126),Z7584,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z1017,Z5026,Z1017,Z1017⟩,⟨Z1859,(R (R Z5728 u29 29) u93 93),Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z6967,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3517,(R (R Z7704 u64 64) u128 128),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,Z7776,(R u65 Z29 65)⟩,⟨Z1038,(R Z5198 u79 79),Z1038,Z1038⟩,⟨Z1886,Z5755,Z1886,Z1886⟩,⟨Z2662,(R (R (R Z7000 u28 28) u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1156,(R Z5295 u79 79),Z1156,Z1156⟩,⟨(R u8 Z2058 8),(R Z6064 u28 28),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2809,Z7233,Z2809,Z2809⟩⟩,⟨⟨Z489,Z4476,Z489,Z489⟩,⟨Z1392,(R (R Z5457 u29 29) u93 93),Z1392,Z1392⟩,⟨(R u107 Z2238 107),(R Z6552 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),Z7464,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4954,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u80 Z1663 80),(R Z5574 u87 87),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u49 Z2505 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3262 u128 128),Z7618,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,Z7805,(R u65 Z62 65)⟩,⟨Z1098,(R (R Z5225 u79 79) u87 87),Z1098,Z1098⟩,⟨Z1959,Z5776,Z1959,Z1959⟩,⟨Z2678,(R (R Z7030 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z263 8),(R Z4194 u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1207 8),(R Z5332 u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2081,Z6174,Z2081,Z2081⟩,⟨Z2841,(R (R Z7271 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4532 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1448,Z5487,Z1448,Z1448⟩,⟨(R u107 Z2270 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3047,Z7504,Z3047,Z3047⟩⟩,⟨⟨Z932,(R Z4978 u87 87),Z932,Z932⟩,⟨Z1772,Z5676,Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z6889,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3380,Z7652,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R (R Z7845 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1114,(R (R (R Z5258 u29 29) u79 79) u93 93),Z1114,Z1114⟩,⟨(R Z1990 u110 110),Z5815,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2726 113),Z7103,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4244 u79 79),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1242,Z5373,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6326,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,Z7415,Z2869,Z2869⟩⟩,⟨⟨Z599,Z4576,Z599,Z599⟩,⟨(R u126 (R u78 Z1565 78) 126),(R (R (R Z5532 u29 29) u87 87) u93 93),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u45 Z2310 45),Z6736,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3102,(R (R Z7566 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z990,(R (R Z5011 u29 29) u93 93),Z990,Z990⟩,⟨(R u107 Z1828 107),(R (R Z5714 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z6940,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,Z7682,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3825,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1137,(R Z5277 u79 79),Z1137,Z1137⟩,⟨Z2038,Z5857,Z2038,Z2038⟩,⟨(R u126 Z2771 126),Z7190,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4350,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1316 26),Z5414,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2221 43),Z6450,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),Z7442,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4930 u79 79),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R Z5555 u87 87),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6812,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R Z7589 u28 28),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨Z1021,Z5032,Z1021,Z1021⟩,⟨Z1866,(R (R Z5733 u29 29) u93 93),Z1866,Z1866⟩,⟨Z2626,(R Z6972 u28 28),Z2626,Z2626⟩,⟨Z3525,(R (R Z7729 u64 64) u128 128),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R (R (R Z7740 u28 28) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1027,Z5039,Z1027,Z1027⟩,⟨Z1875,(R (R Z5739 u29 29) u93 93),Z1875,Z1875⟩,⟨Z2645,Z6978,Z2645,Z2645⟩⟩,⟨⟨Z177,Z3831,Z177,Z177⟩,⟨Z1144,(R Z5282 u79 79),Z1144,Z1144⟩,⟨Z2047,Z5972,Z2047,Z2047⟩,⟨Z2776,Z7196,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4378 u29 29) u87 87) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1327 26),(R Z5423 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2226 107),Z6462,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u26 Z2956 26),(R Z7448 u28 28),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4936 u79 79),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5561 u87 87),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6824,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3232 u64 64),Z7599,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3654,(R (R Z7786 u64 64) u128 128),Z35⟩,⟨Z1065,(R (R Z5208 u79 79) u87 87),Z1065,Z1065⟩,⟨(R u45 Z1892 45),Z5761,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2667,Z7005,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1163,(R Z5302 u79 79),Z1163,Z1163⟩,⟨Z2063,Z6088,Z2063,Z2063⟩,⟨Z2819,Z7246,Z2819,Z2819⟩⟩,⟨⟨(R u78 Z503 78),Z4494,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1403,(R (R Z5463 u29 29) u93 93),Z1403,Z1403⟩,⟨(R u43 Z2243 43),Z6572,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3016 43),(R (R Z7478 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4961,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5581 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3322,(R (R Z7631 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R (R Z7817 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5230 u79 79) u87 87),Z1103,Z1103⟩,⟨Z1969,Z5789,Z1969,Z1969⟩,⟨(R u49 Z2688 49),Z7044,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4214 u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u8 Z1213 8),(R Z5339 u87 87),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2092,(R (R Z6232 u64 64) u128 128),Z2092,Z2092⟩,⟨Z2850,Z7400,Z2850,Z2850⟩⟩,⟨⟨Z565,(R (R Z4541 u29 29) u93 93),Z565,Z565⟩,⟨Z1459,Z5495,Z1459,Z1459⟩,⟨(R u107 Z2275 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7513,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z959,Z4996,Z959,Z959⟩,⟨Z1779,Z5687,Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z6908,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3399,Z7661,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1125,(R (R (R Z5263 u29 29) u79 79) u93 93),Z1125,Z1125⟩,⟨Z1996,Z5831,Z1996,Z1996⟩,⟨Z2750,(R Z7129 u28 28),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z354 8),Z4278,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5382,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2177,(R (R Z6348 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2878,Z7423,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z608 80),Z4630,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1580,(R (R (R Z5537 u29 29) u87 87) u93 93),Z1580,Z1580⟩,⟨(R u109 Z2322 109),Z6779,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3119 45),Z7571,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z999,Z5017,Z999,Z999⟩,⟨Z1847,(R (R Z5720 u29 29) u93 93),Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6959,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z7689 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R (R (R Z7758 u28 28) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1031,Z5046,Z1031,Z1031⟩,⟨Z1879,(R (R Z5744 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2649,Z6984,Z2649,Z2649⟩⟩,⟨⟨(R Z188 u72 72),Z3860,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1149,(R Z5287 u79 79),Z1149,Z1149⟩,⟨Z2051,Z6018,Z2051,Z2051⟩,⟨Z2783,(R (R Z7214 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z455,(R Z4408 u87 87),Z455,Z455⟩,⟨(R Z1383 u28 28),(R (R Z5443 u29 29) u93 93),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2230 107),Z6480,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z2978 126),Z7453,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4943,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5566 u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6839 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3237,(R (R Z7604 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R (R Z7795 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5214 u79 79),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 Z1925 109),Z5767,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2671,Z7012,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,(R Z5307 u79 79),Z1167,Z1167⟩,⟨(R u8 Z2067 8),Z6110,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2834,(R Z7251 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4518 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1410,Z5475,Z1410,Z1410⟩,⟨(R u43 Z2247 43),Z6588,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3033 107),(R (R Z7487 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4968 u29 29) u87 87) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,(R (R Z5655 u29 29) u93 93),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z6870,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,Z7638,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,Z7833,(R u65 Z71 65)⟩,⟨Z1107,(R (R (R Z5247 u29 29) u79 79) u93 93),Z1107,Z1107⟩,⟨Z1975,Z5797,Z1975,Z1975⟩,⟨(R u113 Z2712 113),Z7073,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4229 u79 79),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u8 Z1218 8),(R (R Z5365 u29 29) u93 93),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2100 u72 72),Z6304,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2859,Z7406,Z2859,Z2859⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4550 u29 29) u93 93),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1463 u90 90),Z5503,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u45 Z2299 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3092,(R (R (R Z7530 u28 28) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z982,(R (R Z5003 u29 29) u93 93),Z982,Z982⟩,⟨Z1784,Z5701,Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3436,Z7673,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,⟨Z1130,(R Z5268 u79 79),Z1130,Z1130⟩,⟨Z2020,Z5839,Z2020,Z2020⟩,⟨(R Z2759 u62 62),(R (R Z7144 u64 64) u128 128),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u8 Z360 8),Z4322,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5387,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R Z2202 u110 110),(R (R Z6400 u64 64) u128 128),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2887 u128 128),Z7430,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z615,(R Z4922 u79 79),Z615,Z615⟩,⟨Z1590,(R Z5543 u87 87),Z1590,Z1590⟩,⟨(R u109 Z2326 109),Z6788,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3143 109),Z7579,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1008,Z5022,Z1008,Z1008⟩,⟨Z1853,(R (R Z5725 u29 29) u93 93),Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6963,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3501,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7772,(R u65 Z26 65)⟩,⟨Z1035,Z5053,Z1035,Z1035⟩,⟨Z1883,(R (R Z5751 u29 29) u93 93),Z1883,Z1883⟩,⟨Z2659,(R Z6993 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R Z192 u72 72),Z3864,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1153,(R Z5292 u79 79),Z1153,Z1153⟩,⟨Z2055,Z6054,Z2055,Z2055⟩,⟨Z2796,(R (R Z7226 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4470 u29 29) u93 93),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1389,(R (R Z5454 u29 29) u93 93),Z1389,Z1389⟩,⟨(R u107 Z2235 107),Z6502,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2996 u90 90),Z7459,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4949,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u80 Z1657 80),(R Z5571 u87 87),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6850,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨(R Z3258 u128 128),Z7613,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R (R Z7802 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1095,(R Z5219 u79 79),Z1095,Z1095⟩,⟨Z1943,Z5771,Z1943,Z1943⟩,⟨Z2675,Z7023,Z2675,Z2675⟩⟩,⟨⟨Z247,Z4110,Z247,Z247⟩,⟨Z1203,Z5324,Z1203,Z1203⟩,⟨Z2077,Z6134,Z2077,Z2077⟩,⟨(R Z2838 u87 87),Z7257,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4526 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1445,Z5480,Z1445,Z1445⟩,⟨(R u43 Z2251 43),(R (R Z6600 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3042 107),(R (R Z7500 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z922,(R Z4973 u87 87),Z922,Z922⟩,⟨Z1769,(R (R Z5659 u29 29) u93 93),Z1769,Z1769⟩,⟨(R u113 Z2518 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3372,(R Z7647 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R (R Z7839 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1111,(R Z5251 u79 79),Z1111,Z1111⟩,⟨Z1982,Z5807,Z1982,Z1982⟩,⟨(R u113 Z2719 113),Z7087,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4238 u79 79),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1223,(R (R Z5369 u29 29) u93 93),Z1223,Z1223⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6316,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2865 u64 64),Z7412,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z593,Z4570,Z593,Z593⟩,⟨(R u78 Z1559 78),(R Z5523 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2307 45),Z6722,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3099 u128 128),Z7541,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z986,(R (R Z5007 u29 29) u93 93),Z986,Z986⟩,⟨(R u107 Z1818 107),(R (R Z5711 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R Z6936 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,Z7678,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3818,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1134,(R Z5273 u79 79),Z1134,Z1134⟩,⟨Z2028,Z5847,Z2028,Z2028⟩,⟨(R u126 Z2768 126),(R (R Z7157 u64 64) u128 128),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u8 Z369 8),Z4338,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u26 Z1313 26),Z5399,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2212 43),Z6428,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u128 128),Z7436,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4927 u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z5548 u87 87),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u45 Z2331 45),Z6801,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 Z3193 126),Z7585,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z1018,Z5028,Z1018,Z1018⟩,⟨Z1862,(R (R Z5729 u29 29) u93 93),Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6969,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3519,Z7707,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,Z7777,(R u65 Z30 65)⟩,⟨Z1039,(R Z5199 u79 79),Z1039,Z1039⟩,⟨Z1887,Z5756,Z1887,Z1887⟩,⟨Z2663,Z7001,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1159,(R Z5297 u79 79),Z1159,Z1159⟩,⟨(R u8 Z2059 8),Z6066,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2810,Z7234,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z492 78),Z4482,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1394,(R (R Z5458 u29 29) u93 93),Z1394,Z1394⟩,⟨(R u107 Z2239 107),(R Z6554 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3007 43),(R (R Z7467 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4955 u29 29) u93 93),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u80 Z1668 80),(R Z5576 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2506 113),Z6856,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,Z7619,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R (R Z7807 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1099,(R (R Z5226 u79 79) u87 87),Z1099,Z1099⟩,⟨Z1962,Z5778,Z1962,Z1962⟩,⟨Z2679,(R (R Z7033 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R Z272 u14 14),(R Z4196 u79 79),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u8 Z1209 8),(R Z5333 u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2083,Z6190,Z2083,Z2083⟩,⟨Z2843,(R (R Z7282 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4534 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1449,Z5488,Z1449,Z1449⟩,⟨(R u107 Z2271 107),(R (R Z6670 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3052,Z7507,Z3052,Z3052⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4991 u29 29) u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1774,Z5677,Z1774,Z1774⟩,⟨(R u49 Z2524 49),Z6895,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,Z7653,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R (R Z7847 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1115,(R (R (R Z5259 u29 29) u79 79) u93 93),Z1115,Z1115⟩,⟨(R Z1991 u110 110),Z5818,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2731,Z7110,Z2731,Z2731⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4252 u79 79),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1245,Z5374,Z1245,Z1245⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6328,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,Z7417,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z602 80),Z4606,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1572,(R (R (R Z5533 u29 29) u87 87) u93 93),Z1572,Z1572⟩,⟨(R u45 Z2311 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3103 u128 128),Z7567,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z992,Z5012,Z992,Z992⟩,⟨(R u107 Z1830 107),(R (R Z5716 u29 29) u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),Z6941,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R (R Z7684 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z161,Z3826,Z161,Z161⟩,⟨Z1138,(R Z5278 u79 79),Z1138,Z1138⟩,⟨Z2041,Z5859,Z2041,Z2041⟩,⟨Z2772,Z7191,Z2772,Z2772⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4352,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1317 26),Z5416,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2222 43),(R Z6454 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4931 u79 79),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R (R Z1623 u79 79) u87 87),(R Z5556 u87 87),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6813,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),(R Z7593 u28 28),(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨Z1022,Z5033,Z1022,Z1022⟩,⟨Z1867,(R (R Z5734 u29 29) u93 93),Z1867,Z1867⟩,⟨Z2628,Z6973,Z2628,Z2628⟩,⟨Z3536,(R (R Z7732 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33489 ok33489)
