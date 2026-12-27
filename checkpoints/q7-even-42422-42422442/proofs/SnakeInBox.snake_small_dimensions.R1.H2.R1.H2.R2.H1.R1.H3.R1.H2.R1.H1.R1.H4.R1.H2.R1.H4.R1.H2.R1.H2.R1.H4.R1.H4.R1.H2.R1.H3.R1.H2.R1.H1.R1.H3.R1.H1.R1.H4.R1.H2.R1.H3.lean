import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s19754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354475475040) (lf 57349) (lf 57349)) (node (lf 129205167038635) (lf 1044938476770623496) (lf 129205167038635) (lf 129205167038635)) (lf 6510321693) (lf 3244397)) (node (node (lf 110512261243017) (lf 1117005967889383454) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015642841239) (lf 792723704303091732) (lf 105015642841239) (lf 105015642841239)) (lf 16577781927) (lf 107214598815774)) (node (node (lf 88520417976457) (lf 16643620910) (lf 88520417976457) (lf 88520417976457)) (node (lf 8560262142083443769540) (lf 792727003911766052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584211025) (lf 16644595788)) (node (node (lf 88521357615247) (lf 1117024664016519264) (lf 88521357615247) (lf 88521357615247)) (node (lf 123709085524113) (lf 1071984267280367720) (lf 123709085524113) (lf 123709085524113)) (lf 3211529) (lf 1117009265484791824))) (node (node (node (lf 1089541) (lf 131948911902748) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 792723703766220812) (lf 95119232770189) (lf 95119232770189)) (lf 123709555343520) (lf 107212047761424)) (node (node (lf 1155085) (lf 131953610522736) (lf 1155085) (lf 1155085)) (node (lf 105015911276715) (lf 747687708834709540) (lf 105015911276715) (lf 105015911276715)) (lf 136904835670185) (lf 107213926809644)) (node (node (lf 12013756563) (lf 136352865108040) (lf 12013756563) (lf 12013756563)) (node (lf 100344237589254090412032012) (lf 1098981674178215972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1085498367919587536) (lf 711647907975233552)) (node (node (lf 123156108132504) (lf 1062965520469164052) (lf 123156108132504) (lf 123156108132504)) (lf 102762974726248130400632900) (lf 3359007) (lf 86871619764254))) (node (node (node (lf 13221798021) (lf 131948912148508) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 1044938477039058956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1990819) (lf 13087719576)) (node (node (lf 43433863553039) (lf 927836086473179180) (lf 43433863553039) (lf 43433863553039)) (node (lf 1613893) (lf 96768433061930) (lf 1613893) (lf 1613893)) (lf 15772246187) (lf 116561319460910)) (node (node (lf 10671546515) (lf 1117009268303364154) (lf 10671546515) (lf 10671546515)) (node (lf 936862535504150670) (lf 882808892466692138) (lf 936862535504150670) (lf 936862535504150670)) (lf 16712130791) (lf 900812294115098640)) (node (node (lf 1026915284316102818) (lf 1098994318964588586) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 2023635) (lf 3547567) (lf 1080958478770372652))) (node (node (node (lf 1188959098322862084) (lf 100066161704990) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816619585683) (lf 846770197963816974) (lf 102816619585683) (lf 102816619585683)) (lf 16443613413) (lf 13086605340)) (node (node (lf 44531361898509) (lf 8265069181109560524844) (lf 44531361898509) (lf 44531361898509)) (node (lf 57729796874309) (lf 1044932980823097394) (lf 57729796874309) (lf 57729796874309)) (lf 13503521126143666995278) (lf 16644595894)) (node (node (lf 3959676955) (lf 1080977167783411788) (lf 3959676955) (lf 3959676955)) (node (lf 62127843418185) (lf 1044938479589195826) (lf 62127843418185) (lf 62127843418185)) (lf 16443613373) (lf 7822257235954015617040)) (node (node (lf 128104984289447) (lf 738678308946083848) (lf 128104984289447) (lf 128104984289447)) (lf 15101272217) (lf 3424597) (lf 954873082366558280)))) (node (node (node (node (lf 1335429) (lf 927828389891653660) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 846754804666581004) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 15101305045) (lf 3457393)) (node (node (lf 7379454317793767399556) (lf 1117015863494180894) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105015642742935) (lf 9002749779680795328532) (lf 105015642742935) (lf 105015642742935)) (lf 13282160193960349040712) (lf 927831144039825438)) (node (node (lf 114909770817677) (lf 1008922871206674478) (lf 114909770817677) (lf 114909770817677)) (node (lf 8560262142083443769480) (lf 103365905514532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7584161873) (lf 1008922875703066708)) (node (node (lf 105014166282383) (lf 950349690724188172) (lf 105014166282383) (lf 105014166282383)) (node (lf 1008921229322158224) (lf 1071971073275052112) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293453) (lf 10200924188))) (node (node (node (lf 4630585349) (lf 113261912113180) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 792727002301153292) (lf 97318390243469) (lf 97318390243469)) (lf 1892581) (lf 954852740864573456)) (node (node (lf 42334217805837) (lf 927843789094633530) (lf 42334217805837) (lf 42334217805837)) (node (lf 855786745484361882) (lf 882795697656070180) (lf 855786745484361882) (lf 855786745484361882)) (lf 9150634525732254580904) (lf 954870334929666092)) (node (node (lf 117108257235091) (lf 954876382914707534) (lf 117108257235091) (lf 117108257235091)) (node (lf 100949364644900102929465414) (lf 103365905530918) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1990771) (lf 79169937702928)) (node (node (lf 319523) (lf 116010289233956) (lf 319523) (lf 319523)) (lf 9003002018649834406084) (lf 3178789) (lf 1080950782188978206))) (node (node (node (lf 2617368583) (lf 136353266909212) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810447) (lf 8707800028486463782924) (lf 61026049810447) (lf 61026049810447)) (lf 7315726437) (lf 13087473740)) (node (node (lf 87420906365067) (lf 1008906383632629804) (lf 87420906365067) (lf 87420906365067)) (node (lf 117111478853765) (lf 1044928582776586282) (lf 117111478853765) (lf 117111478853765)) (lf 13429734148749317144652) (lf 131954482479150)) (node (node (lf 84122774184073) (lf 1008916274136842312) (lf 84122774184073) (lf 84122774184073)) (node (lf 1712209) (lf 1071960076816597034) (lf 1712209) (lf 1712209)) (lf 2023655) (lf 774698303832293392)) (node (node (lf 1368103) (lf 129756533489772) (lf 1368103) (lf 1368103)) (lf 2023575) (lf 3408201) (lf 10201169966))) (node (node (node (lf 1188989885118226436) (lf 927841589400289310) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1089973376620322978) (lf 936852086116188174) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 16443547813) (lf 109964249595932)) (node (node (lf 1225023080250851340) (lf 1117009267363840044) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 99135754527527676485877828) (lf 129754989854828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16175194347) (lf 1080971125435793466)) (node (node (lf 12550627467) (lf 136353669611596) (lf 12550627467) (lf 12550627467)) (node (lf 62127843418129) (lf 114361961513040) (lf 62127843418129) (lf 62127843418129)) (lf 16376496316) (lf 8265042144118633463824)) (node (node (lf 128104447385737) (lf 103364831543304) (lf 128104447385737) (lf 128104447385737)) (lf 9150593986187708924056) (lf 3408225) (lf 113259898847308)))) (node (node (node (node (lf 1335431) (lf 11274911772) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 765699906978791436) (lf 24741897609229) (lf 24741897609229)) (lf 778319) (lf 3187075)) (node (node (lf 10403029131) (lf 1080958479844114476) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974220062870) (lf 801737500627714068) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 136905372803303) (lf 1080971123556745246)) (node (node (lf 114910844690577) (lf 136354475016238) (lf 114910844690577) (lf 114910844690577)) (node (lf 13893197963) (lf 7674647265562168016932) (lf 13893197963) (lf 13893197963)) (lf 132507192107185) (lf 136353670520916)) (node (node (lf 855771900802187414) (lf 116011094343692) (lf 855771900802187414) (lf 855771900802187414)) (lf 1080987069898621072) (lf 3408145) (lf 113259898847260))) (node (node (node (lf 10000343173) (lf 1008908577555300380) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 103365905317900) (lf 130304007577741) (lf 130304007577741)) (lf 1876131) (lf 1080971122617221136)) (node (node (lf 774698310208405636) (lf 116559507521612) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819325111) (lf 1098968479770247204) (lf 12819325111) (lf 12819325111)) (lf 7449976939) (lf 1080971124496269356)) (node (node (lf 954846693886673028) (lf 1080980471016194132) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 131405666967755) (lf 1044938478783889446) (lf 131405666967755) (lf 131405666967755)) (lf 16712114419) (lf 136349105750032)) (node (node (lf 1368227) (lf 950352991003951142) (lf 1368227) (lf 1368227)) (lf 729159) (lf 3326245) (lf 11275534412))) (node (node (node (lf 13355786375) (lf 136355548889116) (lf 13355786375) (lf 13355786375)) (node (lf 132503030833321) (lf 765699907113009166) (lf 132503030833321) (lf 132503030833321)) (lf 7852630117) (lf 123158389784672)) (node (node (lf 711647915559436422) (lf 1116994973712465964) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8412670170696942895236) (lf 12617908384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175177963) (lf 13087719500)) (node (node (lf 720660063086346376) (lf 1117005970707955784) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 44535523155985) (lf 1098976177425383474) (lf 44535523155985) (lf 44535523155985)) (lf 136905641238745) (lf 1116987275251908624)) (node (node (lf 819747502366670982) (lf 129756533588076) (lf 819747502366670982) (lf 819747502366670982)) (lf 5973385289) (lf 3457357) (lf 102266796441658))) (node (node (node (lf 110511187370119) (lf 136351656951838) (lf 110511187370119) (lf 110511187370119)) (node (lf 417813) (lf 8781587005880947834894) (lf 417813) (lf 417813)) (lf 7047274535) (lf 116559171977244)) (node (node (lf 97316511015053) (lf 116560447045678) (lf 97316511015053) (lf 97316511015053)) (node (lf 128106595147913) (lf 1044942876427747396) (lf 128106595147913) (lf 128106595147913)) (lf 16040943823) (lf 954873085252239432)) (node (node (lf 1279072873654468628) (lf 8265096221399022469198) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 62128917192721) (lf 936856487249707076) (lf 62128917192721) (lf 62128917192721)) (lf 16577847487) (lf 1008885487811264528)) (node (node (lf 8560081976655523119240) (lf 1062937482117349384) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1810643) (lf 3162467) (lf 16644243532)))) (node (node (node (node (lf 1597579) (lf 94561087356956) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 936836692819181580) (lf 97318390292645) (lf 97318390292645)) (lf 123709890896033) (lf 107212585435152)) (node (node (lf 11476787339) (lf 116559507521582) (lf 11476787339) (lf 11476787339)) (node (lf 105016045559963) (lf 9002812830075578630164) (lf 105016045559963) (lf 105016045559963)) (lf 136904835899561) (lf 107213927809068)) (node (node (lf 10134659219) (lf 136351925583930) (lf 10134659219) (lf 10134659219)) (node (lf 44535388872717) (lf 936852087592583204) (lf 44535388872717) (lf 44535388872717)) (lf 132507057856721) (lf 136355549306992)) (node (node (lf 123705863954585) (lf 116010289053710) (lf 123705863954585) (lf 123705863954585)) (lf 1990867) (lf 3391773) (lf 16644243484))) (node (node (node (lf 11074117765) (lf 1080973869248479260) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 846774595876175884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1990891) (lf 13087473692)) (node (node (lf 1171471) (lf 136353267646542) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 103365234393126) (lf 565315) (lf 565315)) (lf 15906726091) (lf 107214866432046)) (node (node (lf 10268893331) (lf 136355549462640) (lf 10268893331) (lf 10268893331)) (node (lf 131405666967695) (lf 103365905563690) (lf 131405666967695) (lf 131405666967695)) (lf 16443547861) (lf 7379409277394614468624)) (node (node (lf 10773348923200854310916) (lf 116011094589482) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1777863) (lf 3162411) (lf 94568200912940))) (node (node (node (lf 11208417415) (lf 774706000413687838) (lf 11208417415) (lf 11208417415)) (node (lf 131953275011240) (lf 936836692953399310) (lf 131953275011240) (lf 131953275011240)) (lf 15906709733) (lf 89620801110044)) (node (node (lf 927828394321764486) (lf 8855337969871575646252) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 13893181639) (lf 129754184548460) (lf 13893181639) (lf 13893181639)) (lf 15906676909) (lf 123158390030432)) (node (node (lf 972865490711117960) (lf 8855446071655795523656) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 62128917192783) (lf 129754989985900) (lf 62128917192783) (lf 62128917192783)) (lf 1121531563521933528) (lf 136349105897488)) (node (node (lf 97318121824421) (lf 720652915320127496) (lf 97318121824421) (lf 97318121824421)) (lf 16711885013) (lf 3457359) (lf 131953610391664))) (node (node (node (lf 92919001325701) (lf 8855337962174994251806) (lf 92919001325701) (lf 92919001325701)) (node (lf 303125) (lf 96767761874964) (lf 303125) (lf 303125)) (lf 15638257863) (lf 16644595740)) (node (node (lf 114908697059465) (lf 136351924568110) (lf 114908697059465) (lf 114908697059465)) (node (lf 128106595131529) (lf 1062977066146562152) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946281) (lf 116559171977292)) (node (node (lf 10551960965571011592206) (lf 1117015866715406414) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 132506252353743) (lf 1044949475376562256) (lf 132506252353743) (lf 132506252353743)) (lf 16510730430) (lf 8855364976076177129488)) (node (node (lf 1400875) (lf 103365905285128) (lf 1400875) (lf 1400875)) (lf 1728667) (lf 3309929) (lf 1008922874964869204))))) (node (node (node (node (node (lf 1106053) (lf 136355549216880) (lf 1106053) (lf 1106053)) (node (lf 129204227498123) (lf 1062952875280138248) (lf 129204227498123) (lf 129204227498123)) (lf 6241820749) (lf 3342701)) (node (node (lf 7379382255801213173892) (lf 8265096195010743402526) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 135802505322675) (lf 6567779561946705330196) (lf 135802505322675) (lf 135802505322675)) (lf 15503777959) (lf 900809546275553310)) (node (node (lf 97316510998665) (lf 954876376337989678) (lf 97316510998665) (lf 97316510998665)) (node (lf 7969930299079227113608) (lf 846770199440212004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7584194665) (lf 954876381639639118)) (node (node (lf 105014166282395) (lf 950352988990685192) (lf 105014166282395) (lf 105014166282395)) (node (lf 132505178546321) (lf 1099005865044639848) (lf 132505178546321) (lf 132505178546321)) (lf 3293449) (lf 8855446040869469945872))) (node (node (node (lf 872488965) (lf 16643375132) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 846766899294666764) (lf 130303739125925) (lf 130303739125925)) (lf 843877) (lf 878304191582781456)) (node (node (lf 24740957921293) (lf 16644489384) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015911211163) (lf 765702107344224292) (lf 105015911211163) (lf 105015911211163)) (lf 9150666052579048063176) (lf 94568939356204)) (node (node (lf 7748434236364146507923) (lf 116560447045708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100344827939109294114947084) (lf 8707800041680603316260) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1085498367919587504) (lf 79167924437008)) (node (node (lf 123156108132496) (lf 116009483894820) (lf 123156108132496) (lf 123156108132496)) (lf 102762089264516544363790356) (lf 3408159) (lf 927828394858102814))) (node (node (node (lf 1105927) (lf 16643620892) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 1062952875548573708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1597603) (lf 102265521373242)) (node (node (lf 43433863667727) (lf 1008900880973807660) (lf 43433863667727) (lf 43433863667727)) (node (lf 46734412161093) (lf 103365502828586) (lf 46734412161093) (lf 46734412161093)) (lf 1071986469458493610) (lf 123156241842222)) (node (node (lf 12282224791) (lf 1117015865373229114) (lf 12282224791) (lf 12282224791)) (node (lf 1071971074416656526) (lf 936852087995236394) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16712130743) (lf 92368641032208)) (node (node (lf 8412490009117514285188) (lf 116010423550002) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1728663) (lf 3195205) (lf 136350985814060))) (node (node (node (lf 9740205138888510980100) (lf 954849988058660894) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 133602945163411) (lf 103365905334286) (lf 133602945163411) (lf 133602945163411)) (lf 15906676933) (lf 12215148572)) (node (node (lf 44531361898505) (lf 8855364991469339918380) (lf 44531361898505) (lf 44531361898505)) (node (lf 44535120437257) (lf 107764757299268) (lf 44535120437257) (lf 44535120437257)) (lf 13503521126143666995246) (lf 900827140340645946)) (node (node (lf 10671579283) (lf 136353266909260) (lf 10671579283) (lf 10671579283)) (node (lf 44535388905489) (lf 1062952878098710578) (lf 44535388905489) (lf 44535388905489)) (lf 16443482301) (lf 900799095412162576)) (node (node (lf 128104447402121) (lf 747685508200841224) (lf 128104447402121) (lf 128104447402121)) (lf 16711885001) (lf 3539285) (lf 1008916277895102536)))) (node (node (node (node (lf 1597573) (lf 1008893184392282140) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 792714907673067532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1843421) (lf 3482023)) (node (node (lf 1006739467) (lf 1117024659587334174) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322663) (lf 846767999343181844) (lf 135802505322663) (lf 135802505322663)) (lf 1621353597059760200) (lf 954852741804097566)) (node (node (lf 114910844559501) (lf 1080980466318344238) (lf 114910844559501) (lf 114910844559501)) (node (lf 8560262142083443753096) (lf 1062946280089419812) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13577312605488510992464) (lf 1008922877850550356)) (node (node (lf 105014032031887) (lf 950352989259120652) (lf 105014032031887) (lf 105014032031887)) (lf 1080978823360086160) (lf 3162383) (lf 12215058460))) (node (node (node (lf 2483134469) (lf 123157516910620) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 846770197829599244) (lf 130304007577765) (lf 130304007577765)) (lf 1925349) (lf 954870333050617872)) (node (node (lf 81000834017446539126980612) (lf 1008908582387449914) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685107373) (lf 936838893184614436) (lf 12685107373) (lf 12685107373)) (lf 9150666052579047833768) (lf 1008900885470511148)) (node (node (lf 117108257235077) (lf 1080977172481310798) (lf 117108257235077) (lf 117108257235077)) (node (lf 100948774286038799349235726) (lf 104466222465062) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16443662515) (lf 927820693310242832)) (node (node (lf 352291) (lf 950357388916310052) (lf 352291) (lf 352291)) (lf 8117540287063797563540) (lf 3195173) (lf 136350046289950))) (node (node (node (lf 9597689991) (lf 136353669611548) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 792714907807285262) (lf 61026049777679) (lf 61026049777679)) (lf 7852597349) (lf 113262785134670)) (node (node (lf 113809185431691) (lf 1080963977670688812) (lf 113809185431691) (lf 113809185431691)) (node (lf 1026937276696404162) (lf 1062942981286101034) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 13429734148749317144620) (lf 16644333614)) (node (node (lf 88520954929289) (lf 1080973869248512072) (lf 88520954929289) (lf 88520954929289)) (node (lf 44535523156041) (lf 8707800044979138199594) (lf 44535523156041) (lf 44535523156041)) (lf 2023607) (lf 819749699845455888)) (node (node (lf 10847144907794593103878) (lf 950373882530496562) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1108004269683425430) (lf 3424585) (lf 116558433779758))) (node (node (node (lf 84122371432583) (lf 954863187164561438) (lf 84122371432583) (lf 84122371432583)) (node (lf 1089971177395601554) (lf 1044938477173276686) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 15369543845) (lf 10939367452)) (node (node (lf 1225023080250851336) (lf 8855446056262632734764) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 99135754527527676485877768) (lf 130854501482606) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507192090831) (lf 136352529596474)) (node (node (lf 837756402512576650) (lf 1080987063388209228) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 62128917192777) (lf 127556101046376) (lf 62128917192777) (lf 62128917192777)) (lf 16376365244) (lf 8855337954478412857360)) (node (node (lf 128104984289417) (lf 882793497022201864) (lf 128104984289417) (lf 128104984289417)) (lf 761931) (lf 3440993) (lf 116558433779788)))) (node (node (node (node (lf 1597575) (lf 123156577386524) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 96767761809420) (lf 59926403964965) (lf 59926403964965)) (lf 778271) (lf 3219847)) (node (node (lf 11476770955) (lf 136350985945132) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 103365905383444) (lf 1531963) (lf 1531963)) (lf 136904835915945) (lf 136350381883422)) (node (node (lf 7674566190327676371080) (lf 136355548889134) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 15772246155) (lf 9002812838871671652388) (lf 15772246155) (lf 15772246155)) (lf 132507192074449) (lf 1080987068958376032)) (node (node (lf 855771900802187406) (lf 950367282910494732) (lf 855771900802187406) (lf 855771900802187406)) (lf 696403) (lf 3457297) (lf 116558433779740))) (node (node (node (lf 11074084997) (lf 1080966172666970140) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 104465416945676) (lf 103915460010125) (lf 103915460010125)) (lf 1925351) (lf 136350381768720)) (node (node (lf 94567664820362) (lf 131952670539852) (lf 94567664820362) (lf 94567664820362)) (node (lf 12819325087) (lf 765703206855852070) (lf 12819325087) (lf 12819325087)) (lf 7315742763) (lf 136350985904172)) (node (node (lf 116558232961156) (lf 136353670414420) (lf 116558232961156) (lf 116558232961156)) (node (lf 114912858300559) (lf 1062952877293404198) (lf 114912858300559) (lf 114912858300559)) (lf 16443662549) (lf 756691608480759824)) (node (node (lf 1400995) (lf 116011094556710) (lf 1400995) (lf 1400995)) (lf 729111) (lf 3162407) (lf 113260973195342))) (node (node (node (lf 10134610055) (lf 927833892818894878) (lf 10134610055) (lf 10134610055)) (node (lf 132503030833297) (lf 96767761825806) (lf 132503030833297) (lf 132503030833297)) (lf 7315693637) (lf 131954482806896)) (node (node (lf 7600770206283894702214) (lf 900814488574951468) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1026937276495052932) (lf 107763951992900) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906726061) (lf 113262785380430)) (node (node (lf 972865490711134356) (lf 8265096218100487585864) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 53331750412361) (lf 107764757430340) (lf 53331750412361) (lf 53331750412361)) (lf 1121531563521933528) (lf 954842291477266448)) (node (node (lf 1035927981128999074) (lf 950373883738456132) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 6510288969) (lf 3359055) (lf 113261912719438))) (node (node (node (lf 110512261111943) (lf 8855274911780210950174) (lf 110512261111943) (lf 110512261111943)) (node (lf 958515) (lf 738678309751390228) (lf 958515) (lf 958515)) (lf 7449927719) (lf 116561319460892)) (node (node (lf 114908697059469) (lf 131953610063918) (lf 114908697059469) (lf 114908697059469)) (node (lf 128107132035269) (lf 1062957274937262148) (lf 128107132035269) (lf 128107132035269)) (lf 16040911055) (lf 1080973874818842696)) (node (node (lf 1279072873654468620) (lf 8855392031758801862734) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 123709085573321) (lf 1044942878306795588) (lf 123709085573321) (lf 123709085573321)) (lf 2015470) (lf 1080943082922934288)) (node (node (lf 1044928033423917192) (lf 846766899026231304) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1810635) (lf 3178857) (lf 954876380901441614)))) (node (node (node (node (lf 1335443) (lf 100067101212700) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 1044923083876270092) (lf 97318390292621) (lf 97318390292621)) (lf 123709823844560) (lf 89619861569552)) (node (node (lf 13624270987) (lf 123156577386542) (lf 13624270987) (lf 13624270987)) (node (lf 103916399648939) (lf 936852086518841364) (lf 103916399648939) (lf 103916399648939)) (lf 136905372803273) (lf 11275624494)) (node (node (lf 10403094675) (lf 954873084379824200) (lf 10403094675) (lf 10403094675)) (node (lf 59928820162573) (lf 1044938478649671716) (lf 59928820162573) (lf 59928820162573)) (lf 132507057856689) (lf 136355549569136)) (node (node (lf 123705863954577) (lf 116011094360078) (lf 123705863954577) (lf 123705863954577)) (lf 1728659) (lf 3440925) (lf 100066162573342))) (node (node (node (lf 13221601413) (lf 136352864206876) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 104466222252044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1925315) (lf 107212988153886)) (node (node (lf 43431850270727) (lf 136353670299732) (lf 43431850270727) (lf 43431850270727)) (node (lf 1614019) (lf 882796797167697958) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 109964249595950)) (node (node (lf 10671562903) (lf 136351924715578) (lf 10671562903) (lf 10671562903)) (node (lf 131405532717199) (lf 1062946280492073002) (lf 131405532717199) (lf 131405532717199)) (lf 1117027414004498644) (lf 7822131135164449013776)) (node (node (lf 95119098552453) (lf 950367284923760682) (lf 95119098552453) (lf 95119098552453)) (lf 2023641) (lf 3309867) (lf 94568201158700))) (node (node (node (lf 13356032135) (lf 8264916051025648255006) (lf 13356032135) (lf 13356032135)) (node (lf 1080961228892078224) (lf 1071944681774759950) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 16443580645) (lf 107212987154460)) (node (node (lf 927828394254614662) (lf 927836086473424940) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 13490512007) (lf 134152231059572) (lf 13490512007) (lf 13490512007)) (lf 1080994218402152620) (lf 131953610481776)) (node (node (lf 1269787) (lf 1117015866312753224) (lf 1269787) (lf 1269787)) (node (lf 53331750412305) (lf 130854501613678) (lf 53331750412305) (lf 53331750412305)) (lf 136905708339416) (lf 954863186225037328)) (node (node (lf 92919941079177) (lf 846753704886501384) (lf 92919941079177) (lf 92919941079177)) (lf 14564368537) (lf 3539279) (lf 16644489368))) (node (node (node (lf 92919001391241) (lf 1117002669354450974) (lf 92919001391241) (lf 92919001391241)) (node (lf 958501) (lf 103364831641620) (lf 958501) (lf 958501)) (lf 15638257831) (lf 107213659291678)) (node (node (lf 97317584773263) (lf 954873077803057198) (lf 97317584773263) (lf 97317584773263)) (node (lf 128107668971721) (lf 1099005863165591656) (lf 128107668971721) (lf 128107668971721)) (lf 7584211053) (lf 116561319460940)) (node (node (lf 1288081172555055126) (lf 1117024662808559694) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 123709085573265) (lf 1062963873886077008) (lf 123709085573265) (lf 123709085573265)) (lf 925793) (lf 1117005966949859344)) (node (node (lf 32438747504683) (lf 104466222219272) (lf 32438747504683) (lf 32438747504683)) (lf 120960373571738) (lf 3342697) (lf 1080980469002928212))))) (node (node (node (node (node (lf 1138821) (lf 900806791724777500) (lf 1138821) (lf 1138821)) (node (lf 837764100167843978) (lf 1071960074534895624) (lf 837764100167843978) (lf 837764100167843978)) (lf 6241820701) (lf 3162479)) (node (node (lf 7379454313395251101828) (lf 8855392005370522796062) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617327796375) (lf 846766899831537684) (lf 100617327796375) (lf 100617327796375)) (lf 1908841) (lf 900827138461597726)) (node (node (lf 114908697043081) (lf 1080977167783411758) (lf 114908697043081) (lf 114908697043081)) (node (lf 8560226109437932765320) (lf 7674611236765148987428) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129722695761) (lf 136353267605582)) (node (node (lf 88521357582479) (lf 116010289004552) (lf 88521357582479) (lf 88521357582479)) (node (lf 132506252353681) (lf 1071986466303623276) (lf 132506252353681) (lf 132506252353681)) (lf 3326217) (lf 1117015862554656784))) (node (node (node (lf 1409359877) (lf 109963377180700) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 7674584201973245181964) (lf 130303739125901) (lf 130303739125901)) (lf 876647) (lf 900827137522073616)) (node (node (lf 42333143965709) (lf 900822191330361402) (lf 42333143965709) (lf 42333143965709)) (node (lf 855787295844221082) (lf 96768030408740) (lf 855787295844221082) (lf 855787295844221082)) (lf 9150666052579048063144) (lf 107213927055404)) (node (node (lf 1220629) (lf 131953610063948) (lf 1220629) (lf 1220629)) (node (lf 1695823) (lf 792727004045983782) (lf 1695823) (lf 1695823)) (lf 1085498367919390896) (lf 100065222033424)) (node (node (lf 123156108083344) (lf 14161510560) (lf 123156108083344) (lf 123156108083344)) (lf 102762974726248130400632852) (lf 3473695) (lf 954849992622374942))) (node (node (node (lf 1006706695) (lf 1008919572671741980) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 1071960074803331084) (lf 25841409253391) (lf 25841409253391)) (lf 8929278100447367282850) (lf 107214867202106)) (node (node (lf 81605370651179753903570950) (lf 1080958476085477420) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97926681079912863791333380) (lf 882798996190953514) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 123158389325870)) (node (node (lf 6715326495144419672198) (lf 1117024661466382394) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1071971074416623758) (lf 1044938479052324906) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2023667) (lf 927833891879370768)) (node (node (lf 1026913085091496068) (lf 14161510576) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 2023623) (lf 3227973) (lf 12215058478))) (node (node (node (lf 1188989884648439812) (lf 136350045421598) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 133603213598867) (lf 104466222268430) (lf 133603213598867) (lf 133603213598867)) (lf 15906676901) (lf 13087719452)) (node (node (lf 44531361882121) (lf 1117005968828907564) (lf 44531361882121) (lf 44531361882121)) (node (lf 57729259970569) (lf 114361827065936) (lf 57729259970569) (lf 57729259970569)) (lf 110620845065368920025317422) (lf 107214866579514)) (node (node (lf 10671579275) (lf 1008922871206674508) (lf 10671579275) (lf 10671579275)) (node (lf 62128917192781) (lf 1098981675117740082) (lf 62128917192781) (lf 62128917192781)) (lf 15906611389) (lf 7600959357463881646096)) (node (node (lf 97318121808009) (lf 765699906710355976) (lf 97318121808009) (lf 97318121808009)) (lf 14564270233) (lf 3318163) (lf 1080973871933161544)))) (node (node (node (node (lf 1138823) (lf 1080950779503951900) (lf 1138823) (lf 1138823)) (node (lf 1053944578863022218) (lf 738678309214519308) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1810645) (lf 3252619)) (node (node (lf 2885804043) (lf 100067102228524) (lf 2885804043) (lf 2885804043)) (node (lf 1107989974220161174) (lf 792727002838024212) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1621357445551800392) (lf 954870333990141982)) (node (node (lf 97317584773257) (lf 136353669611566) (lf 97317584773257) (lf 97317584773257)) (node (lf 5302231115) (lf 1098975077108449316) (lf 5302231115) (lf 5302231115)) (lf 132507192107241) (lf 1080980469741125716)) (node (node (lf 105014031999119) (lf 116010289037324) (lf 105014031999119) (lf 105014031999119)) (lf 1080987069898670224) (lf 3293455) (lf 109961363914780))) (node (node (node (lf 4630814725) (lf 131953610063900) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 7674611223571009454092) (lf 103915728511117) (lf 103915728511117)) (lf 1990885) (lf 1008895936393117712)) (node (node (lf 774698310208405636) (lf 109962437689416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12685099180) (lf 1044925284241702948) (lf 12685099180) (lf 12685099180)) (lf 9150666052578913616040) (lf 1008913530458210348)) (node (node (lf 83572884127876) (lf 136353267761230) (lf 83572884127876) (lf 83572884127876)) (node (lf 100949364644900102929465358) (lf 882808892198256678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1108019665060905138) (lf 954842291477118992)) (node (node (lf 417827) (lf 950373881590972452) (lf 417827) (lf 417827)) (lf 9003002018649834406036) (lf 3227941) (lf 94569275523116))) (node (node (node (lf 10134560903) (lf 1080987063388209180) (lf 10134560903) (lf 10134560903)) (node (lf 1360147563759845390) (lf 738678309348737038) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 7047258181) (lf 116559172534356)) (node (node (lf 113809185431687) (lf 136351657066540) (lf 113809185431687) (lf 113809185431687)) (node (lf 954873085387358340) (lf 1098971778305130538) (lf 954873085387358340) (lf 954873085387358340)) (lf 110016382146554406048989228) (lf 16644595758)) (node (node (lf 88520954912905) (lf 8265069196502723313736) (lf 88520954912905) (lf 88520954912905)) (node (lf 53331750412365) (lf 103366039830578) (lf 53331750412365) (lf 53331750412365)) (lf 16577781943) (lf 7600833256674315042832)) (node (node (lf 1324114368157466630) (lf 1062965522482430002) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 1777753) (lf 3375437) (lf 131951596797998))) (node (node (node (lf 92918464454791) (lf 1008906382693105694) (lf 92918464454791) (lf 92918464454791)) (node (lf 1089973376418857106) (lf 1062952875682791438) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1892455) (lf 13086851100)) (node (node (lf 79724190736521) (lf 1117015864433705004) (lf 79724190736521) (lf 79724190736521)) (node (lf 128106595147973) (lf 134153036365940) (lf 128106595147973) (lf 128106595147973)) (lf 16175194343) (lf 109964249628744)) (node (node (lf 1279038238836817932) (lf 136354475016268) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 53331750363153) (lf 129755124301932) (lf 53331750363153) (lf 53331750363153)) (lf 15839494332) (lf 927820693310636048)) (node (node (lf 792726454291169416) (lf 936836692550746120) (lf 792726454291169416) (lf 792726454291169416)) (lf 761883) (lf 3473761) (lf 123155503644748)))) (node (node (node (node (lf 1204363) (lf 131952670539804) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 103364831576076) (lf 59926403964941) (lf 59926403964941)) (lf 1843297) (lf 3416479)) (node (node (lf 13624254603) (lf 11274911790) (lf 13624254603) (lf 13624254603)) (node (lf 105016045559987) (lf 1062946279015677972) (lf 105016045559987) (lf 105016045559987)) (lf 136905372803301) (lf 136352529367070)) (node (node (lf 7674638247921714299016) (lf 1008908583326974010) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1053955576127045770) (lf 104466222448676) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132507192074417) (lf 136354475565152)) (node (node (lf 855771350710796430) (lf 950373879980359692) (lf 855771350710796430) (lf 855771350710796430)) (lf 1745107) (lf 3522833) (lf 123155503644700))) (node (node (node (lf 13221568645) (lf 136351924568092) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 1062946278478807052) (lf 130304812884133) (lf 130304812884133)) (lf 1990887) (lf 136352529252368)) (node (node (lf 94567463469188) (lf 954876381975183438) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819292319) (lf 96768164626470) (lf 12819292319) (lf 12819292319)) (lf 7449960491) (lf 136352529481772)) (node (node (lf 116558434312324) (lf 1080987068085960800) (lf 116558434312324) (lf 116558434312324)) (node (lf 131405666967751) (lf 1071960076548161574) (lf 131405666967751) (lf 131405666967751)) (lf 16712114405) (lf 819742003263946768)) (node (node (lf 1466531) (lf 116010289283114) (lf 1466531) (lf 1466531)) (lf 581655) (lf 3211559) (lf 116559508078676))) (node (node (node (lf 11208351879) (lf 954855490583167006) (lf 11208351879) (lf 11208351879)) (node (lf 132503030800529) (lf 103364831592462) (lf 132503030800529) (lf 132503030800529)) (lf 7315693605) (lf 16644333720)) (node (node (lf 927820697673220230) (lf 7600959372857044434988) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1630279) (lf 114361021759568) (lf 1630279) (lf 1630279)) (lf 16175177957) (lf 116560447692884)) (node (node (lf 972861642219094152) (lf 8855392028460266979400) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 62127843434569) (lf 114361827197008) (lf 62127843434569) (lf 62127843434569)) (lf 136905708437736) (lf 1008885487811018768)) (node (node (lf 1035920284480454790) (lf 1062965523690389572) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15101272277) (lf 3408207) (lf 116560447602772))) (node (node (node (lf 84122371432581) (lf 1116994972772941854) (lf 84122371432581) (lf 84122371432581)) (node (lf 3422855189) (lf 747685509006147604) (lf 3422855189) (lf 3422855189)) (lf 16040927463) (lf 131954482479132)) (node (node (lf 88520417992841) (lf 16644489262) (lf 88520417992841) (lf 88520417992841)) (node (lf 114912455598217) (lf 1098986071956291652) (lf 114912455598217) (lf 114912455598217)) (lf 1080995317913796814) (lf 136352865214536)) (node (node (lf 1279072873654419468) (lf 1117009269645541454) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 132505178595529) (lf 1062957276816310340) (lf 132505178595529) (lf 132505178595529)) (lf 2015422) (lf 136349106143248)) (node (node (lf 1044931881915957384) (lf 846767998537875464) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1810587) (lf 3211625) (lf 1080977170468044878)))) (node (node (node (node (lf 1597587) (lf 136350984929308) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 1062937482385784844) (lf 130304007577771) (lf 130304007577771)) (lf 123709823844512) (lf 107212047613968)) (node (node (lf 11476885643) (lf 131952670539822) (lf 11476885643) (lf 11476885643)) (node (lf 103916399648923) (lf 1044938477575929876) (lf 103916399648923) (lf 103916399648923)) (lf 136905372803241) (lf 16644595880)) (node (node (lf 12013707411) (lf 1008916279908368456) (lf 12013707411) (lf 12013707411)) (node (lf 59928551661581) (lf 1062952877159186468) (lf 59928551661581) (lf 59928551661581)) (lf 132507057660081) (lf 100065759854608)) (node (node (lf 123705863905425) (lf 116009215361044) (lf 123705863905425) (lf 123705863905425)) (lf 1744981) (lf 3473693) (lf 837756402310529054))) (node (node (node (lf 11074183301) (lf 116553870311452) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 882808890453426188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1925283) (lf 13087473710)) (node (node (lf 25840603766799) (lf 1080987067146436704) (lf 25840603766799) (lf 25840603766799)) (node (lf 1630403) (lf 1062940782262845478) (lf 1630403) (lf 1630403)) (lf 16040943819) (lf 13086851118)) (node (node (lf 10268893319) (lf 8855364999165921312826) (lf 10268893319) (lf 10268893319)) (node (lf 131405532684431) (lf 1098975077511102506) (lf 131405532684431) (lf 131405532684431)) (lf 16712130803) (lf 1116979578670399504)) (node (node (lf 125905692598437) (lf 1044951123436044330) (lf 125905692598437) (lf 125905692598437)) (lf 1777815) (lf 3457327) (lf 954857689203769388))) (node (node (node (lf 7305658333200028598407) (lf 8855211861385427648542) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131953275011216) (lf 846766899428884494) (lf 131953275011216) (lf 131953275011216)) (lf 15638241477) (lf 94568939094044)) (node (node (lf 1187857) (lf 1008900880974053420) (lf 1187857) (lf 1187857)) (node (lf 8486430125394151096454) (lf 103366039699506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1957999) (lf 131954483052656)) (node (node (lf 2080612379) (lf 1117024662405906504) (lf 2080612379) (lf 2080612379)) (node (lf 62127843434513) (lf 134153036497012) (lf 62127843434513) (lf 62127843434513)) (lf 136905574121688) (lf 1080963975791640592)) (node (node (lf 128104447402149) (lf 720654014831771656) (lf 128104447402149) (lf 128104447402149)) (lf 15101272265) (lf 3375445) (lf 136351925338170))) (node (node (node (lf 110511187435657) (lf 136350045667358) (lf 110511187435657) (lf 110511187435657)) (node (lf 958485) (lf 1044923084413141012) (lf 958485) (lf 958485)) (lf 16577847527) (lf 107212987285534)) (node (node (lf 114909770817679) (lf 1080973869248479278) (lf 114909770817679) (lf 114909770817679)) (node (lf 128107132035209) (lf 1099008062188847212) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946257) (lf 131952334995532)) (node (node (lf 1288081172555055118) (lf 1117015867118059604) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 132505178595473) (lf 1071971073140834384) (lf 132505178595473) (lf 132505178595473)) (lf 3350935) (lf 8265096187314162008080)) (node (node (lf 90068884478223274941366282) (lf 882808890184990728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510321749) (lf 3178861) (lf 136353670168660))))) (node (node (node (node (node (lf 1204357) (lf 86866519113756) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204834) (lf 720654015100207116) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6241755165) (lf 3342703)) (node (node (lf 7379454317793767399558) (lf 1117009266424315934) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 135801968418983) (lf 7674584206371291693076) (lf 135801968418983) (lf 135801968418983)) (lf 1621357445551800420) (lf 107212987531294)) (node (node (lf 97317584773261) (lf 136353266909230) (lf 97317584773261) (lf 97317584773261)) (node (lf 8560262138234951729288) (lf 801737501701455908) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7584194641) (lf 136353267867726)) (node (node (lf 105014166282391) (lf 116011094310920) (lf 105014166282391) (lf 105014166282391)) (node (lf 1080987069898670280) (lf 1099008064067895404) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3244301) (lf 1117024658647810064))) (node (node (node (lf 2483101701) (lf 12214435868) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 846767998806310924) (lf 103915728511141) (lf 103915728511141)) (lf 106994141370981130044981282) (lf 107212048007184)) (node (node (lf 42334217707533) (lf 102265856294970) (lf 42334217707533) (lf 42334217707533)) (node (lf 846779546229620890) (lf 103365100175396) (lf 846779546229620890) (lf 846779546229620890)) (lf 8855486620552901755048) (lf 954857689941966892)) (node (node (lf 5704491029) (lf 16644489292) (lf 5704491029) (lf 5704491029)) (node (lf 61028331806735) (lf 846770199574429734) (lf 61028331806735) (lf 61028331806735)) (lf 1085498367650955440) (lf 837748699420655632)) (node (node (lf 303139) (lf 950352990869733412) (lf 303139) (lf 303139)) (lf 134704470204565) (lf 3522847) (lf 1008893188150919198))) (node (node (node (lf 2617319431) (lf 1080977167783411740) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 7674728317161321299980) (lf 61026049810471) (lf 61026049810471)) (lf 1876069) (lf 109964250251336)) (node (node (lf 81605370723237347941498886) (lf 136350984945708) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97926681115941660810297348) (lf 936842191719497770) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129722466349) (lf 131952334995502)) (node (node (lf 88520954929301) (lf 927851479636213832) (lf 88520954929301) (lf 88520954929301)) (node (lf 1071970524325265550) (lf 1062952877561839658) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16577880247) (lf 1008898685172187152)) (node (node (lf 1026915284114751620) (lf 116011631509572) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1630359) (lf 3342661) (lf 109961363914798))) (node (node (node (lf 1188989885118226438) (lf 100066161950750) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 837769598262853778) (lf 882808890587643918) (lf 837769598262853778) (lf 837769598262853778)) (lf 16443547845) (lf 107214866432028)) (node (node (lf 10035389073414974177288) (lf 8855392013067104190508) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 57729796874249) (lf 127555966599272) (lf 57729796874249) (lf 57729796874249)) (lf 13503516619794991923246) (lf 1008913531397734458)) (node (node (lf 12550660251) (lf 1080980466318344268) (lf 12550660251) (lf 12550660251)) (node (lf 53331750395921) (lf 107764891746372) (lf 53331750395921) (lf 53331750395921)) (lf 16376496348) (lf 7822320286348798918672)) (node (node (lf 128104984289445) (lf 96767761776648) (lf 128104984289445) (lf 128104984289445)) (lf 16711884953) (lf 3375457) (lf 136352864862280)))) (node (node (node (node (lf 1204359) (lf 136350045290524) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 747685508469276684) (lf 1417261) (lf 1417261)) (lf 794719) (lf 3449251)) (node (node (lf 9597722763) (lf 1008900885806055468) (lf 9597722763) (lf 9597722763)) (node (lf 1107986125593821334) (lf 8707628896098669903892) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1621357445551784008) (lf 1008895937332641822)) (node (node (lf 114910844559497) (lf 1080987063388209198) (lf 114910844559497) (lf 114910844559497)) (node (lf 15772278987) (lf 846774597486788644) (lf 15772278987) (lf 15772278987)) (lf 132507192107217) (lf 1080980471888609364)) (node (node (lf 720663361889681550) (lf 950357387305697292) (lf 720663361889681550) (lf 720663361889681550)) (lf 8855446076609906933904) (lf 3375377) (lf 10201169948))) (node (node (node (lf 9463472261) (lf 16644489244) (lf 9463472261) (lf 9463472261)) (node (lf 130304812916909) (lf 801737500090843148) (lf 130304812916909) (lf 130304812916909)) (lf 1876163) (lf 1080953530431176720)) (node (node (lf 79174300680324) (lf 136352864993352) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015911309471) (lf 1071946882005975076) (lf 105015911309471) (lf 105015911309471)) (lf 1925227) (lf 1080958479508570156)) (node (node (lf 116558434312338) (lf 1008922876978135124) (lf 116558434312338) (lf 116558434312338)) (node (lf 100949364644900102929432590) (lf 936852087726800934) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007157) (lf 1080943082922541072)) (node (node (lf 1351843) (lf 1098994318561935396) (lf 1351843) (lf 1351843)) (lf 9003002017000365523092) (lf 3309861) (lf 109962438312008))) (node (node (node (lf 11208302727) (lf 136354475016220) (lf 11208302727) (lf 11208302727)) (node (lf 97318390276241) (lf 747685508603494414) (lf 97318390276241) (lf 97318390276241)) (lf 7047258149) (lf 116561320018004)) (node (node (lf 113810124972175) (lf 8264979109117012951084) (lf 113810124972175) (lf 113810124972175)) (node (lf 1026930679425286276) (lf 97868347342898) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13429734148748914294828) (lf 109964250497096)) (node (node (lf 119307817394313) (lf 8855365006862502707272) (lf 119307817394313) (lf 119307817394313)) (node (lf 62127843434573) (lf 1062947380406353970) (lf 62127843434573) (lf 62127843434573)) (lf 136905775554793) (lf 7822194185559232315408)) (node (node (lf 127005875314855) (lf 127557510332520) (lf 127005875314855) (lf 127005875314855)) (lf 6510288981) (lf 3391821) (lf 16644243502))) (node (node (node (lf 92919001325703) (lf 1080963976731164702) (lf 92919001325703) (lf 92919001325703)) (node (lf 417829) (lf 1071960074937548814) (lf 417829) (lf 417829)) (lf 7449944167) (lf 113260637044764)) (node (node (lf 88520417992845) (lf 1117024660526858284) (lf 88520417992845) (lf 88520417992845)) (node (lf 128107132035271) (lf 936856485370658884) (lf 128107132035271) (lf 128107132035271)) (lf 16175194319) (lf 927851487487967304)) (node (node (lf 10478164980977407000588) (lf 136355548889164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 62127843385361) (lf 130854635929710) (lf 62127843385361) (lf 62127843385361)) (lf 134156258083004) (lf 954842291477512208)) (node (node (lf 1044931881915957412) (lf 1044923083607834632) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 614427) (lf 3539297) (lf 131951596798028)))) (node (node (node (node (lf 1335435) (lf 16644374556) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 882793497290637324) (lf 59926403915789) (lf 59926403915789)) (lf 12986944728738600517712) (lf 3383707)) (node (node (lf 10403045515) (lf 113260972589102) (lf 10403045515) (lf 10403045515)) (node (lf 105016045559979) (lf 7674647256766074994708) (lf 105016045559979) (lf 105016045559979)) (lf 132506789388489) (lf 94569275613228)) (node (node (lf 7674638256168252833928) (lf 1080966177365033018) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 59928820162629) (lf 882808892064038948) (lf 59928820162629) (lf 59928820162629)) (lf 132507191877809) (lf 136354475827296)) (node (node (lf 88521357598865) (lf 1062965519932293132) (lf 88521357598865) (lf 88521357598865)) (lf 1728707) (lf 3375389) (lf 131951596797980))) (node (node (node (lf 10000375941) (lf 1008916274136809500) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 1098975075497836556) (lf 130303739076749) (lf 130303739076749)) (lf 1892547) (lf 10939990044)) (node (node (lf 94567664820356) (lf 1080977171541786702) (lf 94567664820356) (lf 94567664820356)) (node (lf 105015844192414) (lf 801732003874881574) (lf 105015844192414) (lf 105015844192414)) (lf 16040960235) (lf 13087719470)) (node (node (lf 1237015) (lf 136354475720800) (lf 1237015) (lf 1237015)) (node (lf 114912858267791) (lf 801737502104109098) (lf 114912858267791) (lf 114912858267791)) (lf 16712114389) (lf 6862900443329807499280)) (node (node (lf 1351717) (lf 950357389318963242) (lf 1351717) (lf 1351717)) (lf 1777875) (lf 3326247) (lf 123156577845344))) (node (node (node (lf 13355835527) (lf 1080956280149770270) (lf 13355835527) (lf 13355835527)) (node (lf 97318323159184) (lf 882793497424855054) (lf 97318323159184) (lf 97318323159184)) (lf 6778560549) (lf 16644595864)) (node (node (lf 927828394321764490) (lf 8265042159511796252716) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 5302198343) (lf 127555161292904) (lf 5302198343) (lf 5302198343)) (lf 16175177901) (lf 116561320263764)) (node (node (lf 972865490711134344) (lf 1117009269242888264) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 44535523123217) (lf 127555966730344) (lf 44535523123217) (lf 44535523123217)) (lf 136905708437720) (lf 1080943082922688528)) (node (node (lf 1035927981061849222) (lf 1062965524495695952) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14564368585) (lf 3440975) (lf 123157517369440))) (node (node (node (lf 92918464454789) (lf 7600959365160463040542) (lf 92918464454789) (lf 92918464454789)) (node (lf 7852154917) (lf 765699907515662356) (lf 7852154917) (lf 7852154917)) (lf 16577798375) (lf 16644333596)) (node (node (lf 97316511015049) (lf 1080966172666970158) (lf 97316511015049) (lf 97316511015049)) (node (lf 128107668906181) (lf 1071971071261786192) (lf 128107668906181) (lf 128107668906181)) (lf 1974385) (lf 113262784528460)) (node (node (lf 1302559) (lf 8855446074954330406990) (lf 1302559) (lf 1302559)) (node (lf 114912858284177) (lf 1071964476071067716) (lf 114912858284177) (lf 114912858284177)) (lf 1949886) (lf 7822347307946563190800)) (node (node (lf 1044931881915941000) (lf 846770197561163784) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1728715) (lf 3228009) (lf 136353267515470)))) (node (node (node (node (lf 7158066364012550996100) (lf 123151745138716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 1071944681640542220) (lf 103915460059301) (lf 103915460059301)) (lf 123709823778976) (lf 878288798419763216)) (node (node (lf 13624500363) (lf 123157517500512) (lf 13624500363) (lf 13624500363)) (node (lf 103916399583387) (lf 1098981673104474132) (lf 103916399583387) (lf 103916399583387)) (lf 132506789159081) (lf 94568939110444)) (node (node (lf 12013723795) (lf 1080973873946427464) (lf 12013723795) (lf 12013723795)) (node (lf 100344827939109294114947140) (lf 1071960076413943844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132506789224625) (lf 954846693550620688)) (node (node (lf 88521290481808) (lf 950352989795991572) (lf 88521290481808) (lf 88521290481808)) (lf 64327135043605) (lf 3522845) (lf 900806797093830686))) (node (node (node (lf 13221666949) (lf 123151745384476) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 936852085981970444) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1990851) (lf 12215148696)) (node (node (lf 43432789811215) (lf 94563100639276) (lf 43432789811215) (lf 43432789811215)) (node (lf 1663171) (lf 1098969579281874982) (lf 1663171) (lf 1663171)) (lf 16040943787) (lf 116559171977262)) (node (node (lf 12282175639) (lf 1117005969768431674) (lf 12282175639) (lf 12282175639)) (node (lf 1071971074416656582) (lf 104466222497834) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2040055) (lf 92368640786448)) (node (node (lf 774711505958748292) (lf 1062965521945559082) (lf 774711505958748292) (lf 774711505958748292)) (lf 1728711) (lf 3350935) (lf 1008900884732313644))) (node (node (node (lf 1122313) (lf 1116987276191432734) (lf 1122313) (lf 1122313)) (node (lf 131953274978448) (lf 846767998940528654) (lf 131953274978448) (lf 131953274978448)) (lf 15638241445) (lf 107213926793244)) (node (node (lf 9346855575561) (lf 136350985191468) (lf 9346855575561) (lf 9346855575561)) (node (lf 1646665) (lf 936846589766008882) (lf 1646665) (lf 1646665)) (lf 62129856700463) (lf 16644489379)) (node (node (lf 3959660571) (lf 1008919572671742028) (lf 3959660571) (lf 3959660571)) (node (lf 53331750395977) (lf 1071971072335528016) (lf 53331750395977) (lf 53331750395977)) (lf 16443613405) (lf 136351656837136)) (node (node (lf 97318121824393) (lf 846754804398145544) (lf 97318121824393) (lf 97318121824393)) (lf 16711950553) (lf 3391829) (lf 927851484602286152))) (node (node (node (lf 110512261177481) (lf 7822347315643144585246) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015642841255) (lf 1098966279941685268) (lf 105015642841255) (lf 105015642841255)) (lf 16040911015) (lf 100066498166814)) (node (node (lf 114910844559503) (lf 131948912148526) (lf 114910844559503) (lf 114910844559503)) (node (lf 128107668906121) (lf 846768000416923684) (lf 128107668906121) (lf 128107668906121)) (lf 7584211049) (lf 131954482479180)) (node (node (lf 1288081172555022350) (lf 1117024663211212884) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 132506252353737) (lf 1062977068025610344) (lf 132506252353737) (lf 132506252353737)) (lf 3178761) (lf 8855391997673941401616)) (node (node (lf 90068884532267569981440010) (lf 936852085713534984) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6510321741) (lf 3195245) (lf 1080987066072694880))))))
set_option maxRecDepth 524288 in
private def p19754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9aa134c1b504d12e3e0da8b8e997f04fc5ce4c77855e31da65ec5450a5930660d88c1897af08645eb4cbb85b20ddc1844131801e04c265cc3e3196f126c2a94c418a92310265ac5390a66314a659c4d118cd12a623b84a899630b641e54caf82a6055c094806a995b0bc41e54bf78a7e156a2e2cbf70b8932ae09f8154995314bc2ab45c98b920ba2653c13b0321183e09281528b97183c2e54ca5888a30e429e85528b831354652459f8b82167a648c40b1921318e2058c62994b13442224ca388163192650c34b11b930ee1f38c3a993f150c2ad4c9d89de15ca631c19b18c5326e2778c998ae615dc64bc54b056d3256633857298bf13bc0678573078a317a1d1c3930745324e05281729923107420d8c8f870a067a646c2d705d516f630585bd0499322e2e9858e97a30f645e84c43880a310a644c3e70aad1aa629f85568d4f1aa43538c54990f1164222461786fa0d022c8c5990b2116562e085948ba7185c2e94be783662f9a642c40b033231a2448c53f18aa154c296889097a30e545e84c838566315a640c35b0802103c1868c7f0b1e164c30b860b0ba617b419583b1082d31fe052835101d11826305860898fb0ef41e4855697a314dc5e84ba186ea2e8263dc60b0b7931e62a582b50ae931de0a18c7582ce0652639c533088931c619c80d680eb01f4247406b80ea01ac00f4c6f87ca054a636c39305860e82635c02f016131a61f0841c98cf15142a4844498cb0dfc449c3dd0835176630585d8811302244494c63870a107a0c8c2b30321318623d84a698bf0df41a24c5d8a86155a62dc3d306da105a605c3951815169e2e085a695db2bb413d8aa6989f150429e8444987f13bc19f45a1989e1682296c3990a591a5e1248b5a875b0e541d643a9872a0ea2044c6970a7e02242ab460d896e143430647ad82be05c2044c3e70f59021e043800301112ec6205856a9123125461f488f88ea11645d8488d89e61a662788c388d2f224444783df0a7e223434b8699081615b42b984b7187211d42ad4c558a7e3152448c53f0d2e1a642bd889118ab14c429a8c5498b3049c621c3931885315e29f857498ab15cc629c4e909da1112628c3e702a5313e30b85e6987b0f9c61e40c982ca03240c74c4d87c6126c2ad4c4b855e050c0c84c49856230b22efc41302c205ea2e4c5df0c2a1722623c12702e1178630785e0911b14fc156857505622232622c3df186d310e1d285e10c1e166c0b84c4188ea15ca61fc53f092211142748572987b04fc0a94c3b8a7e15cc27684e90aae30e629885350889166630a8598986f102c20e4c35827e152c1464c3382e230c62d086170b2d30be1ec8556837300b40dc4bc181262f02241c48309020f2a616c54b0ae930ae225848684db10e421e812104d930a621e8433009e0752613c0370169309604980ac98471164252460d88b2136a2d6c5ad0c1a18042654c2181e202b25fec47b17f902de230856a816702cc00280b6983f0f8c1e54c1d87ce05525eac47f097e2f540eb4c1b8976081a301c1b50c0507f625a8249011a07f260cc47b03c22fc260bc3bb0ae5305608e8267836a099a609c08d048a07f2608c1b504fe074a607c439181b06d41364c0b88120eb2604c0990411301e04880b4980b16cc2d44c0389f2300625884ca97ff0f5c1e54bb18a1a129a2aec03f176115562aa83bb0ab92ef613f8bbc8bef18342fb4bfd80aa075a5fdc4b709b52fe60c680d097ef18343004b91835e2e425fac05b07952fce23a84a685a70aec1694233835e00e411981be97e301540ea4bef83a2074c006843304192fb623481c1835e07025e1c1af1785180e08e8bcc8afb15f430145b38c2216ca5f5c5fd09992fa625c83fa838f06bc234852b038e001c1354bd783b206bc5f481c3085210ac5eb4be9800600140ea843304112f9e25d820897cb11a45f0c1af17c12f8e0d781c697c300e40e34bbd835e2ef25efc2bb008211ac1674bdd8576010423582d097b70aec020846b05a52f660d7845f038116e630885b897af07545eac00d04112f4e1de82908b1317942c44bd1881a0eb25e7c18703452f36295826c979706bc020846b03852f2601c80b0978f18045e2c60d0b592f0e234852b04da001c0e34bc1897e08225dfc5b90c2217f25dec29504ce09a4003842d038d1de60d58049048a072a3b6c58f0ecb185c2d040d988c6159a06bc0d7001a03621aec52b0a750d5e1ae83570eda0d841a5877886bb0d743b6876b069e1d921aec35d12960d444a7435d86d20d744a3435786de0d8c1ab89608edb1db43b983550ec52eee023847103952ee60fa81ed08be128a5dbc4a303ce11641204bb5876e025c04d83fa895b026425d820c895712b421484aa85ef0e541ea83ca85db0bdc17683ca976712fc27a430b973206540b2801e860b0c2c1dc830497630aec1d3846705a52ebe25e83fa975b0c3c1fd4bab87ca0552247c3e502ad123630a85de8847123c211848c97531784307859a974f10040b78417174b166430a85e897470c341904ba185b20d125cfc4bf04192e761f3815682b313041fd415182b20ef40a84b9b8966132a5ccc14102c606525cbc45b09452e561b480a501d12e4e26984d9088906460b38190812b0f141dd8081060d0246048809507f52e4601e81c6971f04741354b8d834e06e25c5c037015d) (ReplayFast.packedGroup 6 0x37260238dc89ba711fc0ea4dd1808e07326e7c1050719373623784889b9701241258dc988e6072a6e3c099173d34f61e78d3c915b0c5c4564dc58912370e2f285b69b830d343a14dbf88fe2fc26dec3e70ab5052613c8b20828b05240a24dbb804e2e326dcc4bb043a30226dbcbc70999365625b847f0a1e36526dac02b171936ce0318db18b8e16126d7c2d706a60caa6bdc3c90ae615d423f828903ad2c46295826a92c300bc0768d7a929f253c4a5835312c12a5e13c8271160d2a1e5438a9704f22c42543c26f04e22a1a4a3c365128d36b61a783551291251e1ac836b128d253e1a6835f129d36ae1ec840d0a6e0ea2698c3511a61333e22c8cce8b430ec41da84170b4205ea6d4ca311612085c5ac42f9806a117417c82ce9b4f12ec232822309b5369611080390169368e20682d29b43002400b80b49b3f001c0574d9d9632084451f4d8f9b3a363c51582131445363e10a8d8e9b3b290c58e8211168d366e078810b0681308e2868c229b33060404b80d09b2f00440098c669b2b0ce427a4cfb879e33ea6c9c51109b536466a484a49b1f085c5814d8d807206fa06cc40d0a7203641d44d8b974a05ca6c4c1e5037d361e25f820696272cdc5a78213160d2a6600a813295072a64589827d15052a6613d82791531361623281c09b0700dc0994d0b8012002c633417588fe342a0b6c16d07da05d26c0c40d09aa14e42b34d7f865a0fae1f584169afb00ec6bdc08f015d0ebe01e83ae9af300f402083aa97df15b45f7856a86470c8c2f44d7787520eb401f812c97df32cc5f74d55807235526bac08f01a935ce2f285b09ac3059c152419382ce064a602cc05039514ee21c853a95bb01fc6b0427595ba29ec13a8aa69a5f34bc162412382c6048a0b7c3cf0802168c3b28599091a179c0b783a30632105a6b8c48900c635be2c185f89adb0ce41c64d6b805e02ba6b4c30d0659359e26b856c9acb319c2ba4d6386f61fda6a2c43909b52f160618d4502f12cf651b82111679161e5e285869ac3127c1c183049abf2c2459c8211146135761098b58828b04640a24131800604c223cc03d05f711a45f142ef85f60bbc1e5447788f211dc1e54d5b87fa0e4a6acc3cf07a21f8a191c5cf0645352622d8d489aaf135c0584d5588ca08dc5f14d53819e063a6a8c2c3074508960028208826b08945f3412f826a001c097440f86ce02942074d4f87c6126c1804d4d88f6075a6a5c52f0d51352622c85689a8f12fc1044d4599c60cba6a1c0930411350615f83fa9a7f1aac62a48d591b213bc46a4d3d87fa105a69dc2c316e134e60b0817c9a6f118469ac4b7088934ce250855a9a6302fc0734d2f8b8e16c2696c4f309e21112695c3ad0752159c0958d2988c60b3a2e4c1270b9134862b984dd1a420cba693c15d02f5349616e83ca9a4702fc6694d218bb6169c0be4d1f8b2e1d942e98cf999f205e268ec4670595346e05f8a589a3304fc0ab4d1782ba05c268ac06f027a3072659c4d51965344e01d846705a10ca616b83289a230f9c687c49d0ab53436066801e9a1701540eb4d099882129a683c53f0ae5291e0528a46878f0ee41e381549a0b12642224d038792055a680c5d90bd933fe09d815699f733ec1c94cfd874633ee24685e9082d33e61da832a99ef0d341944cf387ca33ca67ac2d9071933ce2508bf699e300ec1674cef811e02c2676c49d0aa910761ee841c99d714bc1d04ce98096020a673c2b30ae933962b984dd02fe0cb4671c5d90b4933865ea830699bf00dc05644eb861e13ac19f4cdd8bf617d266dc031010533662e9832e99af2ebc19d831499ab0b641a04cd385ae0caa668c0350599333e2308558999b0f7c20d4cbb80fe0f8c2508cba8b93100c16185c90745332e1ea8c369993137c1974cc787be1082657c30d065505061f7832a824705040914c9b88fe075a62dcbaf09e931662628568983711741674c1388120f5420d4c03808211ac5f14bef996a15ca194c30d06512f561e2855a976f00fc1674ba7806200d41d5405180a20f2a30ac2d90605173618f83290ba61732255cbb70955184e1ed8cae8c23317c64d460b880a3162207c40f174d181e2078c5a8373115c0dc46058362306a2ffc1b317dd104e2248c02882306cc60d43a58352304a0ffc1b317a905f6209817c839706a40e541ab835607fa162c2b905890b1e15c82c686571044195439387260e921d0c393074105e6209817882ff104c0bf432f88220cba194c41106510cb6208832c8b87184c2e145ab8c2616aa2fdc6130bfd174630585d08b27182c2c945cf8c2a173a2dfc5bf0c0d17962df85fa8b8f16fc2e3458d8bca16322c1c5e50b05109e30884268be31844302458b8c22162a213c5f1084d331623881cd835207320bdc41302f5105e207841699870a841038439040a00546064c9f87ce327a5fec1b117f907f60d581fc981306cc6044bf183622fc25e0c1b3178112b60d984ac86bb11a41ae4bcd836a2f32660c47f17652e7e0d98b9e838b06bc0e242cb85760b2a168c2bb05a1048e1cd8122838706bc0e141bf835e06fa0ebc1b103ad08160d9820483ab06c40ea41d38362074a0e8c1b103a10ebe1ca83ae87570e541d54315857e0c52166c2bb05990b3e15d82ce85bb0af416e420d83660832103c1b3040d082e0d9820a841306cc104426b836a)) (q (ReplayFast.packedGroup 6 0x16ee08580b28b1b00a46f08062818f031c2c685ba9daf13bc64a48938702224a76ac19d18d138ae0258d7499f3174c3b2815d19f11686061817d0b4238aa67aced319ea0e42233c46719e13b4e1f183df07213b4618783469d9f046c0b54ecd835e06c40f64de19bc2069a765c4f50ae53b2604c820c9b6307dc0f7804f03ad113622682e500ce36c41624ec780663b1622f81c49d870e6c1ca81329d8315941fd4ebf8a5609a2639c40d1b0231cc2b34ebd808a008c06f80629d77112423882e70a0a122275cc44d03520b142e185b496cb012c041800501a92c865b2826f164112562a0853d088a30e424a4eb789de341a607c21f181d3ad604580aa8907120c692432d861a0d44060832d1917322c63f4eb3881a159a758c11b02593a561588c56865f0d6c74a832f0bce35fa607c2970409082e00380050536087c607820a9d5f008c224831d05ca0b12756c2a1173d3aae13f81749d53088c71b4ea784ce09a4007843503ad3a960af860a998f0e146634ea38a7e3442260c4c104113a8609f85431b593a1624d8c9e9aff05fc0be83b31d090cbe2d28d7f0bb20ec41974d5b879e356a68bc3d11a2d19ce07686729c7f130471f4d2b881a34aa2e4c3d10b913a7e1ec853718b92f561dc8bd49d3b15ec3c34e9b8af625ea74cc0bf017a241a126c0bd04993a5e0f0825e9d2b0d6c74443ed81860fb271cc23f1c7208e2749c5410ab53a4668281f685230a541484e8f9256030c4794e8d9a020caa745c01300320af40688340892b12542aa4e898ba61d9405f814182fe05f41da81409a830e5c6a0407180e22eaa743c5c30be90fbe0b08e3087d716943b285d90bce0fac19543ed8ae613746bf817d07da0fbc20b8d0106593a161f6841699f30c3405f8cf89aff16943b285d90bce35fa543c353150d3a0e6c08cb51d0332f46294d038776340a73fc009003604b273ecd811c47388c2ba4e7b84262b0a73cc03d02650b4601f82d09cef0ee41a04e758b7e16da739c03d037d39c626b82ac9cdf00f471a4e6d869a030c6b44cc985ae3322735c407015205ca72cce5902f939a605181729ccf01540684e579cae13bc1bc83f3067e0f142b9432986960ca266dc13119b5347e05f830d1a3e05ca657c34d195d15e62a582b10af10b2e23182ca9ccb0adc2ba4e6386f2304a730c0c31a41396e5ef8e5b059d2e8e1a88ba29cbf2dc418e8a3e9a470d8c1868d229cbb10a427a4c0b87aa302a72dc463047539663b680e89caf13bc1bc8c17083539562a585729ca701fc728c459094538be29c83ac99c70d3c0618e2e82f30d3c061817919c638ba719c4ef1c65393e01c8e3497fb07b45fe81f69c9b023c7244e4b827e0a42724c04b01a1391e17a82f317b607da166c2cd05962f7c01a845d03ed391628785729b2331046c84e43811e034221ec11d181910c6218843d09b52e9e17a8ba7059d390626380a7146938fe04f820c9a8b10b46a24e3d85de0e4260dc2f3183538ee05e80e89c7311940e242db87760ef4146407385b601cc1834deb88d208a46f54def88ce37ba141c28305020f2a71bc46517c534360658d0c9c6b11a40e24e3386fa0d0a5ffc2d917fd2f4e1dd8bd299eb0c1c67a83048a770d0c1a382d9072110ae215853a8ed70d7c3b54e31817a05f2717c4df1ad138b6001800501a138ae671832a9c53082c2158be29c4f0af41cb83ca80bb04f402e4dad836a06c41474d7b87820e64606828e9aa32d4c5ae839f15252d9e5b68b67062e2da2339c04b005e0212338c6710ce6007a034c6650cc6007a033c067000201a266ac37719a9345e2018d509927101c649494f928e253a67dc3591b590ff61fe8cfa829309f40a44c238802345a168c46705a1051623a8c2280b301646bd404d809a05126d2c0931b4936260198d8883730f7c35441a7834e06e2302c21d0c09389610e841099fb0f3c1fe8cfc9bf70f546fd4ccd88163332711c54518a615da5ffc39517fd335e1fd809b19ad173618685cc831f059c0c74e21832e04ec0ab80c900d536be1868dae9c3f0e5c15e83e70a7e0f2a70ec07f070d386e1a38386970f2e1c13d8b1c9c3301ec25343dd87aa10241d4430185760af421b842f07ba0e04180830300fe129270bc53f1b792a26541826f151138560f281c29c270e0c7054d9d9b3a2d0a708c49f0a45383e15183fa9c1b0e5c15e8e038a96380a37bc3491a9e1bbe37b834d06be1bba37bc6f706a61bb2191c3ff069a0c341918d3c9c170aec15e8e0980fa0f941814e0786fa30fa69dc34b1a7530fe15f82bd187d353e15d82bd1a9d362e1fe8d8b1a7937b60f38dec9c0315ec7004e0587ce0e5c15e85431c0704fc1e54e01888a1c5c29f8397057a19441f383cb027e1b626ffc3e70d5137f614a8c0c8623032c18883409bf710241d542d1874e0b42682c4931a0937e61f08c368e9b37e446080bd0e9937e606180bf0e9137de04c8d468163000c00680b09beb00ec23182d29be7000c00280da977711ec0ec845f0386000c0ea4135812604d20d4c1a9177510ce21982089be335cc2434def80760b4a6f6c45f1bd700e40e14113809e044a6f4c0fb01ad379e22f81e90066070a6f2c5af0b0601826f1c0631bc3160c2d74ddf8866136a5dfcbbf1735377623f81d29bb7013c0ea4dd988f607526ebc04500c5375606f804500c1) (ReplayFast.packedGroup 6 0x347c2f949e588a6122a054c021036e13141078aa7107a2b4401c80a903ca079c0ec89e915ce2ae4163824512722952163c47105ca00a42298eb90352131c6e240a9898a06dc1638aa6804306dc55184c5041e02a40108acd037e00f456342c7841e363441e40a9836e2a8c262802118b22af4562845301520b7c0db8aa3098a083c5608021178a1d840ec8acd1592279455984711596122c3b78a110bea29dc01c82c6957b06dc551848f841e300a054c1b715462af426281b71546123c56080a903ce2b2422481d9156611c44f282e50582083c0108acd158e00f463a848b14222b662fa82c78b860b1a054c1b71546083c73981b71546083c5f680a8958f09f453b42c780520b94163839d026600546134abd97be2b12528c45f17c1123e2478ac0943b03b46774581820a2b62247c1b71546083c6c441b784262b0410b8a11036e27941d3c103173906de109821714222b0422a84c5036e083c01383a70b0216ec56382e3091e02ca4f8c10b173917160f08c6089931714264448f81ba03c40858a51158e01146d98de0874f084c10b8a1100be131413c8a77074e09ec57e43a780760e9c1688133025e04e42474939811e3082233c2df08cd16065798aa88043083c5f6846905f62f8401080410066160449c89f1178a076450e8ba315f22af423880471a4f01942bf8d1f8b66374250ec215158a2b2455982e51d5e011c2e3c5c70b0a01922c0c20f1426287450b89d9178a07642298a1b141e0b94238804700ca16042c28d058b86179416284c7091120f641e8a1495fb2b341098afc95e72bcc1098ac49a0339ec5744cf988e222fa4f8c9f1042a2792679c0331c2900d601a8d2899c32b0c1088aa6991b122c6b7806498eb083c5c8844708ca31d2645cdc3091531d61078bc5004600f40df81d91596085457c8af317462af42388047091617d42fc85c30b060b14053806295972b2c5648ac515663abc17284710ecd02a653b827d1599028e05480a3014e210a5d1caf905ca2bca41ecae9042a2b0a054c77501521cc21d7cb9d15b22b045688565142608445528ad10ac2083c2328b9114f238dc56d83af00822b4c1cf86290146029c41e4b9d841e02ca56cc20f127202cc509493995b20854560493580f62e720a0c5d50b460502495c3e319c124961f185431a65247e02a80d491e723cc68b43af80820eba48bc1a5034604ec63a41718a860f9c0b88c9e8fb30f9c448406b80d61f62479c5dd0ba60ca2450c0a519f2163c698486f805e020c2c8c00d015d0c26250830882db16440b6482d814a05b236dc3dd181600fc20483d50db6106a3b6c34918251d7620380a517451b7620683fa82570f84205841b0a6e36ac5e8812b0db7306c2aa45eb8eca349a253c19d1889063e09d8197031d0bae0ce842082e3155c29a84a680d705c4035891719ce14fc49c406b91420bac035875d105a1db449a84010c0e24e4679891e85d72284416876d126a10042f485eb0b32172c3d68125127201ac3ae876d126a05c409d86db0dba14fc1f3855b0d5230743be848508b6017c48f83d306da323468382eb12560b547708d2c80d705c409d86db0dba065c06489390a7e0f9c0ab83e700fa01ec035855b0aae0e6c22d8477094d1db6642817182e224d43b689310eb91db60b8893507c21db41a486a08edb20b4437815d11e62494718876d1c752c060ae80a506a2347a498c19d1bf105c64378931024a24e41f3882d0802057436d86dd1a0e05c42cb876502fa3a3c27884f318721aa2498c82d10de057449c882d07ce2f4449883cf1a96182a492c0a512490c5625e831491870f8c2ad45b982723142184c3e306110e962d985b90ef210941d248c1968a2cc41228a6a917f072c6e1848686570c34645832a90b3135c76e48198a6e0f6435442a9836a06cc15447b987323032028c13d00a11d3610a8b008e9304fc09d82b68d3f230c3dc83e10d3e1a86205841a8d3f340440c819910b206741f086a10d3e0d243a488c70a7e1aa46de80890ae614c42788d048e931d24460874d1d12163c63f88be9a0337e43dc4c1f9892361c2b9473b86520f4c1ff873a894b129c2528543183d32fe5848d5d167131a6206856a988f09cc13d8b0e978b079c5ec4781880a311a3bfc197194d1df61f38d328eef06246f4476f804a112c172839f058e1d9e743848a8ec3089c6c4475b88aa085c6da475388161d823a7cc3d197e00c4099472d85ae2f1238fc13302a918ae65985110ae518a6396871f0efa18ac314857b0f021dfc29f8573193a315426e877719721dbc1a6876707a60ca439dcd01082d1cb638f877d08021cb238fc75b0ea61d6c39d840b0e9e31a438f47538efe1e046228753033d1d863b08ccc9dcb059c15985750aee0f241e08cd718e91d6e63c875a9dc70ad462b47618a7e391462a85668ea71cb41f3862b0c5214fc3ad8c490ae61aa463c87611dbe14c429a873b0ea6057c0d18d2d199a1ddc1a480c31a420ed40bc876e9dc30e641e54edf997e30f409f83e70a7e1aa46838c9f0a6214d43018475088a0a3c0f18c289dbb0aac2b6474f881605dc0cf83e108360d241bc877708163b743a784d70c5618a42b38c550f013b763b7830d19461d9c16b872d02ba39ac2cb85d30656030c3a94edb87be14fc2a94ed988b215526f0c31705c60b12210c3e10841))) (q (q (ReplayFast.packedGroup 6 0xdec08884f5175e04244c689c7063a2722353c4f7058e0f7c06e80a5016606e429f855b08b63334205808918ae341c2508bfb071615b419882ad04ba0a644c683fa8b8b057405e86a68a7305746118c3102f510b617e8390874f14ac5c741c18a8212442ad409587920254040855d175500fe20683951b5614dc5e88555185e0aec22e803f1cfe150429e8eb103821112163c3a70af60b1c4778c57085a217415a88ca885b0b1c1d3857b085a171446288ef1a0e14fc35883cf0a7214d42988d2d11c61f041f6835311b21df40444539874e0b1c2bd88ef0a7e32243e042c7874e10b429c86ab0a7213bc1d3857b085a14fc62686ad0a5e0b1c359812707f91ace32f865d18a91ab62aa849d01111aae46384ef11ca0f3c466854b18f2217c1f6834d11bd14e668386ac885b10b435588e90a6614e41d3857b0d661ad44778c530d5b395446646ab885a0e9c355857b0d661ad4477840d0ad639f47598cb30ae63a0c14a82ac8d5723a4216c3a70a7e10b46178c890f7910b621685370af6239a1d3c3a718f223221d3c3a711d917c62ed85a71a710e9e2f888cf10b6058435686ab0a7e341c39685350a621a7c69688e1018623741d388eb02f305e41a783b51a411cb629f8c890f7d1a9e0528e588be3312446445c79652298c1228b388b8b1abc2bd86aa858f0b1c46a835f11b516d60ce8cc68b0b14dc634454983a637742a4857282d7006400e816b1a8116066c28bed0ad114162038b0089c3332c6478c1289930b541a482b1056a15cc468885f066a058473088e4891f10345f7432b85ae0caa228c0c1065510b629b86a6874f1ab469f42c7858e0d4c65042c791ae0d34469428587fe105a12dc15d0e5908ce1ef8c9083832fa42b341b785be0b2c69d41ab808a0b9403181139ade108a054c4b71b2502366838912804306dc0108215022628340548aa9154a2a9c107803b134612cc49c80b3055a293406e810302160a4c4f08aab008a023455781ab081a368c05a844708ba00545568507037e04cc5508a73004a07020d5c03b180d031e1738422811b02341248327018e06aa0e0c1c10466018c55685850a0a179421142338a2a078412c41c185be0b9c556845d0a2a17120dfc4710092091445f41138152008410a81bf091e2b4c50b811313e22bba089c20f15a6085450b8ded15e200e417d8af508a2141449c82330ec2295c0ec89eb15760b9c08941bf81521314107883d15c611ac5f041a988de12242f985b3048e06a2089c4710912370c3bc40a9837e044c0108215036e083c0548aa5141a2ab40e08aa103c2306452682851556147c085825a850b0114014845305c637840718db2838308545068aa50052114c02389f115560b8c2e38de0815306fc02f81130152008410a820f03822b5c50d803905f60a145c8842d046607641638ae104e62bea163c11d171e10f409682951a06392a142c20f00720bec57d827d14f907060108215041e07045e28a128383083c52841bf8226008410a820f037e07044f389d91bda27ba0e0c20f1bce2b5c1d38a1a837f06dc4f081b7041e0084552821509c22832089c1b7004208540df811305ca0b841078aa5038228320dfc11305c20b940548021042a131410781bf0ec227640e0c0b30206042c4f641bf9426279c2c08ad4822702a40108215036e0a140898aa50466284a089c285015200842648215041e044c11981bf0ec2070400189d9085207541638a0e82270854107823304ae09640898a0f08e2091450380f714ee2762089c5b5140e092450f847f0a2e044c0ea45b5890a0b0407b80ff060a22b450c44c9850a12141608021042a06dc1078a0d04ae040c0858aab060a22b2162c0f101650a160108215036e083c142802909920b1450689e109c3040c05942c58992278c2388453042a079416289dc8993114c10a8aa513ce076c50e8ab508e20b166458778850b008410a81b7041e0b1423884c9154a284c55a803903b60bec56d827d04e62f8453c8acf085a04745c78285026604b41ed815689930b142388021042a06dc1078abd09920764507803905f62afc13e827317c229d455b842d023a2e3c099812d07b63462264c1b7004212cc10a82c5099211c44f1804508a6083c50685c71bc216ec55544c988de11c422985b513c613845068a4d15422abc07880551aea0ce45558505062e13246f044e188e2083c27045b588e2083c5528a1314a62ad40d78039011e015417d8adb04fa09cc5f08a79159e10bc08e801e858b114c0108215036e083c2da82c5154a284c50e803913ba0bec56d876f09162b6453c42c58b6a2acc0108215041e0b14270c1d9141e2a8c52742c5836e16d45598453004208542598a0d149a2a8407880551aea13843b382c489c30c945268453062e131c5558489067217cc55785f109c116d62da8021042a06dc107877913ca17e42c18ac113c6011403180dd158a07640598a0c958b02cc5074ac1836e2a9455a83af03b603746eb89e693c72af44f181d913c12af60ef81e5154116d622985b51a0a16da559cabd058e008410a81b7041e27745598a1d841e2a945098a530066287255ec453004208540db820f048a29dc4ee8503091217d42e182c5062e2acc1d78a13020a2b52559c1e5141a2934017810319dd277610789e113ce27644ee8aa3807224e253bc9e51423) (ReplayFast.packedGroup 6 0x36f2121cda904860502210c4571a5e069a20fc04f1ba50fb61b1836f09990e1622a8b8c853b0a742c3875a853b00ac18d80e10155048614e812117990e0e22a8dba86a71b5436b857b00d624cc62a8d070a7e248c26e84ef197224a41a6873b1235083603d8c1c832b0674210417d818605f20c9c40b083e1a841f0819e831f0f24673412d881a1eea073c9170325017e073812d031e017c106865b0f7e19ec3428ced0a5e190418083d102b6182a096c18f025a06541a98e050c890d4e624819486030afc1cb825b88160fea0cac18f00be192c0ca820d8c76063a0cac7bf0da21b3c1a5853f0ae61d8426e86b7026e096c33240eb82ba05f202fc05f025a1b9c07582b10db103ae62b818e81cf017c0c780e710361942073c187031d017e0c7805f01ce03ac641812d0c96105421d843f088610dc217820d0dc60e0c0ca420d869a174439d40eb825a320c37240e7831e18ec0c7805f1a0e0e0c377864b09ba039c343873b0d09039e1c180e70dda0f4c377864b0a7e0fb2073c3830dde192c15d8dab09ee039c2e985e7050a34f41e986f081cf13741c183291cda1aea069c3d30652174c3ae405f831e0d4c1c280130032034c18084150c960aec15e861907120f8c24d830700be08341ad80eb0d0e19041ff83cf0cb6105c05285ef0b2a039a075c2bb1b560d6c07586710d3e1bea075cd3d0bde1654075461986b6353c30c80bf14b210540d146198576002c00c86870c821a1416180af148e196a1c2c415071a004c00c80d30c960c0421d843f088610dc2178e01082a1a4437f81a30c310d4e0c78c83060204b432586e51a0e1ae426e832d0ccd0c06313864b0602187c1a683ff061a18740ae85a10c410c060968c830c45083605f8352832b3804374418f8cae1c040ca812d0dd6192c312871706021bd41a5818f0efe1a520c7c195033a192c09686eb0d9a063c21d8019086e004c0bb80db14b20e1438d84f504190c06709830088430e1421046258cf204b437581950cae1dfc34a815d0c9604b437581950e02195c366877f0d2a0ffc36d830d0b41063e05c80c3031e1a520cac6570c6a065434a864b017e1b3433c815d1c6216942c98c7f0e01065609686eb0276059c00c8013056603540ca461986a2346a1acc74b02810d4e060867c841b137c52d4173832e04ec03a412d82e60d6432583530e2e19e4228815f025a1c44106863506b6362c0528700841b384c32b412d825a0834370412d87ae0aec005801d081a04b41d5417386a60d640b984518e5a1c6a1a9c359103a195a0b9c64b02e60d4c22882930e1e18e2228c4510526318c3de44518c4a0d2c16b82930e1e1864228863c8c4b0a4c3878648880f135c0a0435382e6192c33483530c4a1bb42038b010d0a32143234353870a0bac323420d872e0af41ed8e0282e70d64325869d10b60a4c21d8019086e004c38b86f518f20f4c1a986790d9a08340eb815f0802105c2f385e90ba616640b98701014a36bc19486350492092c12a8b2490b70d6432587170d2a1bd40b083530e020c341ff85a10d991a761ac869c903b0a4c387c40b190a05aa1f6c3ed0d791bc638783830de10fae16b835307d51d9e3b3827315051d762f382848c63380431846d39c0219d232fcd8f0281193e6238b208c830aec320463b8a7e10ec21b8eca8337066c62245d189ba341a1acc5d106b20a4c3de43598ba20d6431d86508ba30d64325881d10361944329865f0f7e1b4c31c86190c92191c327815f19260b0c2ce85d10eb920761ac881d030e194240ec43b087e110c21b842f0dee3802352c1970d491bde0cc8c448c8336ac34643598c820d6431dc2bd072e0f9c701853f052639921acc6410c76192c15d83591b56193c1e7853f07da18f21acc64b06b21bdc3294641903631e4320481b8276387a3e1cc7900d51f0615d8dab0e1d061e29f81870ec11efe1bf8d4e8f7b102c0b54285869a0a121c1c3831a9d1c2e15d8dab0e1519c615d800b003a00640098dab0ce11c1e29781b8830f315c0c38c448da70aec005801d025a37ea325c64b0da6381438347bb82ce35023b3ca8304e22a223b0c3df1c4d1d460f48ec68e973404553472d887e110c217843b086e380236dc3491c161bba35ac4b108aa132c5e38dba8d6712ec60443f587ea15b2358c29f07f51abe08480b2843f087c14d8e288643174419046a783da35340fb46a5827624d2351c5431a1d1a7e1a888a08cbf066c663465d8a6e1b6a2e4c37b05d5132625b8e5d17f50b1e6bc82fa82831724163814110be32143e14141858e05041f087c282832074163840b082a106c1a4869f028223941bd88df0b8a1d420a0c2c70816106c1a4815d018605044668599185a152c26487810f8623a41ca8e028b930b1c1ef85c9037214fc2ad840b1a0e310432f865d187212dc2b682ad1892206a2e4c5c9058e0f7c0dc853f0ab6116c0448d070a62124c35186a7094e1eea351c4f10d461a9422246a7858e1a9c66683df0a7e156c04484a107151ab625b84f48d57062406b46a78b920b1c35186a50ea5120e5fa84828b931a9c16383df199a02241a481b91a0e2fdc29b85350a62121424e84a111ce1abc35888d90b9234b416b88e28d4f1a9c27b82c703720f7c29f855b08b63114666840b0112315c6838537188212845fd8d1d0ada0ab462482990e96)) (q (ReplayFast.packedGroup 6 0x22641918894867f0af415f833f00bd0cce19981408ddf1ebc3d980d30f611bb6627855a844b08940e144ab880612aa375c8a91156229c06988a48dd31034299856a8c2f0af430b805e8dbb04bc0a44547952609c45a641f9951a07e4540449584fa2ac2220c3950db9098e2208547003e098c296401b8012006c09941c187ce070461c849519111b9e007800302651b961ed82c68dc7313c2ab46db8066379c17d8554858f103460182c68753282c10a8a94858f0b1c1d446b98d721b6c10b874c8db728841098a288db31b6413c826f15211b6654b8a80815b005400380ac8daf2e9414246d5800a2a62364c9af084209cc4d546c788421b1a0fcc1f90d911b4600a800701691b3e161835f19f91b2613c8a8d04262a52363c12107f50fd629f88c2854f08c410d856907ea0a9c58880151b3d1b16553827914f504f6555826f15bd01c609e80708d8715ec40a46c19912068234ecc550d3905460a88c1c8d7b0d9c69e81270bd2166441646bb82aa05460a8813b03451ae65858b3b042228d2103c0bd01821a2402f80dd0526081c0d188810a7e3b7c73246b789060a3a103c0bd018220240af88810a7e04ac43f8127037214bc621885307a21df443b416984121304103816907f50a7610b829c8d5b1ab45a8826f16191ab613d8273160d1a7e2068e2e8d3b0f8c29f8cb687830f045d78c4e87bb0f745db8c0a8d2b049c3c08ba91a2d1a461598d608d0f012c19c80f90d0b026406a467d889e2e3222ec4291bbd0bb6298852c831b19f448840978d0a1b0a029c4750ae21174176818d00a638b404b8da307f50bb622e82ed0796128c1ec82ca8d0b15ec363405380a62fe233ec57b122512965a58a4904222c8a02dc47f1bba075402d84a48cf735dc097467199de000c6ba45eb8b2e0ecc2f5466982be30cc1f743a1857a017c2a083a08ccf117422d83a88ccb001c04246618a7e0f7c32dc1b908b6156a32bc97d0332221a324c15f0f021f522b7c893033d15661228249166908e611c8d5f0281139611d8cbf0281112e2bd806a88430e6c3dc42f787ce317212dc25b05ee275a1cbc1b307320e5c25d8c8684b70c6412d43f184fe326a1cfc399072e34da183c2350281089e18e8420804b00944da41cd872a0e6c73c402589ca269c01282271371009627289a7039a2fb41f8898309ca269c0e68479133e00940ec81e7136226f40238471060e26ec1728d26860f139460189a6839b0fc427289a7072a27041cf830703b2079c4d889bd08962f6c4de84711306011c4dd82e5091617cc2d981cc860f13944d3803d13060efc1e083b71796070c4dd845f137a15641838648873f0fc44c1899f004a13944d3839507860edc0aa839f03b2079c4d889bd008e11c4225876f13762f7416f8c8c873f13944d38395179626ec1cf87b487e313944d381e50cae39cc27289a703ca195c73783f1044e08ac2b7465789ca269c01981e50cae089c1158e3507e215ba32bc99f09ca269c0f2839507820edc6798de7179611a44dd89c10ab20e7c45d465188ea0e641cb84591a69192e28886ac8c930b944574647847a0502272c27904f609bc4dc899f138226dc320898b0732139421e4641806e3b0a272c2ab0ac2050410b89be88330e641cd8dfc86e30edc1fd433788e6372c73a84e486672d64518821516710bde18e89d284b70c6c4ea41bd86da0dc44a540d180260064068409b8c8e0bdc0c48777066e03ec0d184190782067c1f08333079219041bc825f04ba31c404d825b1b320044009805500de07cc11581bd0986319a323c18901f60bdc63885728c8b052414a876689570f44636436989560da41b2876889571d8c1b8894888ef0da42e242f7831203ec17b409b81f6062404d851f05ed05260a48a8504f62a7a17bc1930345026e07d825d01360aac07d8189056e068c17b83b70c8d0bde0c480fb1c5a306412f81eb05ee068c64b82b7033e1d241f0828f079632ac08e80571b3204cc20483fa85ef062415b87770676395212dc3fb0666106a04dc0fb04be07ac0c4819f03460f8417b81550786014c6cc80d10136096a17bc0fb031238b417b809701363b0c12d42f781f606240cf81470c8a068c1f0877701a2015c007825d1c5a04cc76182f7081211dc29f841b06660dcc70780af0955191607d8189033e068c1f0825f03ce07ac12e8c190eee0adc3a48cab0a960a3c30181b90c8a191e1f88e5518e2106a322c54b1c0632c423b80571ca2034404780990481096e12d81a28c83383c64b83ca8c7b069c1c28b748c771d5c2bd840b0ea9189e01180e500c5107e0ef841e8c4b291458f82171709188e6968d0682b7056c36643a18032004c06884ef068d056e1d086c500be056c31186bd06ea1aec1a482bb1b561b041618cfd024e1982311c59502b50e8602f8e5702b71af4311805f0576102c6a0815b0d9a14fc66681871b561d841b9867d0d8204dc35d840307a205ec16185a3091a1c1c1d046238e5a1b22310c08f01e60ce448f461f889211bc2098cdd0911113628b8d6c884300a4226402d805a108230ec0231ba9110e2a58c1e865f02fc197421f8736110a105c20b043d18660798d7c8bdf03b4726443b857e10ea2e8c2291bd9130604f84c08b2b30fc02f45419c0e017a24dc3db1a550b3672382cc88870f0c6bd443b9d16017a217c54108f6) (ReplayFast.packedGroup 6 0xc82330cab9048a2b0a324c199194d177647c87590bba24022f1c57b1d3a25144b785dd82be0d9c0528d8a80b700442f187dd02be177402d8c79081610743f386950fe10d5606182d706aa3482323c3550f5d016e008805b0bba152c40087cf024e31e464e87ab0fee05746118c3102f9190e207892680b7004402d460b911215ec445460980961a122f5cc790b3d178e62485dd80221f6a2cfc44b126d120e4a2857b12850fae38a857b0e310e862b984d318cd07065318697167106d61598576811325840f6405b9002006e2bd8802802314fc02d83a11d4600440ca86f71a0e06d47508e6501123b6c6668517003502260048017036606bc68383eb011106d602d80111d6e017c3a940898a2a120a008c05b00220e8200dc1b3035e002400b801b09ae158405a8d5f0111006e0d9801b055608ea00dc1b3035e02246d086b88023341c27484ef0a7e0e74644852f00360ac4008401b80be3a840e040118a7e313468384e909de315c75183e7036a39943a4859f0022002400d815518a2065c042459f80be07020dacd070a7e36f42898c4d09de017c2748ce7038206d40d7868f00361a0c54386888a17003c09c8d24847708ec727823e890702bc21dc6b90c8d0e8602d83a11a0e0f7c5fb851319990fae2868d068743016c1d08d0709de137429f8c4d056214bc67686ef0f6d0e8602d8c570742312415a853f189a1e743cf815f0d2a1e821d0c05b0f36320c1d0852f0a7e31346ac8d0709de017c62a8ea50c850e866838ced0a7e313427784dd0dde1f5a0bdc0c307d605f209bc2bf0741016e09b805b02f601ac17b852f056214fc37b806b1d2a0bdc42b88730a5e1df475283d110f1098637f86fd1a5905ee1ce813700b61bdc1f3853f18ae15cc0bd826101ba3334205865b02d60adc3a48ea1193e0bdc62085311872188c25f84b7097a15b415686c7051e3a5c1d7839b0e3e078c0ee81550c8208f221cc50716a9098609b805b02f6315c37b8261056e0e4c17b43af85de120a158c15d056109860bd8c570dee14fc2538737056e0bdc2978ea507a21ccc3be873882f70f9c13083af199a0d24205815d0a7e15cc26e84050372156c2978485087205ec1d9860a8873168c2d285990c1239a42858141098a3b721d7c2610dee198429f8573189213740dc85310cfe2184340862310d20cb4433426184c206e41c9c15d0a5e0ac63c085eb0c15098637b8c49094e1cd20b7c43508710546117814080b704dc02d815104c2068c0b78c57054e0ada0b7c26103460e740b7806a84c3315c15a806a82a315ec0a8416f8e9e0ac41308c3482a3016c09b816f03460544153cea11c0a1bea0a8c16f073a315c15b8d0718ae0f9c29f839304be09745fb877d0556155c23a849903d6079c1c882a70a62054421d801b0c462e4c5d982408727068c56882ab052e0ebc0a0416f98f2320c1f3853f080a245409387ad0b3617842ab889f0a5e1df41c983d11239016e09b83e7080a05bc02d8187103a341c035813f1d42381464f82f7188214bc29885350f6634b40aa81251ab617742f187650b3e1eb4439893d11ee05740be416f8af6016e09b83e70a7e0e7462b8d0702de1d2470f8187056e327c75082f7188214c429a87b30c460554301828f0c7e016c1cd871e8c7f0f9c3be81e103ba120c4e1826f1351061e6ff8535030d066e59885031665061e35283e70a7e156c0b98d0882df0f9c29f816f02ba049c3c085970eca05ec1d98ca9188505be3bf8c4910d904de0b7813707be066c6418ee3030e33341a48d0709ba0e743e881b90a5e14c429a863f0e3a1f1469686491d4a1f4c2cb83b1018233620cdc19f186d04de3e1819b0af61ea409b87a283371e9c09b87ec82df05bc0cd816f0f871f1c2bd87c28f930f8c2a947c798f21f5a21cc43909e905be0b787c70f420e743e48c45199a0dec08880fd025e1fa409380c314951f1e0b787a38fda15ec3f7416f9a0e13740b787a90af61e9c666838106f61e7c3d1812711e505be29f815d026e33341a4838106f61f1c0b787cd861a030c69083b519c905be34a87de826f057429f839d03421f8c3ff87cd025e049c34a8539133a05bc3f2813702fa0f8c65887f4903b312403547e382ba315c2bd881d056e1a543f189250f6d20762bd8c490fad05e606181788f8f1a543e3481b865a1be23b0c97f0ffa1d84642890d110e102c76a86290fd711dc37c456f8566039a20ec56f08391efe19486f88f7b31e444347618ec225f21a9c353125d1eee1b2835f12a9164600185908f73086c059453b8a760e323dac3f30ad51ece03e8e188f63065c62547af818633223bbc57b12151dbe2bd88848ec315ec4bf471f83aa376c001871e8ebb168c2cc8e68868f0d1c02f47558eca38c20c8cc4f1899063e0c781908df31d744b286f90ea91bee6248ede8df325a43f586fb0df230ea3aec75d12ce25a437d86f90ea51d764b484f70df61be43ae8923037219846668d070a6234b41c5892511611d7649887ea8eab15ec4b3428b96fe2c6c10b8a4085130a2414584828e9b002400883e707c6020a39dc4d70e0d1cb601c8ec48e3730e42b446d18da2360a0fcc1f916251c4606987f283f309c40fc470f9c6e0bec2b447078006003405a4701808e11c46b841ab805206aa37ac1d7090215ca378c43703ad185e15f86168647)))) (q (q (q (ReplayFast.packedGroup 6 0x39f20bdc03f002205ec3de803f01d600440bd894102be243437c840100361684308897482f704dc09f801b0a82059e2a58dad068d04b61e9817a81d73124075812d007e0b0400d840d10b20e4c200814110e21d7c47a815d0eba38c2096c2c10036059c15982a9025a39f2075c13707261dfc20082c1003600fc2a0839d02ba0e8c2068d8110b2050473585970eca23d407586df0b4202e44968e33061e3b5a1d1c03f124d0e7601f8870872700fc49b432d861a0e4a160c01b007e00444be82c10c5224cc00886f9007e15e4277890d018225d2160c03f002225f420086f9026e006c49987b1110e05742bc84ef121a16844ba4137802200fc3fe801b05820cb409b8655068f152c2b984ed09d231242478e7118e50cb663c82c0864318ac28e8594858300fc3ed42b1855605020dcc24f028105ce15e82bf068d006e008803f0ec2006c0dc845109060fac0af82b1130210040c6817311160b0406c8e9b0b4225ba160c03f0b3d0ac601f81b90906057c008876100360fac228857b02e6182c0c689370a9603644bc817912d9036672a854b027e0f6c06c8395196234b4299849a846704ec0cb8152837300fc624859e82e700fc2f5401b82e600fc00d4173900200fe00882c102e600fc0dc8537064106e611985b507be18a40dc86a305621be42828ccd06f222d2158c1b907be1a8c42a41b9846616d431486f90372395c683886310fe137419641b98a0a395c494412b8a6e0bda01fc173037204ac01f428d8efa0e2a01fc03f037305cc1608011037231146668543051a0bdc2988535193e3814750813f0a86102c66683df1892341c6208623187212f425b856d0d8e0a3c1d7839b0c7e1c7a146c40b033e10741bd87a50ff6057414641b982e60b0400882b1037201ac25386290fd623c20dcc4a70c521a2c34683df0a7e341c32d84dd10c606e42988d2d103621fa158c0110fa90a363f087f306aa1f2a0b9c81902e60b0400882b1051a0d4e17b8ea107ce383462a428d86a61be475b805f05190d4e441815d1d6e0e744b889090bb6169c0be42b1925e0ac41f3853f18ae341c75b8ea31cca13a4276805f06a630e4448869d0aa60a544478568856321ac0ae86f91a0e3adc26e84e909da017c1a98c390d3a1aa43f082b1079a05ec3f9439d8e121c2c6838eb70d3a13744b887bf12a505ce1608011073a3a7c0b984010df20e8c0ae857b0f821c3468387770ff6168417b888d12e50e8e3b781738a861c2c441870902ba312468384dd12121fe41f3813f0df60bdc64f81a30a6a14c462087b30c4605544b8860302fa030c14781730b490e760088819089624ba1bec05f06fa0cfa1c9c34b19a50d4e37c84010d161afc381815d0b410b0600882c10cba31e464287d48643102463283df07ba199c2aa426d84da2eba02bc057067a1a1218acea11c0a184a160c01118ae0ad440c83528563240c06988fa851b3adc68384dd0e22193434e87e085070d0402f427382ba057c43a4235852e0a6c146422f842e2852060c0c11901019e2118d6f00cd05ce0e485bc80b704ec1f381971c42016c0b18d52824f00340eb407d894202543be405b82760f9c2a18c3d0e9e05cc1cd811d0d6d004600883a300b601f41f0812709ee065472b840b0d4232141a4822f02ba1e042cb82350a9639141c98566846b1d7c744892c845f0c8439e4127824e0e8c02d807d07c20e741d9817708161a841608c2d1caa0ac4139827b0a5e2ec42b382ad046a08bc5838a810d920a0c36a8ecf066a0c5476042c180fa016c1f086a1069200441d9815d0f02165c160875f1d1224b433f892687670b0409380110746016c03e83e10d42321443a888b0e7a057c432887d0d2a05b443d8373040d0e8e160801118920ecc0ae83a30f010ece03e8c4900b6192400888708583016c498807d80221014344807d024e0b041d983cf082e103c0ae8c230b2e1d9429c854b193a18542ee866902fa1dea29cc6430ebd103e1e7812710ea1cf40af840f10f9105e00882c1076601f42f143b38582049c03e80110d1210144448785128619a448842c1824e01f400886d718920b040ae8c2307471d7c47a87550b2d0b0600886890dae01f439e86bd10f901f60088689080a01f41e781270766105c308853902ba308c2cb859b0eca17841d18697058205f44b186cf12a22b7445c4539824e0f3c202887511021a3c43e441780fa0044344857b024e0f3c02d84050c16308c2cf85970b36166429c8e550ba617842f483b509ba0e8c20b896f19ee0b041a4835f12f6257416c8e088767049c03e83cf00221a2420283b3189221c447a815d1846165c2cc87650bd203ac0be8417124e02e4496835f09de2e8449043b380fa15ec40e407d80221a2402d84051112049c0ae87810b2e166c3b285e10dae250c2ef83b3122205f44bc807d12d91b5e0088c49126d1a260088c790d121b5c3af86bd124d1b5e34483cf18f2049c02d8011080a1dfc2cf8611123224b434789268d2f23e448089070d1f1b5c3d6468998f2004449b416d814a05b45ca4683927e141449d407d9a2e0e8c03e895a8c2b250c43a893b090623e40ae8c9d127e1686186834d0b4101f616083e500fa0ddc30a468189de2e8233fc67f1cae01aa33fc01108ee23d2190c405111621d443e8e571946057c0528c93110221ec2ce830d0586) (ReplayFast.packedGroup 6 0x34b2016c387087200b2075c0390756001c27484ef09da017c38d403981d615a45ac800710a2140c5ab8d91035a210c2838b5508d211d425182f316a60c745188da503ba208c1e68038835b15a400384e5097e03ac4e28b5907562144281850716ae2d5423a8d911a922e5c70082fd0a8a05ec02c81ec83330664518403980720774057808f0b8d03ae0038569102e210c1d584ef00be32d427b8b59048611a45ed835d01d62d4c5a685290572114c0d6838916ae0c74518822117c22ce410784b3173617f430084270bee11c459481db13f20b9421143898a262d5418b8842848713dc5ac84e504862c245e08def08aa083c5a981a70b6215f42f284cf09960c5c2128b550a262d5c24482df05ca0e2408289f8879b088407985c68767038c531423b847615a21d7c10503e10eb60a7814b07950eae0d781b309c90e8e2b485311a9211d40d984bf0da60e4a1cecae915c60c5c572423b89ca08ec2c04393836612fc38d436b815e00bc0f6435f88ea11f42ad4333965e0c5c596432b86be2dc2010c021028108861108bc085f3110c0ff416d81ae339c6e3408583de11fc6d8402d870e2d544a7831712d5001e0038b5916b613ec33a8841005a06bc2b485730ada11a463383f3081a130c5ed8da516a60c745184007805a05b45ac85250a4612741958b53092206bc17c8a31010a0c7433685690e3639bc7628bd90402151c0038bcc85f300b40b68523093a1cb20b6c2f91022148c2928b59005a0ccc518816d063a0bcc5a9433385f2148c396802c85f300b4291849f03ba2ca40f489f916b62d645ef8b5309f60be4518831d10850be66d2817d16710bb62ae8552847f0264733416d88be12a42b94085847e0cca028c085010e0f9c028403785ca05b2016c03713f200b41078243005e1394612810182022b42016c03713f20e4c2928b5516b22d6c27d84b11612090c4b08a63007e2ca40168b5705f2078c5a98317116500b65ac8b5b09f61154237802d16a60dac2fa8c2b05da119c5ae436b96b22d6c27d84550bf60daa1c9c243006e27e401784e501260e4a1cac75706ce243a016c2e100590e4e08280ae86f311542d6410988de11cc59840b588aa36dc1c1403b85be0b3a01bc243006e1494272809316aa2c245ac8b5b09fa042410780b5108200ec18b8b5282132d6c5aa84fd0d6900de2728b0901260424057803704f22a4a1b5cb5918022d6a084c10915a10d9653786b514d905a625b821d02d1030628b80c1053a11f46734361897e0d1e10d8d42866f371c6248174865f08c4059432b85e62f7a193c519085900b618b802c85830b040dec36703790bb627c8dcc85ab11941158cf285830b041b2876a8593043c1c842c18ee60dac3b142a988c633c214ec339176509ce205856c846733ec4a6836112bd08be1b0877080430084574422d95d208bc5534171885e05c2103cb1f148a08445a441cb95d6091c561419d9bb604520ccc9f901be298a0bec4b5008e11cc12381cb1cea138a0bdc2ef094505e61168140803705f4061801b0b4905b627c861e82cf022c14e415f81fe11320aec0270cf904de29e82ec825300ec60d40eb89da13a4277805f0889036668384e909da3adc02f8c38818303fc63840a59d9a3a42038cd450ad100fe193824b066d006e2ec832c8023006c008803f00e224ca00dc0a5003603047318ccb00e200fc06c81990fb5030600d8ccb00e200fc075875f0fb6066406040eb807e01c400d84091daa1f6a06cc92710e2141449640c180e200fc49388f500d611dc43840a58036332c038803f014a06743af40a5807e1f6c038c01b082a00fc008840b00e21d843fe8ca307c2106c61b8ed512ae0d241bc86570df218a44ba8e99065501c600d807118f213841ea803f0f9e006c01f840b10061fc43d58c370a9605740cf841b02f2358a038c01b00e2102c1ea869f1bf604fc20d8ba702a901c606080a5003600fc038840b1daa1cf43c386350eea18cc3ac854b02ba05e406c877a80e300fc0608129014a049403880ea82531b3443286cb12020364282890680e3312400d83d50816106c1a48395007e09cc2a58e031caa0b5419a8071040e05b443e8d2112c503ae01f801b0eda244c4b785c511150306642801a814b04fc00d8e6300be059a038c68310e9006e01f8071002225f438b871500360d1c49b407181d6006c01f8011080204a403889410c521be40af80a506ce324c2ce85990b2617a43038957121a0304074897501721a02038c0eb007e01c4119891880e300fc00d823302f60b04075813707b610341d68ebf02460eac15d869f0552057c20086df1cfa3a0c2b98c6700e2248430385e90b32324c49342c18036360401f82330552100409287ad0b3217a430380eb182a1b7c3708921091e3a0c15683a11146094470842a9846604a401f875e80e30f6c1d5813b072a31bc164818307f60c4c038801e846731e40bdc03f01d605ec48c80eb02f604dc09481a307b639941e4860f01d605ec00d8e65007e04a4206816b055215c46c084010f5a165c3b28871078a34e436f875f017202fc6338ed1125905ee09b83db0252006c01f8e0d0a9632741a385730d261c1431984dd065d04a6094803f002205ec4994129826e0b040bd83db0466006c0948c5f00be00fc36f8e20858305ec07582b7007e006c2a082a98dbe)) (q (ReplayFast.packedGroup 6 0x2c0c01483a50afe151a1bcc0271bca0e0a152c0110e4506165a18a691632059e1d285a90705027e4f989df13ee27fc1d281290b52069c4fe405d806e00fc0a0824f057207ac0f3809f0482105c02e8167063611d46e3829d1892149404d81a5034606040c28575054a0eec0aa83a70ad10c6e0f3831b15d6285455384b106f21d6a18dc09b0aed059e12089f313b611543ad85b10afa059c4ff84cb095e12c476480c11409059e4ed875b0b6215f422a831b099d017620b824103660e540b38597074611d45d983350b3206940d1813b00ba15bc5cf800500320c2c2b88e3d1336037c4c84599942a037c52a43a387460bcc06f83648b2f165c51f80df14d1165e07280e31411059e1ca898713e6276c4ef8167049616064ff8a0513f615c44f481a5034604ec71e409f806e00fc0a082b90436023404f858102be050410d824f03ce0e7404d8b3f0b1b12cc58a80b51afa2d9a1cecaa7158612cc05a8d7d073916060f5857993f6026c4f4409f806e0ae401f8141049e086c1ca81eb03ce112c04f84670ab3011c2a9c027070615462d785830a8f019421cc2df0721027e22a8141072a093c0f581e7013e009c1c185af0b62160c2be806107db29a41228b4280c3011c030806501c60fb42598a60872b0044410409f93e627fc4ef89f708aa091425983a5072a2faa046c3ab011900fe01b82b903ce083c01f8241036610e427d86251a8e11d425f8df71766006404f825d19aa15a438d8b968873079c120820f05720fae221806a807f00fc10783eb06c216ec18443eb806e079c01f8507057210e408582c4807f083c2dd803e858b083c12e403f841e0b1401b81e703d60ae401f854706c210e41f580e30e96041c20b4547806e0ae4107845f14aa041c12e445f811a092c12e810715d5105e008872e807f083c4ff845f06c22814258803f058a277a15cc1e709ee0954128851f0a2a050405982b90c4a12c401f841b081f103c20b41bf889206fa01bc037000f004400340518a9e154465680508a8338d42b44539822220f2299cb330a0e2cba294c9e90a4b28540728ae48a470f641f18bdc8a332b9c2818ae88a2700443cb450595ca141c57444fd8022214211dc41304760d6201bc03709db0044361881286b3004442040378ad200dc0d983588637280c18d89da89d303ec41e4037806e103612081af0ad20d6606c84968687289c4fa80e5165d00e60198e34806f103410d8361006e0d64078810b061213041a1889d117a22dc01c834d116510361ac810b006e13a410782290ad215b420684ed082613e6008881489db37bc081810701ba36446a48d0717e60b7c4f48ab9154e2b8c023858c89d311bc1ac44a9802221321acc25f006f00dc10d836106b2042c08385210ba2024c61386c486b31ee401bc0371bd615a201bc359006e145c27484ed092e165438d8017001202ba24bc011102d0dd6008881e806f341c01b8359820e094c1ac403789ee095c10784970a42359c2b4840d1bde00dc1ba81ad0022208a24bc2570a3e0cfc25484971ace15cc1f984c318ce342c00b80ae895315cc6a484a889cb11fc6ee84e503a9021e217855b07c6021a272c00d18922e7a271cb631472085c58742ed9da60bb467a44e189c2066a25ec4bd16fe13ec5c044e19182140c5a3824514d912f627f85031709115e6de8ce903e50dbe1b783688827104c5bd850316f1104e283850916fd0c261848b7d09f62dea184c5010a0e2e120e2c46b008207141288be285c72f5418442e185c20b8a1e6cb77165a092c53341fd93fe276c07089de807300e459741a983fa281201bc03703522dd45bb86b513f906a60d384570b6215f420983cd16fe0b940d443cd879a2e6c5a4445388a627ca253cb7f168a085452042e385ce27f2170c2e105c6280224fcb7f1636059c520449b8892113c58e449188022dfa241c66114a911de129846f820e0082012c025133609144d943db95ce27a455c847107b5119e4ef824513ed117e4f98a0308a7084c4fb444d94ca2cac1228b3e88972c0c57f824514b910e60758b7a8827280c5028413140100de58e8b1f163627cc01b8b1688672e045a2824914d50bce1798a26879f2914515824914110eae0d681cb879e026c0e5423b84762dec1d58a4288532dd451e82151681080650a8425154d074e2ff81d103a608042b984291b2d10b623783da884f0bcc1d1841d084b11c422784871ae636d220ecb81049629aa20dca6d1412085c52e4417962a2db410b8a3a882b07440e9800d0865103e04d822c88130e245994405805a2cca200cb1b04262d120d4cb8516fe2c745a38a031666113c0d443eb94da0f7652e821314c10f6e2278df102b907f64fb81fd13bd0f561248aea87a727dc502824913bd072e0e58ab8879f2cfc5b7824716550dd633983751c550f3625884cb0826115458d43ab86322dd21d1cb1f049629721c4ca27042e2bfa179ca4504962822120c2410cbd0ae658c8217147d090e51380e114bd08ee72f831b062e28f2110cb2f13ea038c52f41ad835a2cd4593824914bd06b60d68559048e29ba0d6cb4904962982075cb4304262c6201ccb7d049629a2016caff04262c9a003c27316b200e4075853f000e2d5c2818dbd0f2d001e075803916b20eac00384750ad214d429b85310746139411d84a117b62d4c01684f10da6) (ReplayFast.packedGroup 6 0x29b4501824b170a13f40d584bf1a8e15545ba801908d2148c3764023806e00a400080dd04aa093c0178049009607940118d47000a1c3a011c395083a0bcc184844900461c0427e82df05ca15541e6853717b9012e11081408093095412780f1020e0d8422f8a54805f00dc000824f028200a40178413008f042c29c402f806e0004127814104aa03740148395005a09040f284e90282129c120846700ce0b946018428805b093c23740018002011c0148037005a104c25e802f0182371a017c4bd04ba08641078361082601240258b7f14862c74238849b1b6a16c42f2802e809712f412e8219041e0d84209850314d6290458d808b0eb600ac2d785890b06012c500806f00c202aa037c31d05920bd45b9404b88723af2024c4bd02b606341c9846d00962dfc5218a6d163a126c0248c051b69012e2818a6b14822c6c0248c050eb500b6000804700de097410c820f013200b40148037062201cc0258e490402035404d81a5030202042bb868706761104668823a80e700dc01480470002097410c81f280df00b40238001005200dc12e821900e6105c1ca825d0432018410781b3084e08040d281a3029601bc03c809f0616039c00c8b9e813f13f42b88dbc80e707cc01b4061939e29ac520841d093e2b9c06f8b79034a068c5008b6b010204ec0a7838f066a15c41e5402d8002011c10d825c800300a40168061008e105c0168037000209040f28395039615e4039809b02be024e5b480e5147501ce0af8524805b00dc000824103ca00a403984e1005a290c5368093140500b612081e50a0600b45358a410127037c1524073806e000412081e5008e105c0398a4314da037c5014073808e105c01b800104820794014802d04ba083c1ca88c108e2112424385f50bf601cc5cd8a6080e7037c1228a2a8003000409480370052011c0008311011e02e40508503082e02cc1ca84a901260d2430c80e90b2617b469e81cb06720e3c06a807307c60f5c3b088508127140c107808f012625842bc839d013616345818b43070635cc75d409384522f22030c41302be12f2000c047005200045368061045202ca030cb4716fe11c43bc85b70bca091424d8395082600be1c882df09150006023800104520972016ca010a0600b2000c04700520004017850308e2112412e8395041e112c1c180270b5e16c42c1857d0bca01842448439030900be2488b4514d6059c58d4001805e140c238844904ba0e54107844b090e17cc2fa85b30b562e340008cc4805f28044608b1b005e09e413d826f031a2a745c18b61023a14dc0994047805200dc049809f008e2dfc0948a4313a2094426084f714da02d40f28a0301be0a940d5824b16ea2e145b6804108d6361c6d18e0e816b094427b81be808f00dc128809309ee00a405a828b03ca15e402383110892044a188cb6b01362b9a145c40f028102d604f8093006e094427b8029051607941888d87016a0c6c5b58ae705421a440d140b59402277c2388449009202d2188c0370052024c14581e504a213dc1848311083a0c6e23884491422121a188c2a50b3215a40d281a308f204ec60b8154861328044ef8a0508920a76024824b19f10a2e128814109ee088614581bf8282106c024849b022711c405ac4870be616cc662409f812600dc128814109ee00a412084a703ca027c5a38a031486011c0be8b850a2e2dec17381130c4d027e049803704a2050401484a708e209040f284f70892121c2f985b31ba2276c10a89f6812700dc046c251016500b650089f7037e277a014c03703ce00a4016824f0282102402ec107157100b6014803703d60174049802d04ba086c046829d0a660d0c20b408d805a00dc014805d0126097410d820f1666027c18d402d806e00a402e81e715fe07ac4fa8b33048200b459384b3011a057c29980b51afa0cca046c03700522ccc02e8093011a027e27d8b34812707ac0f382510a3e0504204840501260d1c3388ab919be13ac1e381a480bb00dc0f5802913ea297c0228b3303ce017404f82210282086c513837901be105a110c2c5013f00dc01481e704a20504059840880bb07ac4fa8a5f008a079c57f8027166600b40a0838504a216bc2c1805d0a8e14ca02ec9f514be011420b8547044100a601b81eb03ce00a4501805d0482290c04f814104a2093c094804714da0c2423a8bb3064a2ba406f808b034605dc258861c861329b45c2824b0573341c0c6409f806e079c02e8029013e09541078241163a0ae41848d4708ea2ecc6c383a306220f142ba82a104de138a184c3090747044457442b9841e0faa04fc03700ba00a4521820f03d6280c12e851f093a2dec07280110e61017601b81eb0052280c0f38b1d004e01740a0825104362d1c04f8a6d02532db404d8ae8813f2c741d28245170e16a40c685370c7a1284689405d80522e7401fc10715d100a601b81eb03ce0ae401f8141049e017428384fb005209041d1804706f2027c094829d88ea0a721bcc24109f60de425781a302ee154c58f8a5d144611d45d9808b01be187419284b1818a162c2bf44af8b322a9c031c3830b5e160c013843900c50de6283859706f22c621d1c9870b0100a602e84fb006e00fc0a0824f057207ac0f3821b0052027c0af812995d6026c5b7409f8a0e141404d8b688053141c04f8047030a04a42ac8b1714ba))) (q (q (ReplayFast.packedGroup 6 0x7b423a8e52805700ac518414b8682157c094c3b90d51047e1fa8386823b06cc2e3869a822714fc3e44109823e099a083cc390dc503f604d852881d7369c2e34093812627ea073cb550a122d5a072c52d1725038e4a3823281c3019c0a040d581c228c204ac5110a1a07ba02ec2bd057e0a0a022c173004d00fe000803f03660354022809917ce341c04a404580ba000401f8173097606cc2b98c671a92011206ac00101aa00fa070ca6301c22d5206ac1b3011a135c00c8be680bb000401f80d508ca017206acdb902e602d625d81b319290176000803f036612ec10e8db902e6017406a80b51c4a312412c8d0703e601ec3ed40d5800200fc10e825d016b00fc00081b30641017622c8c94808b2d5c022844716522d6c14e8a6280572c2402e8a6316a600ac0d385871d69018e1b384a8807f341c01f405d96a60c645aa403f80ba00fc019806300021c3c0d7809588a2009a030ca3f06ce2602022cb5b09fe2d5a01fc045007e2ca459c8b5b13f22d5c27f817c808b017401f8063008a0004030849718822ee404a80fd15a10116031803f008902562b983c5077606bc19f8303004e300a022cb2916722d6c02289f9012a11cc6e484b5016a16dc5aa85bf071a0c9427340c789ae1c3a062c9f9146203945aa40b7846e02ca04fc37d0119025605b8b2880c7000402e803f035e15cc659804502b500fe04a800100c600fa04ac00100c606b415c408b84563612031c3ab013d017603180950472022c02e80c5093a0ebc293405d8116025411c806300ba031603080c181da07b202ec08b012a08e41be805d017303bc568405d8002171c02e40b796722d6c0be89f8816b14045ad408b8116018c04a823900c2023c1b5408b8116025604a83ab057102c62848501170102ae29d80ab07e602da038c53100e102ae26d84b90a750256000851b015602540e5809e8157000428d81ad012a027e3658320812b14fc60b855a811b32cc2b9408b80820002039c4611db10106020823880df2c6c52082111689019e6708a1480c7341c24b40618b8e0ae202ec5730d9632ca022cb291672091c5ad404189ae02ca01fc1cb0571009e26c83a0800f30e42b540018002001a011c9f914c62d4c0d58b568043008c4fc4001800200845eb802703c2077c020805d06c2330419282f9041e093c19b8061163a2dfc501803f148629b40ae804502ee022c06f85a90b160312030c0270002008402e804105f2093c107836103be07845eb80610a06104c5208a0114d62c6c02280df00c5018601380010042017402082f9049e0d840ef81e1082e018429f8dbd034a01962cc89e880c3010427e405d8002009c0f084bd0082341c27e4047835629a2021c59703f90106013800100422f5c12882550282010c1b081ff1bee361c63b80408087009c12880210886009c128814104aa00040108bd70ae612040eb800d016208140da8041834608b201fc1a315d1009e000802109ca009c72a800103a60082013c0010042110c20a40218002009c010824103b211fc0ea80030a81009e000802104820764276802700020084120825302822eec0238520804f0004010824103b2097c0008021048207642064021804200fc01080010166083c1148b1d008207840ef825116fe280c0ae80270b5e16c42c185e5008601743108a6d08720114032405d96fe104c0638b7a80872dfc5c284bd0859010601080b309da08a458e820f0002010428a847f083e145c6df8b7f03aa280c5bd8a6d0086057401382e701c6378a020c001005b15cc2a5854880430004016805d0042010402a817518f2390a010c10709da093c010404180ba0004016841f0082097c12e81d9041e01840338503163628045358027070601142a8406787220fd427e4061800211fc20984a9082e018403381a318f216440eb406794aa038c572406193ee27cc50089ff096611541b3836d099a3374211405d800200b423f805d01e202345f8405d88ee00b428b84f70002107c020805d03b209440a0840108a60f7407582e701c6019a02ec02d000211fc2c881d48093327c21781d6805b0124276802d00021644025ce550de9012602085210216023402085210216164400081d103aa15342b940418002078423d8ddb0002078402084f704be042c08385048083010400081e10096012428a84ec809305042e88001183201241b28a5c80930174083804907aa2b0a02ec00103c216446ec404b80020784025851504be041c4f4404b8ba227cc22a89f70082000460c8bbf035101261298394808300040f0820f0e0e376201dc20f0db500de1fd8e0f013a2e7a017c5c7072900a61f281a480030004003402387662d52000c02900022cc45998037005e289c01180dd049e05041c481e513ea089c6018b2c804700bc01480010336008c01b85691572069427e8dbd0a6e025468e8391047500be000805d0052000401b8ab9034a15a4017846904522f82017caff03e6053413c8a8a804700045998029166211240cd803704a205040118389144e079410a89f5164e00bc52f8df7166a042424385f50b863abc0e28b2c805f037c0d58b2d008211ac01d8066804700dc12882550165000601480010046104c088851880470004014802301ee03ec573857906362ba2011c037000200bc0248255072a06cc12780dd0052012c0f2802316fe) (ReplayFast.packedGroup 6 0x4288806d0202024a036c03f004a13bc000850d0a2201fc03b81f1047201b407a8dc70132063c06d40778002025c03b8e370183000426b8024812f0094000803f0127143428881f480ff0094000803f0a1a14440f7803f004a0004288850f022a01dc031c4d71c6d01861f98006806f017427a8ca51872018a017c0e7082d009601284ec80570e6401b8574804b00040158025046200bc078825c805f00040158025046200bc081825c805f00040158025046209740158025000200fc017823106c202a4264860d08c611843da8d9b07720f14667818d1182024c0ae402f8462042c12e4025805600fc0008025005e018412e820f045613640af807f012e03045728ae71572142410040c1807e000412e815f01360c445b485750a1211f42a287190069025e29f8bf70aaa0fd46de874d0a62115c5b2800b0c4501fe12e820f00fe315c04d8ae515ce2a9c28483da80c30184015802f01fe03ec0128ae5012e2b9a030c02b049e053c000402f804a00ac01f8001005e0974107821d0456136406680c1019e06340be88c102ba112c1218509084a01844b740cf80ba14fc5fb855507ea36f43a683d90a6234b466d8357153609e458c40cd800200ac017825d043a00941c880c101020fd40c681a509050306000802b005e0974115802503e502261c884d90a7e0bb467a811317a20aec169853100122e4a017c0250056000401f824f028200bc04482d5021a019c5728ae7134a14240b484fd0abe1552044c089004a00046d381f2811302240c6802f004a23040ae80978a1213f2049c509060a0b844ae4089805e00ac127803f000214fc05484c908c2333c031c7b51ced00be015810f049e009401f8001015211940f94025805600fc00081eb08ea192c0128339005e018c03fc17d01fa024a031c001005600bc01f84750c96009419c81eb18ae128404d8529082e2b94160822f06d100be0158001004a36e40f3824f01f60382012c02b000200fc23a864b03d61164017825d00c608740124063800200fc25b804300ba05f402980070c5a15ec317405387e6052a012c475072212840c6817d004a11340328571179e05ea017c24f0c1900ae000803f0056014c017847509e6039c09a83950b8e07d40768e2a805f00040158d5500a604d403180e703e225840174063800200ac6aa8089000200ac09a8063007e12dc6aa805300ba171c0c6853f094207b44378c89012e30e2031c001005604d46aa81810182171a02bc0110af6213a029c02b000200fc6aa805308ea13cc6e781f080a70004015803f096e014c6b68391026a171c0c6815b0a7e3b4c2508ccf012e3292029c0010056355408281ec805700fc015807f00c608e4029847509e611f4073816d01d5014e0318239036600fc03f802b019e371c6fb809900ae320c0298e4903e1015e000817d006a03142a28ce71c91014e0008397007e37dc26c8dc7096e13d419d8057036614fc62b80cd0542014c01b81a70abe0392067c001007e12dc27a8063047206cc03f802b00ba0354094817c80c701fc0158001007e12dc03184f508ea039c06740eb81aa105a067c359082e12a41b38b5480c701fc01580cf02fa2d5406281e901ce018c1ac40cf8002369c01f84f3035e01fc01584b7019e0cf419d80eb07ea01fc0738001007e12dc0d784651b4e2fec0dd8e5b034e36ac61c8ca507ce04bc1ac84a916aa35443dd40eb800200fc25b802b00fe06bc2328da7019e315c29f84a103d2194402981a7018a161461c8629191204bc6a840cf80ba03542e3863b000d01fe0158001007e01fc11c838d1ada0e442798331019a05f40cc832703dd03360d98c570942044c2af839f006d01fe000803f08ca2fec0d7802b000200fc25b8223071a35b41c884f30b8e06340ad84a11872044a015c03f00fe0004015814c80ff00ac0c68001007e12dc03f84f508ea03ac09c81f48197253c4ac896b069625da03fc03f000200ac0c6807f09e603ac19e80cb019e033423281af17f606ec01a8399087e151400f811f027303d4568411f822e068409c83cb07ca2ee203fc001007e12dc03f84f508ea066c01f8001096e01fc27a8475005606346d385c701f207d203fc02b031a000401f84f306720ddc2e38e511b4e07ba01ac451172500ae06e8001007e12dc62b811f030a08e40c584f508ea07c4036807f0056371c04c82b301b500ae22e8035041e00aa0c5c185047206cc08f8c57000200fc25b84f31976062c065833b1b8e37dc75682a309b204dc22086230596069a0c5c05d025330e43da81290681061608f8001007e12dc26e818509ea11d407381ab096e13d423a8c5703ea01b45fb8555076e157c66b8bb50316036a0d5c001022a01dc03f8ea90b8e23fc482890f01a623f20c2c001023e00fc25b84f3030a06a606580cf019a32ec2798465035e315c29f84b717f62f7c0dd81a71872188c0728d0d04c6099415b41a7887e380437f87c10de61c4c161832a830b06bc02e8115187207a42aa411f800200fc25b811f030a13d423a819b9c3a07c20c2c11f007e13cc65d833103da01ec11c803f03de000401a8dab18ae0e5c01b855f0db9047e000803f096e061427a8475023d0616000803f0672369c2e38181872a00442bd881e82fb3a743c241678022213a0a7c14f007d05761f68b2e829f01cc5fd414d83de)) (q (ReplayFast.packedGroup 6 0x8409c80028043315c001802317fa0084012800104fe341c15a84b7026e03440524023804a000c02a81dd009200840d28ad0804300040398003004a06c40108bfd03ee073c4928c49095a08e407982a918ae341c13f84b70c1a069c03b4021804a000c0008d07096e11fc6ca81a909e9003607681db0471000e0128003001a077c20f802c801b0094001800d1bb611fc016400d804a06c4000800d010e000400684d7000600940ed804705f20102006c00d004a06c4000802102e60252010c003004a076c0f1800d009e011c0d8800108fe02142a580590aea312463c817d031a0fc40108135004605045318b39017a07ec43a402388a200d407283990abe02446b5402183b605f411c80d5082200a4568400d804a000c0278047000200346ed8c291bb210dc01f400d800600940008047000f341c02781e3009215540ed81b1096e11fc0428c39124a002c04140038002000c26b80470166000c01281b100020c8400180250362000404381990002000c26b814109ee009428682f91abe300c0114003808e0004003832f0002001c0018047004a06c401784b708fe13d40be805915a200841c88335001a1aba017c001026a000c0238025036205cc0e0806d0eb1001e0018047004a06c4000800704ba05f402c804300ca0114014c38d07220b640d8847f001b00d41cc854500520f2a003c003008e06640be4003808e000400384d7016600bc0008007004a06c42c284d1008e000c28d85110a3a010c314817317aa01fc3a18741068a06dc3a24003805e000400380250006075423f807a8007135c001800d018e2f9c11c402f8002001c26b804701660004012800703620c84003849d000200940d8802f00ba149c23f806e805f001c24e858509ee06641668022800f009400080070362315c0168549096e11fc27a827f03aa01cc09b80130c45001e0238001006e001c118825c800f014c0038047004200ba029c037000e011c000805719e900de01281b10002001c029805d1a0e12dc23f84f5006e01840314053800e011c01281b10002014c04b825c80a7011c01281b10002066468384b708fe13d4044807105f208e423286310c45001e02380250362000423d84a11a0e12dc27a839100a60174003409d836211fc696864a812f13642698cf51da60aec376408782e6023203fc073032100fe0d88073007e313c043407b82e6025a036c021004e02aa02bc5851be9011e00080250362015c30b808d00ae0004023806d004a11fc39d81d480af011c012802d0002011c01284b708fe13d40ea801300ae125c25b847f036200fa02bc4b700ad018e031834080af11fc0d8814500ae223a037c4d1007d01b60368047005a0092036c047004a000423f806d0a22143c0ce406d808e01b4000802504b211fc0ea8013096e37742a581b109b215d46088077092d01b601280470002139411c846517f611fc0ea80031c71015e1bb8cd500ba0182023c02500f60784036810b00ae000409a8255057210cc03f824f03be03740d8845d09fa10cc1e9805d000201cc5ea82e3007e33c4768806f0196011a03fc0b109fe2df2037cb7714ce09245a0406d80f6095402b82b9049e050401281df03c20764000807f07a6081c03783cf09fe01b416f84230bf2160c75e8a6104222972036c001004a01ec12a824f00ae01fc22e806d08c60b3c0018e5503ad01fe22e84bb0c0a0824624812680db01ec127800104aa117402b8141004a077c0f081d90362081c03784ff09fa05cc01f8bd509723b4403680cb1b39015e03d824f04aa0004054807300ad01ee03d807f0c2e025e01281b1011a000203dc00100fe0094277850f0a1a11fc25b86170362135426b848f0b8200fc711814105f20e6404b8d551bea02140fb8add051201ec1f440979abe076c08a407f80fe05cc01281b10002341c04ac573004e3954240818d03ae07040068be680ff01fc02b4093825e09d202bc05709f901fe0008073096e009423f84f5197606c403f843f057638045a982610f820b0c379407f800201cc25b802508fe13d462b853f036200fc61c8d2d0b0a077465e8c8907e204c40a44077989e30e4072406d92562f5470d406387720f14667403f98721552012c03f004a13bc0318077000201b46ba808f0006355a03bc03f00020094286851100ee018c09a806d09de143c27b85c700fe1cfc44d889706b629a45bc8b19165e02ec2278cf880ff01dc01f8001012a009203bc00100c601b405b406380da00fc01284ef0002144403b806304721824000803f004a1444031850d0a1e03540f7807e80c7000401280770066018a03bc025000200fc287850d0a22031403b81f100ff00fc012806d09de1d143a380010a1e14446e08b5480ef000401f80250a22143c036859509de06bc2328e2300ee1aac56840778002119401f80250a22143c062806d096e025c39f85c704460892036c03f004a0004288807f02020094000803f0a2201b411c80c117ce13044e2809d07f606cc287859509aa157c7118cc31d0101b603f806d004a0004232803300ed01fe01f80250002144403f80b9007e0094000807f026a0284288806d0a1e165427784c5023a171c44d8897091e0c8a03fc001007e0094288806d0a1e16542778115022e01fc11c84d71bed01fe0d784651c4606246f9807789ae070a036c03f004a) (q (ReplayFast.packedGroup 6 0x3adc03980110f121e44096878c805f05dc01f8293056e004462b882e804700fc03d806b02c20044009800900463adc0398055108a006c41b402380d600fc1498d0700f60024011854302c205dc008801309521e5409f83e705ee327c09582a706be14d4298856300ce068c037802f0f662114147815506aa1b9c41b892503a901ee004837480d70044004884e807f01ac624803e80db0a44147406b807e02cc03d80090046004c2bd806b18ae0a54036403f816e02cc029857b0022004c01f8832816f004400488308167002405b80b30af602dc0088833016e05dc05c80b700a502e664c84ef09ba004c00480d900e633b437540b7816e00440048794816f0044009857b189201ac4178d071d6e01cc26e8028816b341c27884f300ce1aa2059c011106100b60168140809f083c02740b1841e31aa03bc077028102be10786e4815b083c66f4027804e0502055c20f0da102a61078be4814f083c16340a5841e02b2050c20f17d9027e10784c0813b083c17d4097841e11e204ac20f1779024e1078bc28123083c0e3406380c60502046c4d30281022e10181408113083c12b4087841e0822041c4d9028101fe10782ac80f70044417405f897e017a005c00b1ac901de00580e480eb002c08340278016009a039c00b0d3901c600583c080df002c311406d80161f62034c00b1a59019e0058c3880cb002c633406380162e4a02fc00b0889007e005801e80b30a5c14a81f8809b0edc1e18156805b135c02f83bd0aca01340848767023200b433d404d80be0f2402c85750ae60aac6738645052a013430686ad03e6096202fc1490c9e2e3c374805f025d0186008880680bf051c576405d973231dc5884049809209e424a4049809229fa02dcc2f191204ba00cc6b90ac2006413d827d1501015e02b8b3704e22a3202bc3a9042a09c45174025969e09c41d48a8e803b26b41fd4019967a2c32009c013002218da009c011004a198a005c0110cf2002c008863880173814005801d0032004c0088068804b152c0124055802220fa029c0111069013e26083fa8087010c1608769045e1e0a021c1bd008625641b1896a8097124c749400f8c062f340aa800f0cc9012613d8a72807f0f9c06c86a8806f04ec0cb80c9007e381401b404780221e2a022c0e30195010e06e836e80830ffc2d0403f827e0c5201bcea100b500d61cd850a805f1084136400d81860032016c3c90e9215d2014c827104a034c4144025827e36b2011c01110550086008880a802f2eb428540098022002400b8ccd06f60d2468384dd0816224c76a88190f1e1e343c9879105860ca41e8840300421754262848d19d6159a00bc00908163b543cc40098046102c1588017032605ac1a480090e52186c39887270e4214fc62b8d07188a05840cf82a5056e1f3464f82f70e56310434c400980460ac400b8141001200a40c9840b02d600b41ef853f18ae341c622865b033e0adc63887491d42327c17b85310c460e2c3be802505fa0bbc12f898501be2662016c349101e20d441781610a96395441184dd0f320fbc3e683e1027e16944248c7b066a09341e581c9043d00a6205816b032619ac41388430a960f7c622865b033e0bdc2988623051a2042004cca3006a00dc0178029001220ec05f88350be2348a00bcc79190a1e2a004c40b09ae159c6838ccd01b2145c00b8009035e06cc057823c8047083c1568c490e4a083c156840b1dca064c01f802d0166029c020825d014e263410782ad0692102c0118a3305320a5418083fb145e010c720856108ba35142188be9146e111423282771441010e27e88470662341a020c40b1dca083c059880f101a0f7c29f8d07098e196c12e8bfb146900fe10782ad005a102c7728193069200bc01a8023006f395c02f861b0ea61cc201ace5700be21243378752805f395c02f86590ea6203a016c20f055a312441340298cda19ac3a9884280430b0c2018020804b150c64f82f7027e249417e82ef175610843208e6f131e09bc4c44023817e3a242c780a701d1008616b85cc801b17c43234007890a1482001c0111009000600080250006001c00680f703be095c26b825e801b00040068007004a06c4190400d804a000c0068021000600040038db9004a008c0148e550a9615d46ca809b005a050412e80f100cd00b612782310a5205f2014c0250046073c00380030002306402a8555009201cc2988d07036212dc04e8e010ca5008e012800300aa00ba010c025000e00040ec808a800f00940018007001b36fc0164007804a000c000800703b601540068021047200d42f74021895a00a411f400d8362003407c86b3066e0cfc0134007800600040108007006e008c0204037800600840008007004602e411c402389ae1aca003c0250006015401180071c8600d663c802f82ea1bd2003c025000e0164001802301de000401081f717fa11ec22c84a31caa152c03a84b709ea15d45ff8eab012500a619b81b48047000c0008021047212b401286b300aa136462483370de202d2010c021004a000c02a81b10002008c014808d1caa1bc2014c17509de31e406b40238002009401081b1013e000401084d7000600940ba84ef18f237cc3874021804a000c02a804b000e00940ee80010006365407384fc800f001c676802503620362003c0250042008c00380008047) (ReplayFast.packedGroup 6 0x100ae00443cc8001000e00642e480110e6200040038019104600341a483730016005440780bd000634e400f40038002102c009800908c214bc04180110e62001c00c8823000a168c2d2848d0b2612ac71d808d0146000c00b400d802a064c00040078022208c0038167003a00cc04140078022208c00e8007001a13f41bf800b0106006c0b0801e801b020c008800d0e62208c00e8ce30bb6169c010400d800e0044411801d0702002c006801e800f003c00384dd0022208c00e80c3010635a42ed85a70f320bac398802187de007e0298c49105d003e008801f09fa020c1a88731032a1e62003c00709fa004441184df003a030c007801f869e020a007cb89001e2d7a003c01110460074061808318260c3404684031946002c16b834b065a0b0c1e885d50bae173c2e5831f000e0ba200ec011012500660088848802f01a4013401580220054015400b8016005602b80008007000c3744013800615aa004c0030ad90016008867680030004001c003012a31e40028046800700fc00980951d6e341c26e801100460024010802f00e6000c06980608013004404a8d0709ba3adc0028013001231e403980290f29003e538809b15ed001600b8025000a37fc00a806502760f9c29b8019003a150c64f800f00da0ac41628171003e00ec5d5400f8a5610f42108091001d009600a8dff006e065c0314019800a37fc2b08537002a019409d83e7001200742a18c9f1d0a003c03682af0562017400f829b011201ec35d80b10031007e3738dd8803b158475f8b1105620a6c04480a50875005600a8dff0026005c06c8186802b00540248dfe802b001412f800500120f9c00a86bb1bfe39bc2b08017190633fc29a85630026341c62b80b517ee310400e8183011e316a00ec53f004a2fda00bc05b1bfd00566ff80050072016c00a825f0db1005609d8dff000a0f9c0188ec300a22fda002c3e7000a005c17b8c890aaa31f429e820d02aa07ac0f4876704d20a6c1358015056201dc00c4017800a007400b803b00b600b403c80811a2a012c1f380130ac6019c29a8531056200d4091801f02ca0c4c04584c30db201c4037403587ce09a460686c70a860c3c01a403b80fe00ec2b0805918ad005e0028016803b001400e8017802e307200ec3e70a7e01aa002cdff000a0f9c00980090a6e158c2b086e70daa021400e811b024204cc01e803100fa01046888045008602d41c34045803a14dc1f3811b0dce04cc01e80310082344403e8013001202d4022404387f2001402186a503723b3c027807480870f9c0438cff0306315a020c04b0a86153c0eb81f2803b00142b18537010a1b9c2b0804b0026019c29781250012157403e8e1703ce12740f5854f00860b741c38045012e007462b8041083209bc4e54043861e0fec026804302220e42021c3bf0682017c07d80550df2010c1fe409787ce0fdc1e580178276016a002c53f0efa0f9c2ab82d11b561b540028b8b0d4a016a002c3e70aae1584025801300ce158c3be82d11b56001403c806f1d8604cc21d811b02b100163be83e70aae0b446d586e70096004c03385631b7a126404b8147000a0ac402d8099007a07340998163002d02661f385570ac2158c6de8025087500162b0800500fe10ec11a86a6812f0f9c67f805a80430024011802080cb0f9c09d8064812b00440118093901e00ae63c882e804b15cc0158e3f004902465d5815305e20eb2047c64108750236008884a810f00240d1813c810b02ac0bc40838022210a03ac4a50106085c03a4083944a29241098a2c80f70264047843a809f0a7c027404b87ce012a03bc3c9077602c40568154800f13140034075960a0854512406b83d6156a02bc06b00ad01be3a8855a80d7004c1ef853f0ab6333c6838c41096e01d202fc25b1326265c18b899480af00241394033861a0d34061806b02fe35fc1da8e8c805706cc02f40258a8a00aa005c0111075001600580a9012e15840028033013e0092019c05700fd001603f80050ac6158400580a90142025c0378091024200cc2a1837103ba156a037c0250d62273413889a0800b002c05480970ac201bc002802480df024c02bcc490121002e0548097098a002c02b806f0122025414385748017001403b8c56800b02740028c0f00f611a40d787db015e10ac005407b813a0014105807705b6021c053842a80ef02740028c0e80df1314054809700ae024c048829517a600cc053835c806702740498091014200cc0fa854f093a01b40a1803e80bf11d402f406b8eca179c2d285d9050a0ec465740659cde00e40aa406396220e9c2dc405b807e012600980d880832ebc683403f80120044011880b0af62032016c407011a1584041801300ca00fc0168c89008d00b62b08307007e00b40098083011a019401382b102a2125c04286511882128c03b84f519623a9c17f81ec807f004c041808d00ca1584183815118f200fc24b808d00ca15d4013804100c6310423f81ee808310d41cc852d02de09fc14081ef03da128c17f8cb0807f0024360805b009100be4048023807e00bc01181610022004c2bd80410a2601ac3cc40418a960044020854b00220d4c64f82f7072a13e422d85310efa01bc41c812d108d010641184fd193a2124020884280d700fc01181610026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19754 : (runProg 6 (evenMask 217) (s19754,get4 s19754 0) p19754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h32 h64 h78 h87 h90 h92 h96 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u32 (R u28 (R u26 Z1414 26) 28) 32)
  have u20 := (R u32 (R u28 (R u26 Z1424 26) 28) 32)
  have u12 := (R u32 (R u28 (R u26 Z1425 26) 28) 32)
  have u60 := (R u32 (R u28 (R u26 Z1426 26) 28) 32)
  have u31 := (R u64 (R u32 (R u28 Z1632 28) 32) 64)
  have u30 := (R u64 (R u32 (R u28 Z1638 28) 32) 64)
  have u24 := (R u64 (R u32 (R u28 Z1643 28) 32) 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5048 u12 12) u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1077,(R Z6851 u30 30),Z1077,Z1077⟩,(R u45 Z2333 45),Z3813⟩,⟨⟨Z187,(R Z5295 u60 60),Z187,Z187⟩,⟨Z1398,(R Z7190 u24 24),Z1398,Z1398⟩,(R u113 Z2616 113),(R Z4208 u27 27)⟩,⟨⟨Z390,(R (R (R Z5563 u60 60) u87 87) u102 102),Z390,Z390⟩,⟨Z1884,(R Z7411 u24 24),Z1884,Z1884⟩,(R u64 Z2848 64),(R (R Z4640 u60 60) u102 102)⟩,⟨⟨Z752,(R Z5863 u60 60),Z752,Z752⟩,⟨Z2093,(R Z7788 u30 30),Z2093,Z2093⟩,Z3352,(R Z4891 u60 60)⟩⟩,⟨⟨⟨Z35,(R (R Z5111 u78 78) u87 87),Z35,Z35⟩,⟨Z1127,(R Z6934 u24 24),Z1127,Z1127⟩,(R (R Z2486 u111 111) u128 128),(R Z3996 u87 87)⟩,⟨⟨Z247,(R (R Z5359 u20 20) u27 27),Z247,Z247⟩,⟨Z1503,(R Z7293 u16 16),Z1503,Z1503⟩,Z2674,(R Z4316 u87 87)⟩,⟨⟨(R u65 Z449 65),(R (R Z5677 u27 27) u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1965,(R Z7459 u30 30),Z1965,Z1965⟩,(R Z2887 u128 128),(R Z4751 u78 78)⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z6218,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,Z2176,Z3460,(R (R Z4929 u12 12) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5168 u78 78) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,(R Z7004 u30 30),Z1146,Z1146⟩,(R u113 Z2519 113),(R (R Z4076 u12 12) u27 27)⟩,⟨⟨Z310,(R Z5424 u87 87),Z310,Z310⟩,⟨Z1731,(R (R Z7320 u16 16) u24 24),Z1731,Z1731⟩,(R u113 Z2726 113),(R Z4400 u87 87)⟩,⟨⟨(R u107 Z551 107),(R Z5740 u60 60),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z2044 u111 111),(R Z7598 u30 30),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u107 Z3033 107),(R Z4790 u20 20)⟩,⟨⟨(R Z931 u90 90),Z6442,(R Z931 u90 90),(R Z931 u90 90)⟩,(R u107 Z2233 107),Z3620,(R Z4962 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5223 u27 27) u87 87),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1292,(R Z7098 u30 30),Z1292,Z1292⟩,(R u113 Z2553 113),(R (R Z4136 u78 78) u87 87)⟩,⟨⟨Z357,Z5489,Z357,Z357⟩,⟨Z1849,(R Z7348 u16 16),Z1849,Z1849⟩,(R Z2808 u63 63),(R (R Z4504 u27 27) u60 60)⟩,⟨⟨(R u45 Z634 45),(R Z5819 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2061,(R Z7700 u30 30),Z2061,Z2061⟩,(R u126 Z3202 126),Z4853⟩,⟨⟨Z1022,(R Z6764 u16 16),Z1022,Z1022⟩,(R u107 Z2275 107),Z3710,(R Z5023 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5066 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1091 u87 87),(R Z6892 u30 30),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 Z2356 109),Z3829⟩,⟨⟨Z193,(R Z5304 u60 60),Z193,Z193⟩,⟨Z1403,Z7200,Z1403,Z1403⟩,(R Z2651 u20 20),Z4226⟩,⟨⟨Z394,(R Z5572 u87 87),Z394,Z394⟩,⟨Z1888,(R (R Z7425 u24 24) u30 30),Z1888,Z1888⟩,(R u64 Z2857 64),Z4674⟩,⟨⟨Z758,Z6042,Z758,Z758⟩,⟨(R Z2097 u102 102),(R Z7805 u31 31),(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z3378,(R (R (R Z4907 u12 12) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5131 u27 27) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,(R Z6959 u24 24),Z1133,Z1133⟩,(R u113 Z2506 113),Z4026⟩,⟨⟨Z267,(R Z5366 u20 20),Z267,Z267⟩,⟨(R Z1518 u125 125),(R Z7300 u16 16),(R Z1518 u125 125),(R Z1518 u125 125)⟩,Z2678,Z4348⟩,⟨⟨Z489,(R Z5687 u27 27),Z489,Z489⟩,⟨Z2017,(R (R Z7503 u24 24) u30 30),Z2017,Z2017⟩,Z2893,(R (R Z4760 u78 78) u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6302 u24 24),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2202,Z3488,(R Z4933 u12 12)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5175 u60 60) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1164,Z7023,Z1164,Z1164⟩,(R u49 Z2523 49),(R (R Z4092 u12 12) u102 102)⟩,⟨⟨Z328,(R Z5449 u27 27),Z328,Z328⟩,⟨Z1772,(R Z7327 u16 16),Z1772,Z1772⟩,(R Z2755 u62 62),(R Z4408 u87 87)⟩,⟨⟨Z593,(R Z5791 u102 102),Z593,Z593⟩,⟨Z2049,(R Z7602 u30 30),Z2049,Z2049⟩,(R u127 (R u107 Z3042 107) 127),(R Z4799 u87 87)⟩,⟨⟨Z936,(R Z6478 u24 24),Z936,Z936⟩,(R u107 Z2240 107),Z3653,(R (R (R Z4971 u12 12) u87 87) u102 102)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z5251 u27 27),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1302 u90 90),(R Z7139 u30 30),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u113 Z2557 113),(R Z4156 u78 78)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5496 u60 60),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1858,(R (R Z7366 u16 16) u30 30),Z1858,Z1858⟩,(R u127 Z2815 127),Z4540⟩,⟨⟨(R u109 Z664 109),(R (R Z5825 u60 60) u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2065,(R (R Z7770 u30 30) u31 31),Z2065,Z2065⟩,(R (R u126 (R Z3206 u125 125) 126) u128 128),Z4871⟩,⟨⟨Z1031,(R (R Z6770 u16 16) u30 30),Z1031,Z1031⟩,Z2294,Z3759,(R (R Z5029 u12 12) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5080 u20 20) u78 78) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z6919 u16 16),Z1101,Z1101⟩,(R u45 (R u43 Z2393 43) 45),Z3866⟩,⟨⟨(R u65 Z225 65),(R Z5323 u20 20),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1411 u92 92),(R Z7227 u24 24),(R Z1411 u92 92),(R Z1411 u92 92)⟩,Z2659,Z4240⟩,⟨⟨Z399,(R (R Z5578 u60 60) u87 87),Z399,Z399⟩,⟨(R u109 Z1931 109),Z7438,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2870,(R Z4684 u60 60)⟩,⟨⟨(R Z773 u111 111),(R Z6066 u30 30),(R Z773 u111 111),(R Z773 u111 111)⟩,(R Z2101 u102 102),Z3393,(R (R Z4914 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5143 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1137,(R (R Z6973 u24 24) u30 30),Z1137,Z1137⟩,(R u113 Z2510 113),Z4036⟩,⟨⟨(R Z296 u102 102),(R (R Z5391 u20 20) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u127 Z1611 127),(R Z7305 u16 16),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u49 Z2682 49),Z4356⟩,⟨⟨(R Z509 u90 90),(R Z5694 u27 27),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z2025,(R Z7534 u30 30),Z2025,Z2025⟩,(R u126 Z2973 126),(R (R Z4765 u60 60) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6350,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u43 Z2212 43),Z3496,(R (R (R Z4944 u12 12) u20 20) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5187 u60 60) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1240,(R Z7055 u16 16),Z1240,Z1240⟩,(R u49 Z2527 49),(R Z4104 u12 12)⟩,⟨⟨(R Z347 u87 87),(R Z5461 u60 60),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1781,(R (R (R Z7334 u16 16) u24 24) u30 30),Z1781,Z1781⟩,(R u126 Z2762 126),(R (R Z4484 u27 27) u102 102)⟩,⟨⟨(R Z612 u92 92),(R Z5799 u60 60),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z2053,(R Z7641 u24 24),Z2053,Z2053⟩,Z3092,(R Z4810 u60 60)⟩,⟨⟨(R Z983 u87 87),(R Z6586 u30 30),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u43 Z2244 43),Z3675,(R (R Z4991 u12 12) u27 27)⟩⟩,⟨⟨⟨Z176,(R (R Z5255 u27 27) u60 60),Z176,Z176⟩,⟨(R u28 (R u26 Z1310 26) 28),Z7160,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,(R u49 Z2579 49),(R Z4166 u78 78)⟩,⟨⟨Z382,(R (R Z5526 u27 27) u87 87),Z382,Z382⟩,⟨Z1873,(R Z7378 u16 16),Z1873,Z1873⟩,(R u127 Z2827 127),Z4600⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5838,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2069,(R Z7776 u30 30),Z2069,Z2069⟩,(R u127 Z3255 127),(R Z4878 u102 102)⟩,⟨⟨Z1038,(R Z6775 u16 16),Z1038,Z1038⟩,(R u109 Z2314 109),Z3765,(R (R (R Z5033 u12 12) u60 60) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5088 u78 78) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,(R Z6926 u16 16),Z1122,Z1122⟩,Z2476,(R Z3976 u12 12)⟩,⟨⟨(R u65 Z232 65),(R (R Z5334 u20 20) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1495,Z7246,Z1495,Z1495⟩,Z2669,(R Z4256 u20 20)⟩,⟨⟨(R u65 Z434 65),(R (R Z5660 u27 27) u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1956,(R Z7455 u30 30),Z1956,Z1956⟩,Z2878,(R Z4710 u60 60)⟩,⟨⟨Z810,(R Z6122 u24 24),Z810,Z810⟩,(R u109 (R u107 Z2140 107) 109),Z3452,(R (R (R Z4918 u12 12) u60 60) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5161 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,(R Z6983 u30 30),Z1142,Z1142⟩,(R u113 Z2515 113),(R (R Z4052 u12 12) u78 78)⟩,⟨⟨Z300,(R (R Z5400 u20 20) u60 60),Z300,Z300⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7311 u16 16) u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2713 113),(R Z4380 u87 87)⟩,⟨⟨(R u107 Z542 107),(R (R Z5702 u27 27) u60 60),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z2032,(R (R Z7569 u24 24) u30 30),Z2032,Z2032⟩,(R u126 Z2989 126),Z4775⟩,⟨⟨(R Z906 u20 20),(R Z6414 u30 30),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u107 Z2228 107),Z3517,(R (R Z4952 u12 12) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5208 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z7062 u16 16),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,(R u113 Z2549 113),(R Z4122 u78 78)⟩,⟨⟨(R Z351 u87 87),Z5477,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u107 Z1815 107),(R (R Z7339 u16 16) u24 24),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u126 Z2778 126),(R Z4496 u27 27)⟩,⟨⟨(R Z617 u92 92),Z5807,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z2057,(R (R Z7656 u24 24) u30 30),Z2057,Z2057⟩,(R Z3102 u92 92),(R (R Z4823 u60 60) u87 87)⟩,⟨⟨Z1016,(R Z6715 u16 16),Z1016,Z1016⟩,(R u107 Z2271 107),Z3684,(R (R Z4998 u12 12) u27 27)⟩⟩,⟨⟨⟨Z181,Z5281,Z181,Z181⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R Z7176 u16 16) u24 24),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,(R u113 Z2604 113),(R (R Z4180 u60 60) u78 78)⟩,⟨⟨Z386,(R (R Z5539 u60 60) u87 87),Z386,Z386⟩,⟨Z1879,(R Z7388 u16 16),Z1879,Z1879⟩,Z2841,(R Z4626 u102 102)⟩,⟨⟨(R Z746 u16 16),(R Z5844 u60 60),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2083,(R Z7782 u30 30),Z2083,Z2083⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127),Z4885⟩,⟨⟨Z1042,(R (R Z6820 u24 24) u30 30),Z1042,Z1042⟩,(R u109 Z2324 109),Z3799,(R Z5042 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5051 u12 12) u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1078,(R Z6852 u30 30),Z1078,Z1078⟩,(R u45 Z2334 45),Z3817⟩,⟨⟨Z189,Z5298,Z189,Z189⟩,⟨Z1399,Z7191,Z1399,Z1399⟩,(R u113 Z2617 113),Z4218⟩,⟨⟨Z391,(R Z5566 u87 87),Z391,Z391⟩,⟨Z1885,(R Z7414 u30 30),Z1885,Z1885⟩,(R u64 Z2851 64),Z4650⟩,⟨⟨Z753,Z5978,Z753,Z753⟩,⟨Z2094,(R Z7789 u30 30),Z2094,Z2094⟩,Z3357,Z4894⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5112 u60 60) u78 78) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R Z6937 u30 30),Z1128,Z1128⟩,(R u49 Z2490 49),Z4008⟩,⟨⟨Z261,(R (R (R Z5360 u20 20) u27 27) u60 60),Z261,Z261⟩,⟨Z1506,(R Z7294 u16 16),Z1506,Z1506⟩,Z2675,(R Z4338 u102 102)⟩,⟨⟨Z455,(R (R Z5681 u27 27) u102 102),Z455,Z455⟩,⟨Z1967,Z7475,Z1967,Z1967⟩,(R Z2888 u128 128),(R (R Z4754 u78 78) u87 87)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z6234 u16 16),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,Z2177,Z3462,(R Z4930 u12 12)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5169 u60 60) u78 78) u102 102),Z88,Z88⟩,⟨Z1147,(R Z7005 u30 30),Z1147,Z1147⟩,(R u113 Z2520 113),(R Z4078 u12 12)⟩,⟨⟨Z320,(R Z5426 u87 87),Z320,Z320⟩,⟨Z1742,(R (R Z7323 u16 16) u30 30),Z1742,Z1742⟩,(R Z2731 u125 125),(R Z4402 u87 87)⟩,⟨⟨(R u107 Z557 107),(R Z5744 u60 60),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z2046 u111 111),(R Z7599 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u107 Z3035 107),(R (R Z4791 u20 20) u102 102)⟩,⟨⟨Z932,(R Z6450 u24 24),Z932,Z932⟩,(R u107 Z2234 107),Z3633,(R (R Z4963 u12 12) u60 60)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5229 u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1296,(R (R Z7109 u24 24) u30 30),Z1296,Z1296⟩,(R u113 Z2554 113),(R (R Z4142 u27 27) u78 78)⟩,⟨⟨Z360,Z5490,Z360,Z360⟩,⟨Z1850,(R (R Z7363 u16 16) u30 30),Z1850,Z1850⟩,(R Z2809 u63 63),Z4520⟩,⟨⟨(R u109 Z657 109),(R (R Z5820 u60 60) u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2062,(R Z7701 u30 30),Z2062,Z2062⟩,(R u126 Z3203 126),(R Z4868 u102 102)⟩,⟨⟨Z1025,(R Z6765 u16 16),Z1025,Z1025⟩,(R u107 Z2276 107),Z3715,(R Z5024 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5068 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R Z6905 u24 24),Z1093,Z1093⟩,(R u126 (R u109 Z2358 109) 126),Z3830⟩,⟨⟨(R u1 Z195 1),(R Z5307 u60 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1404,(R Z7206 u30 30),Z1404,Z1404⟩,(R (R Z2652 u20 20) u60 60),Z4230⟩,⟨⟨Z395,(R Z5573 u87 87),Z395,Z395⟩,⟨Z1889,(R Z7430 u24 24),Z1889,Z1889⟩,(R Z2863 u24 24),Z4676⟩,⟨⟨Z764,Z6050,Z764,Z764⟩,(R Z2098 u102 102),Z3382,(R (R (R Z4909 u12 12) u27 27) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5133 u27 27) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,(R Z6962 u30 30),Z1134,Z1134⟩,(R u113 Z2507 113),Z4028⟩,⟨⟨Z270,(R Z5368 u20 20),Z270,Z270⟩,⟨(R u126 Z1554 126),(R Z7301 u16 16),(R u126 Z1554 126),(R u126 Z1554 126)⟩,Z2679,Z4350⟩,⟨⟨Z500,(R Z5689 u27 27),Z500,Z500⟩,⟨Z2018,(R (R Z7531 u30 30) u31 31),Z2018,Z2018⟩,(R u113 Z2928 113),(R Z4761 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6306,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2203,Z3489,(R (R Z4934 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5180 u60 60) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R Z7041 u24 24),Z1167,Z1167⟩,(R u49 Z2524 49),(R Z4096 u12 12)⟩,⟨⟨Z330,(R Z5450 u27 27),Z330,Z330⟩,⟨(R Z1778 u102 102),(R Z7328 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R Z2756 u62 62),(R (R Z4410 u60 60) u87 87)⟩,⟨⟨Z596,(R Z5792 u102 102),Z596,Z596⟩,⟨Z2050,Z7619,Z2050,Z2050⟩,(R u127 (R u107 Z3044 107) 127),(R Z4801 u27 27)⟩,⟨⟨(R Z959 u20 20),Z6510,(R Z959 u20 20),(R Z959 u20 20)⟩,(R (R u107 Z2241 107) u111 111),Z3654,(R (R Z4973 u12 12) u87 87)⟩⟩,⟨⟨⟨Z172,(R Z5252 u27 27),Z172,Z172⟩,⟨(R Z1304 u90 90),(R Z7140 u30 30),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u113 Z2558 113),(R (R Z4158 u78 78) u102 102)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5499,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1862,(R (R Z7367 u16 16) u30 30),Z1862,Z1862⟩,Z2816,(R Z4544 u60 60)⟩,⟨⟨(R Z665 u78 78),(R Z5828 u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2066,(R (R Z7771 u30 30) u31 31),Z2066,Z2066⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128),Z4872⟩,⟨⟨Z1034,(R Z6772 u16 16),Z1034,Z1034⟩,(R u45 Z2299 45),Z3760,(R (R Z5030 u12 12) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5083 u20 20) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R (R Z6920 u16 16) u24 24),Z1102,Z1102⟩,(R u45 (R u43 Z2395 43) 45),Z3868⟩,⟨⟨(R u65 Z226 65),(R (R Z5324 u20 20) u60 60),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1466,(R (R Z7229 u24 24) u30 30),Z1466,Z1466⟩,Z2663,(R Z4242 u60 60)⟩,⟨⟨Z401,(R (R Z5581 u60 60) u87 87),Z401,Z401⟩,⟨(R u109 Z1936 109),Z7442,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2872,Z4696⟩,⟨⟨(R Z774 u111 111),Z6074,(R Z774 u111 111),(R Z774 u111 111)⟩,(R u45 (R u43 Z2103 43) 45),Z3395,(R (R Z4915 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5144 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R (R Z6974 u24 24) u31 31),Z1138,Z1138⟩,(R u113 Z2511 113),(R Z4038 u60 60)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5393 u20 20) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u127 Z1614 127),(R Z7307 u16 16),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u49 Z2688 49),(R Z4358 u60 60)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5695 u27 27) u60 60),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z2026,(R Z7535 u30 30),Z2026,Z2026⟩,(R u126 Z2978 126),(R Z4768 u20 20)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6366 u30 30),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2214 43),Z3498,(R (R Z4945 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5201 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1243,(R (R Z7056 u16 16) u24 24),Z1243,Z1243⟩,(R u49 Z2528 49),(R Z4108 u12 12)⟩,⟨⟨Z348,(R Z5473 u102 102),Z348,Z348⟩,⟨(R Z1782 u102 102),(R (R Z7336 u16 16) u24 24),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u126 Z2769 126),(R Z4488 u27 27)⟩,⟨⟨(R Z614 u92 92),Z5802,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z2054,(R (R Z7653 u24 24) u30 30),Z2054,Z2054⟩,(R Z3099 u128 128),(R Z4820 u87 87)⟩,⟨⟨(R Z984 u87 87),Z6630,(R Z984 u87 87),(R Z984 u87 87)⟩,(R u43 Z2247 43),Z3680,(R (R Z4995 u12 12) u27 27)⟩⟩,⟨⟨⟨Z177,Z5264,Z177,Z177⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z7173 u16 16),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,(R u49 Z2588 49),(R Z4168 u78 78)⟩,⟨⟨Z383,(R (R Z5528 u27 27) u87 87),Z383,Z383⟩,⟨Z1875,(R Z7379 u16 16),Z1875,Z1875⟩,(R u127 Z2830 127),Z4608⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5839,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2080,(R Z7777 u30 30),Z2080,Z2080⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z4879 u102 102)⟩,⟨⟨(R Z1039 u92 92),(R Z6784 u30 30),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z2315 109),Z3793,(R Z5036 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5090 u27 27) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R Z6927 u16 16),Z1124,Z1124⟩,(R (R Z2482 u111 111) u128 128),(R Z3978 u78 78)⟩,⟨⟨(R u65 Z233 65),(R (R Z5335 u20 20) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1497,(R Z7259 u30 30),Z1497,Z1497⟩,Z2671,(R (R Z4258 u20 20) u87 87)⟩,⟨⟨(R u65 Z437 65),(R Z5674 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1959,(R Z7456 u30 30),Z1959,Z1959⟩,Z2879,(R Z4712 u60 60)⟩,⟨⟨Z812,(R Z6134 u30 30),Z812,Z812⟩,(R u109 (R u107 Z2141 107) 109),Z3454,(R (R Z4925 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5162 u60 60) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,(R (R Z7001 u30 30) u31 31),Z1143,Z1143⟩,(R u113 Z2516 113),(R Z4056 u12 12)⟩,⟨⟨Z307,(R (R Z5405 u20 20) u60 60),Z307,Z307⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7313 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2714 113),(R Z4388 u87 87)⟩,⟨⟨(R u107 Z545 107),(R (R Z5729 u60 60) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z2038,(R Z7574 u24 24),Z2038,Z2038⟩,(R Z2996 u90 90),Z4778⟩,⟨⟨Z921,Z6422,Z921,Z921⟩,(R u107 Z2229 107),Z3524,(R (R Z4958 u12 12) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5217,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1250 u87 87),(R Z7065 u16 16),(R Z1250 u87 87),(R Z1250 u87 87)⟩,(R u113 Z2550 113),(R Z4124 u78 78)⟩,⟨⟨(R Z352 u87 87),(R Z5481 u102 102),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z7341 u16 16) u24 24),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2783 u102 102),(R Z4498 u27 27)⟩,⟨⟨Z618,(R Z5808 u60 60),Z618,Z618⟩,⟨Z2058,(R (R Z7657 u24 24) u30 30),Z2058,Z2058⟩,(R (R Z3103 u92 92) u128 128),(R Z4843 u27 27)⟩,⟨⟨Z1018,(R Z6722 u30 30),Z1018,Z1018⟩,(R u107 Z2272 107),Z3688,(R (R (R Z4999 u12 12) u27 27) u60 60)⟩⟩,⟨⟨⟨Z184,(R Z5282 u60 60),Z184,Z184⟩,⟨(R u28 (R u26 Z1322 26) 28),(R (R Z7179 u16 16) u30 30),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,(R u113 Z2605 113),(R Z4192 u20 20)⟩,⟨⟨Z387,(R Z5553 u87 87),Z387,Z387⟩,⟨Z1880,(R Z7390 u16 16),Z1880,Z1880⟩,(R u64 Z2842 64),(R Z4628 u102 102)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5847 u60 60),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z2084,(R Z7783 u30 30),Z2084,Z2084⟩,(R u64 (R u32 Z3284 32) 64),(R Z4886 u60 60)⟩,⟨⟨Z1044,(R (R Z6848 u30 30) u31 31),Z1044,Z1044⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3800,(R Z5043 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5064 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1089 u87 87),(R Z6853 u30 30),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u45 Z2336 45),Z3818⟩,⟨⟨Z190,Z5299,Z190,Z190⟩,⟨Z1400,(R Z7193 u30 30),Z1400,Z1400⟩,Z2628,Z4220⟩,⟨⟨Z392,(R Z5568 u87 87),Z392,Z392⟩,⟨Z1886,Z7417,Z1886,Z1886⟩,Z2852,(R Z4662 u60 60)⟩,⟨⟨Z755,(R Z5982 u24 24),Z755,Z755⟩,⟨Z2095,(R Z7791 u30 30),Z2095,Z2095⟩,Z3359,(R Z4895 u60 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5129 u27 27) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1131,Z6940,Z1131,Z1131⟩,(R u49 Z2495 49),Z4016⟩,⟨⟨Z262,(R Z5364 u20 20),Z262,Z262⟩,⟨(R Z1515 u125 125),(R (R Z7295 u16 16) u24 24),(R Z1515 u125 125),(R Z1515 u125 125)⟩,Z2676,(R Z4340 u102 102)⟩,⟨⟨Z459,(R (R Z5683 u27 27) u102 102),Z459,Z459⟩,⟨Z1996,(R Z7489 u24 24),Z1996,Z1996⟩,(R Z2890 u128 128),(R (R Z4756 u27 27) u78 78)⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (R Z6258 u16 16) u30 30),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,Z2178,Z3464,(R Z4931 u12 12)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5173 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,(R Z7006 u30 30),Z1160,Z1160⟩,(R u113 Z2521 113),(R Z4080 u12 12)⟩,⟨⟨Z322,(R Z5427 u87 87),Z322,Z322⟩,⟨Z1754,(R Z7325 u16 16),Z1754,Z1754⟩,Z2734,(R Z4404 u87 87)⟩,⟨⟨Z559,(R Z5747 u60 60),Z559,Z559⟩,⟨(R Z2047 u111 111),(R Z7600 u30 30),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u127 (R u107 Z3037 107) 127),(R Z4792 u20 20)⟩,⟨⟨(R Z933 u90 90),(R (R Z6458 u24 24) u30 30),(R Z933 u90 90),(R Z933 u90 90)⟩,(R u107 Z2238 107),Z3635,(R (R (R Z4967 u12 12) u27 27) u87 87)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5232 u60 60) u87 87),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1299,(R (R Z7137 u30 30) u31 31),Z1299,Z1299⟩,(R u113 Z2555 113),(R (R Z4144 u27 27) u78 78)⟩,⟨⟨Z366,(R Z5491 u60 60),Z366,Z366⟩,⟨Z1853,(R (R Z7364 u16 16) u30 30),Z1853,Z1853⟩,Z2810,(R Z4524 u102 102)⟩,⟨⟨(R u109 Z659 109),(R Z5823 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2063,(R Z7703 u30 30),Z2063,Z2063⟩,(R u126 Z3204 126),Z4869⟩,⟨⟨Z1027,(R Z6766 u16 16),Z1027,Z1027⟩,(R u107 Z2277 107),Z3756,(R Z5025 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5069 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1094 u87 87),(R Z6917 u16 16),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u126 (R u109 Z2361 109) 126),Z3854⟩,⟨⟨(R u1 Z206 1),(R (R Z5315 u20 20) u27 27),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1409 u92 92),(R Z7215 u24 24),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R (R Z2653 u20 20) u60 60),Z4232⟩,⟨⟨Z396,(R (R Z5574 u60 60) u87 87),Z396,Z396⟩,⟨(R u45 Z1892 45),(R Z7432 u24 24),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2867,Z4678⟩,⟨⟨Z767,(R Z6054 u24 24),Z767,Z767⟩,(R Z2099 u102 102),Z3388,(R (R Z4912 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5134 u27 27) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1135,Z6965,Z1135,Z1135⟩,(R u113 Z2508 113),Z4030⟩,⟨⟨(R Z294 u78 78),(R (R Z5382 u20 20) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z7302 u16 16),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,Z2680,Z4352⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5690 u27 27) u60 60),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z2020,(R Z7532 u30 30),Z2020,Z2020⟩,(R Z2942 u125 125),(R Z4762 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6326,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2204,Z3491,(R (R Z4937 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5183 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1173 u24 24) u31 31),(R Z7053 u16 16),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,(R u49 Z2525 49),(R Z4098 u12 12)⟩,⟨⟨Z333,(R (R Z5451 u27 27) u60 60),Z333,Z333⟩,⟨(R Z1779 u102 102),(R Z7330 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2757,(R (R Z4412 u60 60) u87 87)⟩,⟨⟨Z602,Z5797,Z602,Z602⟩,⟨Z2051,(R (R Z7634 u24 24) u30 30),Z2051,Z2051⟩,(R u107 Z3045 107),Z4806⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z6518,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,Z2242,Z3671,(R (R Z4975 u12 12) u87 87)⟩⟩,⟨⟨⟨Z173,(R Z5253 u27 27),Z173,Z173⟩,⟨(R Z1305 u90 90),(R Z7141 u30 30),(R Z1305 u90 90),(R Z1305 u90 90)⟩,Z2575,(R (R Z4160 u78 78) u102 102)⟩,⟨⟨Z380,(R Z5500 u60 60),Z380,Z380⟩,⟨Z1866,(R (R Z7368 u16 16) u30 30),Z1866,Z1866⟩,(R u127 Z2818 127),(R Z4592 u102 102)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5829 u60 60) u102 102),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2067,(R (R Z7772 u30 30) u31 31),Z2067,Z2067⟩,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z4876 u102 102)⟩,⟨⟨(R Z1036 u92 92),(R Z6773 u16 16),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u45 Z2301 45),Z3761,(R (R Z5031 u12 12) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5084 u20 20) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z6923 u16 16) u30 30),Z1105,Z1105⟩,Z2435,Z3875⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5332 u20 20) u87 87) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1493,(R Z7234 u24 24),Z1493,Z1493⟩,Z2665,(R Z4244 u60 60)⟩,⟨⟨Z402,(R Z5658 u27 27),Z402,Z402⟩,⟨(R Z1939 u102 102),(R (R Z7453 u30 30) u31 31),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2873,(R Z4698 u60 60)⟩,⟨⟨(R Z776 u111 111),Z6078,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u109 (R u107 Z2129 107) 109),Z3399,(R (R Z4916 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5145 u60 60) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R Z6978 u24 24),Z1139,Z1139⟩,(R u113 Z2512 113),(R Z4040 u60 60)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5397 u20 20),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u127 Z1617 127),(R (R Z7308 u16 16) u24 24),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u49 Z2694 49),(R Z4360 u60 60)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5698 u27 27),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z2028,(R Z7536 u30 30),Z2028,Z2028⟩,(R u126 Z2983 126),(R Z4772 u27 27)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6402 u24 24),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2223 43),Z3500,(R (R Z4946 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5202 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1246,(R (R Z7059 u16 16) u30 30),Z1246,Z1246⟩,(R u49 Z2529 49),(R (R Z4110 u12 12) u60 60)⟩,⟨⟨(R Z349 u87 87),Z5474,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1784,(R (R Z7337 u16 16) u24 24),Z1784,Z1784⟩,(R u126 Z2771 126),(R Z4490 u27 27)⟩,⟨⟨(R Z615 u92 92),Z5803,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z2055,(R (R Z7654 u24 24) u30 30),Z2055,Z2055⟩,(R (R Z3100 u92 92) u128 128),(R Z4821 u87 87)⟩,⟨⟨(R Z985 u87 87),Z6638,(R Z985 u87 87),(R Z985 u87 87)⟩,(R u107 Z2269 107),Z3682,(R (R Z4996 u12 12) u27 27)⟩⟩,⟨⟨⟨Z178,(R Z5265 u60 60),Z178,Z178⟩,⟨(R u26 Z1315 26),(R Z7174 u16 16),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u113 Z2602 113),(R Z4176 u78 78)⟩,⟨⟨Z384,(R (R (R Z5529 u27 27) u60 60) u87 87),Z384,Z384⟩,⟨Z1876,(R Z7381 u16 16),Z1876,Z1876⟩,(R Z2836 u87 87),(R Z4612 u60 60)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5840 u60 60),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2081,(R Z7778 u30 30),Z2081,Z2081⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R Z4880 u60 60) u102 102)⟩,⟨⟨(R Z1040 u92 92),(R Z6797 u30 30),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u109 Z2317 109),Z3794,(R Z5038 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5099 u60 60) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R Z6928 u16 16),Z1125,Z1125⟩,(R (R Z2484 u111 111) u128 128),(R Z3980 u78 78)⟩,⟨⟨(R u65 Z237 65),(R (R Z5336 u20 20) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1498,(R Z7260 u30 30),Z1498,Z1498⟩,Z2672,(R (R Z4304 u20 20) u60 60)⟩,⟨⟨(R u65 Z440 65),(R Z5675 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1962,(R Z7457 u30 30),Z1962,Z1962⟩,Z2882,(R (R Z4739 u12 12) u27 27)⟩,⟨⟨Z821,(R Z6170 u16 16),Z821,Z821⟩,Z2155,Z3455,(R Z4926 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5166 u78 78) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1144,(R Z7002 u30 30),Z1144,Z1144⟩,(R u113 Z2517 113),(R (R Z4068 u12 12) u87 87)⟩,⟨⟨Z308,(R Z5408 u20 20),Z308,Z308⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7316 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2719 113),(R (R Z4392 u87 87) u102 102)⟩,⟨⟨(R u107 Z547 107),Z5734,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z2041,(R Z7576 u24 24),Z2041,Z2041⟩,(R u107 Z3028 107),(R Z4781 u60 60)⟩,⟨⟨Z922,Z6430,Z922,Z922⟩,(R u107 Z2230 107),Z3540,(R Z4960 u12 12)⟩⟩,⟨⟨⟨Z139,Z5218,Z139,Z139⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z7073 u30 30),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,(R u113 Z2551 113),(R Z4130 u78 78)⟩,⟨⟨Z353,(R Z5483 u102 102),Z353,Z353⟩,⟨Z1833,(R (R Z7344 u16 16) u30 30),Z1833,Z1833⟩,Z2787,(R Z4500 u27 27)⟩,⟨⟨(R u45 Z622 45),(R Z5811 u60 60),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2059,(R (R Z7658 u24 24) u30 30),Z2059,Z2059⟩,(R (R Z3104 u92 92) u128 128),(R Z4845 u27 27)⟩,⟨⟨Z1019,(R Z6732 u16 16),Z1019,Z1019⟩,(R u107 Z2273 107),Z3707,(R (R Z5009 u12 12) u60 60)⟩⟩,⟨⟨⟨Z185,(R (R Z5289 u60 60) u102 102),Z185,Z185⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z7183 u16 16),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,(R u113 Z2612 113),(R Z4200 u87 87)⟩,⟨⟨Z388,(R Z5555 u87 87),Z388,Z388⟩,⟨Z1882,(R Z7393 u16 16),Z1882,Z1882⟩,Z2843,(R Z4634 u102 102)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5854 u60 60),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z2085,(R Z7784 u30 30),Z2085,Z2085⟩,Z3328,Z4889⟩,⟨⟨Z1065,(R Z6849 u30 30),Z1065,Z1065⟩,(R u45 Z2330 45),Z3810,(R (R Z5044 u12 12) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5065 u78 78) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1090 u87 87),(R Z6885 u16 16),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u45 Z2338 45),Z3825⟩,⟨⟨Z192,(R Z5300 u60 60),Z192,Z192⟩,⟨Z1401,Z7196,Z1401,Z1401⟩,(R (R Z2650 u20 20) u60 60),(R Z4224 u102 102)⟩,⟨⟨Z393,(R (R Z5569 u60 60) u87 87),Z393,Z393⟩,⟨Z1887,(R Z7423 u24 24),Z1887,Z1887⟩,(R u64 Z2854 64),(R Z4664 u60 60)⟩,⟨⟨Z756,(R Z5994 u30 30),Z756,Z756⟩,⟨(R Z2096 u102 102),(R Z7792 u30 30),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z3375,(R Z4898 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5130 u27 27) u78 78) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,(R Z6950 u30 30),Z1132,Z1132⟩,(R u49 Z2505 49),(R Z4020 u102 102)⟩,⟨⟨Z263,(R (R Z5365 u20 20) u102 102),Z263,Z263⟩,⟨(R Z1517 u125 125),(R (R Z7298 u16 16) u30 30),(R Z1517 u125 125),(R Z1517 u125 125)⟩,Z2677,Z4346⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5684 u27 27) u60 60) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z2006,(R Z7492 u30 30),Z2006,Z2006⟩,(R Z2891 u128 128),(R Z4757 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6298,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2201,Z3467,(R Z4932 u12 12)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5174 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,Z7016,Z1161,Z1161⟩,Z2522,(R Z4088 u12 12)⟩,⟨⟨Z323,(R (R Z5428 u60 60) u87 87),Z323,Z323⟩,⟨Z1755,(R Z7326 u16 16),Z1755,Z1755⟩,Z2750,(R Z4406 u87 87)⟩,⟨⟨Z592,(R Z5789 u102 102),Z592,Z592⟩,⟨(R Z2048 u111 111),(R Z7601 u30 30),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u107 Z3041 107),(R Z4794 u20 20)⟩,⟨⟨(R Z934 u90 90),(R Z6466 u24 24),(R Z934 u90 90),(R Z934 u90 90)⟩,(R u107 Z2239 107),Z3641,(R (R Z4970 u12 12) u87 87)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5250 u27 27) u102 102),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1301 u90 90),(R Z7138 u30 30),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u113 Z2556 113),(R Z4148 u78 78)⟩,⟨⟨(R Z375 u16 16),Z5495,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1856,(R (R Z7365 u16 16) u30 30),Z1856,Z1856⟩,(R Z2813 u63 63),Z4536⟩,⟨⟨(R u109 Z660 109),(R Z5824 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2064,(R (R Z7769 u30 30) u31 31),Z2064,Z2064⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128),Z4870⟩,⟨⟨Z1028,(R (R Z6767 u16 16) u24 24),Z1028,Z1028⟩,(R u107 Z2278 107),Z3758,(R (R Z5026 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5070 u60 60) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z6918 u16 16),Z1095,Z1095⟩,(R u45 (R u43 Z2383 43) 45),Z3861⟩,⟨⟨(R u65 Z221 65),(R Z5322 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1410 u92 92),Z7223,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R (R Z2654 u20 20) u60 60),Z4234⟩,⟨⟨Z398,(R Z5577 u87 87),Z398,Z398⟩,⟨(R u109 Z1930 109),(R Z7435 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2869,Z4680⟩,⟨⟨(R Z772 u111 111),Z6058,(R Z772 u111 111),(R Z772 u111 111)⟩,Z2100,Z3392,(R (R (R Z4913 u12 12) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5135 u27 27) u60 60) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1136,(R Z6971 u24 24),Z1136,Z1136⟩,(R u113 Z2509 113),Z4034⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5387 u20 20) u60 60),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1610,(R Z7304 u16 16),Z1610,Z1610⟩,Z2681,Z4354⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5693 u27 27),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z2021,(R Z7533 u30 30),Z2021,Z2021⟩,Z2946,(R Z4764 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6342,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2206,Z3495,(R (R Z4943 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5184 u60 60) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1239,(R Z7054 u16 16),Z1239,Z1239⟩,(R u49 Z2526 49),(R Z4100 u12 12)⟩,⟨⟨Z335,Z5459,Z335,Z335⟩,⟨(R Z1780 u102 102),(R (R Z7332 u16 16) u24 24),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R Z2760 u62 62),(R Z4480 u27 27)⟩,⟨⟨Z609,Z5798,Z609,Z609⟩,⟨Z2052,(R Z7639 u24 24),Z2052,Z2052⟩,Z3080,Z4807⟩,⟨⟨Z971,(R Z6582 u30 30),Z971,Z971⟩,(R u43 Z2243 43),Z3672,(R (R (R Z4976 u12 12) u60 60) u87 87)⟩⟩,⟨⟨⟨Z175,(R Z5254 u27 27),Z175,Z175⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z7142 u30 30),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,(R u49 Z2576 49),(R Z4162 u78 78)⟩,⟨⟨Z381,(R Z5503 u60 60),Z381,Z381⟩,⟨Z1869,(R Z7377 u16 16),Z1869,Z1869⟩,(R u127 Z2821 127),Z4596⟩,⟨⟨(R Z693 u16 16),(R (R Z5832 u60 60) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2068,(R (R Z7773 u30 30) u31 31),Z2068,Z2068⟩,(R u126 (R Z3209 u125 125) 126),(R Z4877 u102 102)⟩,⟨⟨(R Z1037 u92 92),(R Z6774 u16 16),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u45 Z2310 45),Z3764,(R (R Z5032 u12 12) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5085 u20 20) u60 60) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z6925 u16 16),Z1114,Z1114⟩,(R Z2457 u16 16),Z3881⟩,⟨⟨(R u65 Z231 65),(R (R Z5333 u20 20) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1494,Z7242,Z1494,Z1494⟩,Z2666,(R Z4254 u20 20)⟩,⟨⟨Z405,(R Z5659 u27 27),Z405,Z405⟩,⟨Z1955,(R Z7454 u30 30),Z1955,Z1955⟩,Z2876,(R Z4700 u60 60)⟩,⟨⟨Z808,Z6086,Z808,Z808⟩,(R u109 (R u107 Z2139 107) 109),Z3451,(R (R Z4917 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5160 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R Z6980 u24 24),Z1140,Z1140⟩,(R u113 Z2513 113),(R (R Z4050 u12 12) u78 78)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z5399 u20 20),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7309 u16 16),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u113 Z2708 113),(R (R Z4376 u27 27) u87 87)⟩,⟨⟨Z512,(R (R Z5699 u27 27) u60 60),Z512,Z512⟩,⟨Z2029,(R Z7567 u24 24),Z2029,Z2029⟩,(R u126 Z2984 126),Z4773⟩,⟨⟨Z883,Z6406,Z883,Z883⟩,(R u107 Z2226 107),Z3506,(R (R Z4947 u12 12) u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5204 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z7061 u16 16),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,(R u49 Z2532 49),(R (R Z4112 u12 12) u60 60)⟩,⟨⟨(R Z350 u87 87),Z5476,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u43 Z1789 43),(R (R Z7338 u16 16) u24 24),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u126 Z2775 126),(R Z4492 u27 27)⟩,⟨⟨(R Z616 u92 92),(R Z5804 u60 60),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z2056,(R (R Z7655 u24 24) u30 30),Z2056,Z2056⟩,(R (R Z3101 u92 92) u128 128),(R Z4822 u87 87)⟩,⟨⟨(R Z988 u87 87),Z6658,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u107 Z2270 107),Z3683,(R (R Z4997 u12 12) u27 27)⟩⟩,⟨⟨⟨Z179,Z5278,Z179,Z179⟩,⟨(R u26 Z1316 26),(R Z7175 u16 16),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u113 Z2603 113),(R (R Z4178 u60 60) u78 78)⟩,⟨⟨Z385,(R Z5538 u87 87),Z385,Z385⟩,⟨Z1877,(R Z7385 u16 16),Z1877,Z1877⟩,Z2840,(R Z4624 u102 102)⟩,⟨⟨Z724,Z5843,Z724,Z724⟩,⟨Z2082,(R Z7779 u30 30),Z2082,Z2082⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z4883⟩,⟨⟨(R Z1041 u92 92),(R Z6809 u30 30),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u109 Z2322 109),Z3795,(R (R Z5039 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5110 u78 78) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,(R Z6929 u16 16),Z1126,Z1126⟩,(R (R Z2485 u111 111) u128 128),Z3984⟩,⟨⟨(R u65 Z239 65),(R (R Z5358 u20 20) u27 27),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1500,(R Z7263 u30 30),Z1500,Z1500⟩,Z2673,(R Z4314 u87 87)⟩,⟨⟨(R u65 Z446 65),(R Z5676 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1964,(R Z7458 u30 30),Z1964,Z1964⟩,Z2885,(R Z4745 u12 12)⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z6182,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,Z2175,Z3458,(R Z4928 u12 12)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5167 u78 78) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1145,(R Z7003 u30 30),Z1145,Z1145⟩,(R u113 Z2518 113),(R (R Z4074 u12 12) u27 27)⟩,⟨⟨Z309,(R (R Z5423 u87 87) u102 102),Z309,Z309⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7318 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2720 113),(R Z4398 u87 87)⟩,⟨⟨(R u107 Z548 107),(R Z5735 u60 60),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z2043 u111 111),(R (R Z7597 u30 30) u31 31),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u127 (R u107 Z3031 107) 127),(R (R Z4785 u20 20) u87 87)⟩,⟨⟨(R Z930 u90 90),Z6434,(R Z930 u90 90),(R Z930 u90 90)⟩,(R u107 Z2232 107),Z3613,(R Z4961 u12 12)⟩⟩,⟨⟨⟨Z141,(R Z5219 u60 60),Z141,Z141⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z7086 u30 30),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,(R u113 Z2552 113),(R Z4132 u78 78)⟩,⟨⟨Z354,(R (R Z5485 u60 60) u102 102),Z354,Z354⟩,⟨Z1837,(R Z7347 u16 16),Z1837,Z1837⟩,Z2797,(R (R Z4502 u27 27) u60 60)⟩,⟨⟨(R u45 Z628 45),(R Z5818 u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z2060,(R Z7675 u24 24),Z2060,Z2060⟩,(R u126 Z3201 126),(R (R Z4846 u27 27) u60 60)⟩,⟨⟨Z1021,(R Z6739 u30 30),Z1021,Z1021⟩,(R u107 Z2274 107),Z3708,(R Z5022 u12 12)⟩⟩,⟨⟨⟨Z186,Z5292,Z186,Z186⟩,⟨Z1397,(R Z7186 u16 16),Z1397,Z1397⟩,(R u113 Z2614 113),(R Z4206 u27 27)⟩,⟨⟨Z389,(R (R Z5562 u87 87) u102 102),Z389,Z389⟩,⟨Z1883,(R Z7402 u30 30),Z1883,Z1883⟩,(R u64 Z2845 64),(R Z4636 u102 102)⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z5857 u60 60),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z2092,(R Z7787 u30 30),Z2092,Z2092⟩,Z3351,Z4890⟩,⟨⟨Z1068,(R Z6850 u30 30),Z1068,Z1068⟩,(R u45 Z2331 45),Z3811,(R Z5047 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19754 ok19754)
