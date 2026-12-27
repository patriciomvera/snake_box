import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s26672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080943082922639376) (lf 57349) (lf 57349)) (node (lf 1450033) (lf 738678308946083848) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 936845490254381104) (lf 1728707) (lf 1728707)) (lf 112434676543674628493180980)) (node (node (lf 13624254603) (lf 900818886352863272) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 747685508469276684) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 6936777502612443775012) (lf 1810587) (lf 1810587)) (lf 14020088513050675216444)) (node (node (lf 12013707411) (lf 950349690724188172) (lf 12013707411) (lf 12013707411)) (node (lf 175926223011888) (lf 8707745985290935238668) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638241477) (lf 7231970447087142141994) (lf 15638241477) (lf 15638241477)) (lf 3424585)) (node (node (lf 125355399856260) (lf 14161362986) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560262142083443753096) (lf 6936741465019331723284) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1135039063399416036) (lf 129754720993336) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 878307490117713936))) (node (node (node (lf 7158066364012550996100) (lf 16643981352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703057) (lf 90169080578056) (lf 7583703057) (lf 7583703057)) (node (lf 974937) (lf 12349341752) (lf 974937) (lf 974937)) (lf 134705544077493)) (node (node (lf 5301739535) (lf 1080987063388209192) (lf 5301739535) (lf 5301739535)) (node (lf 4362543157) (lf 6936714439023520940044) (lf 4362543157) (lf 4362543157)) (node (lf 1024093) (lf 1062953976670814244) (lf 1024093) (lf 1024093)) (lf 2089087)) (node (node (lf 1237127) (lf 14161117196) (lf 1237127) (lf 1237127)) (node (lf 869299194036617376) (lf 801728704132038670) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16577847527) (lf 127554758180906) (lf 16577847527) (lf 16577847527)) (lf 3490133)) (node (node (lf 31338833174537) (lf 1062972119552196658) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028331806735) (lf 8707691946493453205524) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372026984762366017742) (lf 1071971073275052112) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 15033720928))) (node (node (node (lf 13221666949) (lf 131954281152576) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 96766150443016) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 1099008062188847212) (lf 2023575) (lf 2023575)) (lf 2039929)) (node (node (lf 26939175837705) (lf 9371846814931498893376) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819341467) (lf 7231889365801174908940) (lf 12819341467) (lf 12819341467)) (node (lf 8302034753247350751392) (lf 6936768496512700645414) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326217)) (node (node (lf 972878685320429716) (lf 116011094507580) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 8412670170696942895236) (lf 7231970431693979353102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803303) (lf 9002857881465015205936) (lf 136905372803303) (lf 136905372803303)) (lf 3342697)) (node (node (lf 3288686629) (lf 116012436930640) (lf 3288686629) (lf 3288686629)) (node (lf 6510223439) (lf 846766900637040676) (lf 6510223439) (lf 6510223439)) (node (lf 13577312605488510992432) (lf 134155988795496) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1144013272338382900))) (node (node (node (lf 1122313) (lf 139651802185806) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 6936615359831718608908) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777865) (lf 855777398694952996) (lf 1777865) (lf 1777865)) (lf 1121530463204868280)) (node (node (lf 114908697043081) (lf 8855392031758801862734) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548349) (lf 8707664920497642422284) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 129753513033766) (lf 1990891) (lf 1990891)) (lf 3277107)) (node (node (lf 15101075617) (lf 950373881590972452) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485877828) (lf 801728704534691860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 134152230699056) (lf 15906726059) (lf 15906726059)) (lf 3187075)) (node (node (lf 4093943821) (lf 720652915320127496) (lf 4093943821) (lf 4093943821)) (node (lf 62127843385361) (lf 11141382182) (lf 62127843385361) (lf 62127843385361)) (lf 1085498367919390896) (lf 1135043458626453624)))) (node (node (node (node (lf 1204357) (lf 8265069165716397735952) (lf 1204357) (lf 1204357)) (node (lf 925745) (lf 828750301493657608) (lf 925745) (lf 925745)) (node (lf 64327135043605) (lf 11812470832) (lf 64327135043605) (lf 64327135043605)) (lf 136905641320629)) (node (node (lf 11476885643) (lf 900825483422728232) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460757) (lf 846764700271607820) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 6936804524210208047140) (lf 2056403) (lf 2056403)) (lf 139105067245757)) (node (node (lf 1243039678052057092) (lf 1004399483322499084) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115691421873) (lf 114358605185036) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676901) (lf 9002857878166480322602) (lf 15906676901) (lf 15906676901)) (lf 3457357)) (node (node (lf 335911) (lf 950362887279837232) (lf 335911) (lf 335911)) (node (lf 13893197963) (lf 6567833605142233874452) (lf 13893197963) (lf 13893197963)) (node (lf 138554573168868) (lf 107764756545596) (lf 138554573168868) (lf 138554573168868)) (lf 1335336))) (node (node (node (lf 1409392645) (lf 109963242962996) (lf 1409392645) (lf 1409392645)) (node (lf 132504104607889) (lf 8560036922513145774088) (lf 132504104607889) (lf 132504104607889)) (node (lf 1827033) (lf 1062952876890751036) (lf 1827033) (lf 1827033)) (lf 9150688575524852891828)) (node (node (lf 79174434898054) (lf 8265006135112823734324) (lf 79174434898054) (lf 79174434898054)) (node (lf 8120705081) (lf 8707601870102859120652) (lf 8120705081) (lf 8120705081)) (node (lf 138553499295956) (lf 8707800041680603316260) (lf 138553499295956) (lf 138553499295956)) (lf 210015244697710)) (node (node (lf 10805764233) (lf 116011228577806) (lf 10805764233) (lf 10805764233)) (node (lf 1630403) (lf 10738581518) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 6789203556619568693296) (lf 15503777959) (lf 15503777959)) (lf 3490135)) (node (node (lf 26940786647049) (lf 1044951124375568440) (lf 26940786647049) (lf 26940786647049)) (node (lf 12322920481182758518798) (lf 9002857866071852417044) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1144046262788341966) (lf 8707800059272789360708) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 16644333688))) (node (node (node (lf 2617319431) (lf 113263120072776) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864371) (lf 103363220307976) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901717) (lf 6272640672762163413028) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466033208)) (node (node (lf 10035389090457605750796) (lf 8855392024062220468288) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16845873323) (lf 93467883945996) (lf 16845873323) (lf 16845873323)) (node (lf 843877) (lf 8707655927592038826022) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 1269787) (lf 1728672) (lf 1269787) (lf 1269787)) (node (lf 6912811079) (lf 1098982772213448718) (lf 6912811079) (lf 6912811079)) (node (lf 132506789388489) (lf 7674728336952530599984) (lf 132506789388489) (lf 132506789388489)) (lf 3457393)) (node (node (lf 4093992997) (lf 1098994320709419076) (lf 4093992997) (lf 4093992997)) (node (lf 44535523123217) (lf 1044925284241702948) (lf 44535523123217) (lf 44535523123217)) (lf 132507192107241) (lf 1080969471201927232))) (node (node (node (lf 9740205152083120300038) (lf 138552693194836) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64324987297813) (lf 78074720927756) (lf 64324987297813) (lf 64324987297813)) (node (lf 761883) (lf 9002776810074652622884) (lf 761883) (lf 761883)) (lf 16980599027)) (node (node (lf 97317584773257) (lf 9150666041026793046100) (lf 97317584773257) (lf 97317584773257)) (node (lf 8389107765) (lf 7674674273965792755724) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 6789194546121779052586) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 319523) (lf 1062972118612672548) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 1098966279941685268) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 101167015591986) (lf 16846250155) (lf 16846250155)) (lf 3416479)) (node (node (lf 3288686631) (lf 8559919828922833928200) (lf 3288686631) (lf 3288686631)) (node (lf 114912858284177) (lf 846770199171924010) (lf 114912858284177) (lf 114912858284177)) (lf 16443662515) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 8855446040869469945872) (lf 1204359) (lf 1204359)) (node (lf 4362477585) (lf 1062937482117349384) (lf 4362477585) (lf 4362477585)) (node (lf 134705007206549) (lf 1062947379332612146) (lf 134705007206549) (lf 134705007206549)) (lf 139104933028053)) (node (node (lf 79174300680324) (lf 1080969471201902632) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857885867424759956) (lf 1062937482385784844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056347) (lf 9002839860469435924516) (lf 2056347) (lf 2056347)) (lf 139104664395965)) (node (node (lf 12147925139) (lf 1004406080392364044) (lf 12147925139) (lf 12147925139)) (node (lf 106115691323553) (lf 129751768203276) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041038983332) (lf 7674728333653995716650) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408207)) (node (node (lf 126455045701766) (lf 1044957720908464176) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436383245) (lf 9002803822876323872788) (lf 5436383245) (lf 5436383245)) (node (lf 7584211023) (lf 114361826410556) (lf 7584211023) (lf 7584211023)) (lf 12886237248))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (node (lf 131954281685136) (lf 8560054936911655288840) (lf 131954281685136) (lf 131954281685136)) (node (lf 1728711) (lf 1062957274937262148) (lf 1728711) (lf 1728711)) (lf 8523817079)) (node (node (lf 113259295359110) (lf 8855392017465150701620) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524816023593) (lf 8560036924712169029644) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 9003074047650059616292) (lf 1843297) (lf 1843297)) (lf 1148553160883421374)) (node (node (lf 12416458901) (lf 14161182740) (lf 12416458901) (lf 12416458901)) (node (lf 5704818693) (lf 6272640660667535507470) (lf 5704818693) (lf 5704818693)) (node (lf 66528037642281) (lf 7674674293757002055728) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 57727112224777) (lf 950367286131720252) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 9003074038853966594068) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946257) (lf 130855037943876) (lf 62129856946257) (lf 62129856946257)) (lf 17046986878))) (node (node (node (lf 11208302727) (lf 136352864600136) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 8560226073697495678984) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272277) (lf 855775199671664676) (lf 15101272277) (lf 15101272277)) (lf 136905775554745)) (node (node (lf 97316511015053) (lf 9150593972437638709312) (lf 97316511015053) (lf 97316511015053)) (node (lf 12013887643) (lf 855780695619272716) (lf 12013887643) (lf 12013887643)) (node (lf 1925349) (lf 101166210285606) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 1269899) (lf 1004396186398179364) (lf 1269899) (lf 1269899)) (node (lf 15503843527) (lf 8781587005880947834894) (lf 15503843527) (lf 15503843527)) (node (lf 1117024664621465828) (lf 8560226095687728234544) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309941)) (node (node (lf 7315365931) (lf 15570985064) (lf 7315365931) (lf 7315365931)) (node (lf 6510223433) (lf 792724804620124198) (lf 6510223433) (lf 6510223433)) (lf 132507192074417) (lf 1008916280780783688))) (node (node (node (lf 13490004103) (lf 138553498501216) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025331) (lf 6493920523659648335884) (lf 134702591025331) (lf 134702591025331)) (node (lf 1007691) (lf 6936768495413189017636) (lf 1007691) (lf 1007691)) (lf 17114816747)) (node (node (lf 7674566190327676371080) (lf 9298276037806919712880) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 139101174472885) (lf 7231970430594467725324) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315726437) (lf 8560081977201117233194) (lf 7315726437) (lf 7315726437)) (lf 3473729)) (node (node (lf 1368227) (lf 1004399485067329574) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 6567779561946705330196) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389533805) (lf 9003074055346641010738) (lf 8389533805) (lf 8389533805)) (lf 3408255)) (node (node (lf 7449485351) (lf 720654014831771656) (lf 7449485351) (lf 7449485351)) (node (lf 132506252353737) (lf 1062942981286101034) (lf 132506252353737) (lf 132506252353737)) (lf 2007157) (lf 123154966773776)))) (node (node (node (node (lf 1335435) (lf 13825065000) (lf 1335435) (lf 1335435)) (node (lf 3288670225) (lf 6493992579054663139336) (lf 3288670225) (lf 3288670225)) (node (lf 9003002018649834406036) (lf 104465953980472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905641074869)) (node (node (lf 9463480452) (lf 1008916274136809512) (lf 9463480452) (lf 9463480452)) (node (lf 170432221610034) (lf 6272631652368769122316) (lf 170432221610034) (lf 170432221610034)) (node (lf 794717) (lf 8707709969688055742500) (lf 794717) (lf 794717)) (lf 1139548161054572732)) (node (node (lf 14295670933) (lf 1062965519932293132) (lf 14295670933) (lf 14295670933)) (node (lf 106115288670369) (lf 738678309348737038) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040927463) (lf 8560226092389193351210) (lf 16040927463) (lf 16040927463)) (lf 3539279)) (node (node (lf 57727112241189) (lf 14161412144) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124497688330010636) (lf 8707664924895688933396) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 140203907735783) (lf 129754989428796) (lf 140203907735783) (lf 140203907735783)) (lf 13825761358))) (node (node (node (lf 10000375941) (lf 109964048269376) (lf 10000375941) (lf 10000375941)) (node (lf 11289920812058490978322) (lf 7231916385199915925512) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023647) (lf 13959954512) (lf 2023647) (lf 2023647)) (lf 17114800375)) (node (node (lf 44531361898509) (lf 7600959383852160712768) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711688377) (lf 6567806579146423091212) (lf 16711688377) (lf 16711688377)) (node (lf 193520556802128) (lf 6494019617145101828134) (lf 193520556802128) (lf 193520556802128)) (lf 3318163)) (node (node (lf 14564139169) (lf 122607358967856) (lf 14564139169) (lf 14564139169)) (node (lf 125908377182341) (lf 6936768483318561112078) (lf 125908377182341) (lf 125908377182341)) (node (lf 108807456308923179341512744) (lf 101166881374256) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3514795)) (node (node (lf 57728185999369) (lf 1062972120223285308) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125265038) (lf 765702107344224292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695729) (lf 129756331606096) (lf 62129722695729) (lf 62129722695729)) (lf 136352529055784))) (node (node (node (lf 13355835527) (lf 123159127523406) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286613) (lf 134149546344456) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272265) (lf 6494019616045590200356) (lf 15101272265) (lf 15101272265)) (lf 1121531563521933496)) (node (node (lf 114909770817679) (lf 8265069196502723313736) (lf 114909770817679) (lf 114909770817679)) (node (lf 1126004373065187482) (lf 8707655913298387664908) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1925351) (lf 12752044070) (lf 1925351) (lf 1925351)) (lf 3522847)) (node (node (lf 2342926) (lf 1004406082002976804) (lf 2342926) (lf 2342926)) (node (lf 57729796874309) (lf 738678309751390228) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117024664621449416) (lf 127555160834096) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3449251)) (node (node (lf 7315267621) (lf 15839518828) (lf 7315267621) (lf 7315267621)) (node (lf 6510223377) (lf 1044926383753330726) (lf 6510223377) (lf 6510223377)) (lf 132507057660081) (lf 1080987068958376032))) (node (node (node (lf 2885804043) (lf 139654083887216) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573461) (lf 8707529812508821061644) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 8707655926492527198244) (lf 1827037) (lf 1827037)) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 1044951121154342920) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1581121) (lf 9002857861673805905932) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 8707664936990316838954) (lf 7852564549) (lf 7852564549)) (lf 3260741)) (node (node (lf 3557105701) (lf 14161330214) (lf 3557105701) (lf 3557105701)) (node (lf 7969930299079227113608) (lf 9002749779680795328532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1024109) (lf 103366441533496) (lf 1024109) (lf 1024109)) (lf 3539327)) (node (node (lf 7449436175) (lf 6936615357632695353352) (lf 7449436175) (lf 7449436175)) (node (lf 1080987069898670224) (lf 828759099197292592) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 66528306045013) (lf 139647641436176))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855301925681393827856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 401449) (lf 747685508200841224) (lf 401449) (lf 401449)) (node (lf 1990867) (lf 1044931881311469616) (lf 1990867) (lf 1990867)) (lf 112434676557187076642734132)) (node (node (lf 10403045515) (lf 1008905279020367912) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025301) (lf 765699906978791436) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056415) (lf 8707664933691781955620) (lf 2056415) (lf 2056415)) (lf 14020088513050138345532)) (node (node (lf 12013723795) (lf 1004392886252634124) (lf 12013723795) (lf 12013723795)) (node (lf 175926222979120) (lf 107761535320076) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638241445) (lf 7674692304856976687146) (lf 15638241445) (lf 15638241445)) (lf 3457353)) (node (node (lf 1026919682161262724) (lf 14966669354) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 8707628896098669903892) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 134152767569976) (lf 131957302051044) (lf 131957302051044)) (lf 1080971122617221136))) (node (node (node (lf 872488965) (lf 16912449576) (lf 872488965) (lf 872488965)) (node (lf 35737416572945) (lf 6494001586253917896712) (lf 35737416572945) (lf 35737416572945)) (node (lf 974919) (lf 882808891795603516) (lf 974919) (lf 974919)) (lf 9298276040563618513108)) (node (node (lf 5301739535) (lf 1135030259721961512) (lf 5301739535) (lf 5301739535)) (node (lf 3825639465) (lf 855774098549407756) (lf 3825639465) (lf 3825639465)) (node (lf 15101305045) (lf 12752027684) (lf 15101305045) (lf 15101305045)) (lf 1720444884832141422)) (node (node (lf 10805764245) (lf 14966423564) (lf 10805764245) (lf 10805764245)) (node (lf 869298094524989600) (lf 846764700405825550) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040911047) (lf 9003074050948594499626) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 57728185999399) (lf 14161428530) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920481182758551622) (lf 9002839851673342902292) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1144046262788374758) (lf 13960200272) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 15033983072))) (node (node (node (lf 13221798021) (lf 136352327729216) (lf 13221798021) (lf 13221798021)) (node (lf 33538930286643) (lf 8560117987306438590472) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002143725928598) (lf 15839002732) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 66528306077753)) (node (node (lf 44531361882121) (lf 7822347334334842257472) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685041835) (lf 7674611223571009454092) (lf 12685041835) (lf 12685041835)) (node (lf 1013431976714764448) (lf 855780697364103206) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375377)) (node (node (lf 972878684649324680) (lf 116011631378500) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1026937276495052932) (lf 103363622961166) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404873) (lf 103365904662576) (lf 132506789404873) (lf 132506789404873)) (lf 3285391)) (node (node (lf 4094042155) (lf 129757338910828) (lf 4094042155) (lf 4094042155)) (node (lf 7583965263) (lf 104464611803172) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488510795824) (lf 130857722298476) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 927847081589604387))) (node (node (node (lf 40134926016521) (lf 123159530176596) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538661720085) (lf 7674485122781442850828) (lf 33538661720085) (lf 33538661720085)) (node (lf 2040025) (lf 7674611236765148987428) (lf 2040025) (lf 2040025)) (lf 8523849851)) (node (node (lf 97317584773261) (lf 9371900865823608832078) (lf 97317584773261) (lf 97317584773261)) (node (lf 4362575925) (lf 9002812825677532119052) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 130853024677926) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 123708011454609) (lf 1044951123033391140) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485861384) (lf 828750302298963988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846282987) (lf 6936804531906789441586) (lf 16846282987) (lf 16846282987)) (lf 3219847)) (node (node (lf 7315365925) (lf 6124949611188743929864) (lf 7315365925) (lf 7315365925)) (node (lf 62128917192721) (lf 792727003643379754) (lf 62128917192721) (lf 62128917192721)) (lf 1085498367650955440) (lf 1144050657881211000)))) (node (node (node (node (lf 1335429) (lf 8855364976076177129488) (lf 1335429) (lf 1335429)) (node (lf 4362477609) (lf 846764700003172360) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726248130400632900) (lf 828760198708920370) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576213)) (node (node (lf 13624500363) (lf 927847081589604392) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 104464343203852) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 855785095276462116) (lf 1728667) (lf 1728667)) (lf 139105067180221)) (node (node (lf 10182981059645083369476) (lf 950357387305697292) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115691421857) (lf 8707908114877520871436) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547845) (lf 103365502009386) (lf 16443547845) (lf 16443547845)) (lf 3490125)) (node (node (lf 11208507526) (lf 1004406082808283184) (lf 11208507526) (lf 11208507526)) (node (lf 1053955576127045770) (lf 6789194534027151147028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 8560226102284798001212) (lf 1957999) (lf 1957999)) (lf 1597480))) (node (node (node (lf 4630618117) (lf 113261777895476) (lf 4630618117) (lf 4630618117)) (node (lf 12886352016) (lf 91268592222216) (lf 12886352016) (lf 12886352016)) (node (lf 1777863) (lf 1098981673909780540) (lf 1777863) (lf 1777863)) (lf 9298262528114529304756)) (node (node (lf 927820697673220230) (lf 9371810779537410097204) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8120639529) (lf 9002749775282748817420) (lf 8120639529) (lf 8120639529)) (node (lf 1843423) (lf 114360215797796) (lf 1843423) (lf 1843423)) (lf 1148555360443678942)) (node (node (lf 12416458903) (lf 950356288330924052) (lf 12416458903) (lf 12416458903)) (node (lf 1663171) (lf 6125057700878335901710) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 8707664940288851722288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835)) (node (node (lf 57727649128485) (lf 1062965522885083192) (lf 57727649128485) (lf 57727649128485)) (node (lf 12322920480632667160590) (lf 103364025614356) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1144045712696983758) (lf 8781587035567761784900) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 16644595832))) (node (node (node (lf 2617368583) (lf 116561655005256) (lf 2617368583) (lf 2617368583)) (node (lf 33538661834789) (lf 1044939576282251272) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288969) (lf 6494001601647080685604) (lf 6510288969) (lf 6510288969)) (lf 13872496543862660726840)) (node (node (lf 10035389090457605750792) (lf 9298113881832055013440) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819259563) (lf 6567833600744187363340) (lf 12819259563) (lf 12819259563)) (node (lf 942183) (lf 96768163708966) (lf 942183) (lf 942183)) (lf 3277077)) (node (node (lf 221203) (lf 1826976) (lf 221203) (lf 221203)) (node (lf 13893181639) (lf 12751847438) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 8560172052492199690288) (lf 136904835899593) (lf 136904835899593)) (lf 3482023)) (node (node (lf 2885984269) (lf 14161576004) (lf 2885984269) (lf 2885984269)) (node (lf 62128917192783) (lf 1062939682751217700) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107217) (lf 1080971125838446656))) (node (node (node (lf 9740205152083120300036) (lf 139652204838996) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 103916265447603) (lf 720657313635139596) (lf 103916265447603) (lf 103916265447603)) (node (lf 680011) (lf 93469494558756) (lf 680011) (lf 680011)) (lf 16980599019)) (node (node (lf 114910844559497) (lf 9298239993616737894484) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953559221) (lf 8707691942095406694412) (lf 12953559221) (lf 12953559221)) (node (lf 1597603) (lf 6936768498711723900970) (lf 1597603) (lf 1597603)) (lf 3375425)) (node (node (lf 352291) (lf 1071972720797663268) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 10738630676) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 9002857882564526833714) (lf 15772246187) (lf 15772246187)) (lf 3506557)) (node (node (lf 3288686607) (lf 8707493781512778776584) (lf 3288686607) (lf 3288686607)) (node (lf 132506252353743) (lf 882798996190953514) (lf 132506252353743) (lf 132506252353743)) (lf 16577880243) (lf 109960827043856)))) (node (node (node (node (lf 1335431) (lf 12080021544) (lf 1335431) (lf 1335431)) (node (lf 7583834161) (lf 1098966279136378888) (lf 7583834161) (lf 7583834161)) (node (lf 134704470204565) (lf 1098976176351641650) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028021)) (node (node (lf 79174300680324) (lf 1116998268757737512) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002839869819446395028) (lf 1071944681640542220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956932425629850) (lf 101166076067876) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139104127525053)) (node (node (lf 14295408787) (lf 116011228561420) (lf 14295408787) (lf 14295408787)) (node (lf 106115557171377) (lf 130851279847436) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449944167) (lf 8560172049193664806954) (lf 7449944167) (lf 7449944167)) (lf 3440975)) (node (node (lf 26940786663461) (lf 1062965522348212272) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315529741) (lf 96766955749396) (lf 7315529741) (lf 7315529741)) (node (lf 8523735119) (lf 8707908141265799938108) (lf 8523735119) (lf 8523735119)) (lf 13087801408))) (node (node (node (lf 10000343173) (lf 136351522422836) (lf 10000343173) (lf 10000343173)) (node (lf 131954281685136) (lf 93467615510536) (lf 131954281685136) (lf 131954281685136)) (node (lf 2023635) (lf 13154648132) (lf 2023635) (lf 2023635)) (lf 991351)) (node (node (lf 1187857) (lf 9298113875234985246772) (lf 1187857) (lf 1187857)) (node (lf 12953526453) (lf 8781397853597086302220) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401323098192) (lf 129753378816036) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162371)) (node (node (lf 12416360585) (lf 14966489108) (lf 12416360585) (lf 12416360585)) (node (lf 97926681115941660810297348) (lf 6936723447322287325198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 8560118009296671146032) (lf 62129453998121) (lf 62129453998121)) (lf 3440993)) (node (node (lf 31339370061833) (lf 950373883201585212) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297862) (lf 129752305074196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946225) (lf 134153572876356) (lf 62129856946225) (lf 62129856946225)) (lf 17047249022))) (node (node (node (lf 13355786375) (lf 138551887888456) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 114358336749576) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368585) (lf 7674593222366639472676) (lf 14564368585) (lf 14564368585)) (lf 136905641238745)) (node (node (lf 88520417992841) (lf 9298167925027583557696) (lf 88520417992841) (lf 88520417992841)) (node (lf 16845791403) (lf 7231916387398939181068) (lf 16845791403) (lf 16845791403)) (node (lf 1990885) (lf 8560136018197622521894) (lf 1990885) (lf 1990885)) (lf 3440927)) (node (node (lf 19193348110) (lf 950356289404665892) (lf 19193348110) (lf 19193348110)) (node (lf 13893165191) (lf 114358739402766) (lf 13893165191) (lf 13893165191)) (node (lf 1080992019110461640) (lf 8781587024572645507120) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375481)) (node (node (lf 7315218445) (lf 15571083368) (lf 7315218445) (lf 7315218445)) (node (lf 7583965257) (lf 828753601639153702) (lf 7583965257) (lf 7583965257)) (lf 132507191877809) (lf 1117002671837872200))) (node (node (node (lf 9731907717) (lf 139653010145376) (lf 9731907717) (lf 9731907717)) (node (lf 103915996995749) (lf 6567707499954620760076) (lf 103915996995749) (lf 103915996995749)) (node (lf 614427) (lf 855780697229885476) (lf 614427) (lf 614427)) (lf 2089211)) (node (node (lf 7674638247921714299016) (lf 950349690455752712) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 138551351550132) (lf 7674692288364302270476) (lf 138551351550132) (lf 138551351550132)) (node (lf 7047258181) (lf 8707655929791062081578) (lf 7047258181) (lf 7047258181)) (lf 3506497)) (node (node (lf 1400995) (lf 950362886608748582) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 6789140490831622602772) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389533805) (lf 129754318340146) (lf 8389533805) (lf 8389533805)) (lf 3441023)) (node (node (lf 7449485327) (lf 6051171642093026263048) (lf 7449485327) (lf 7449485327)) (node (lf 123709085524113) (lf 1071950180540858410) (lf 123709085524113) (lf 123709085524113)) (lf 66528306159701) (lf 131951059927056)))) (node (node (node (node (lf 1597579) (lf 14227767336) (lf 1597579) (lf 1597579)) (node (lf 7583703081) (lf 6936714436824497684488) (lf 7583703081) (lf 7583703081)) (node (lf 9002984002601856041108) (lf 1044936279357980728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664461525)) (node (node (lf 9664831620) (lf 1135017065582231592) (lf 9664831620) (lf 9664831620)) (node (lf 1396180759429398566) (lf 6493992581253686394892) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 8389402717) (lf 9002857874867945439268) (lf 8389402717) (lf 8389402717)) (lf 1139548160517701820)) (node (node (lf 117110136283269) (lf 1062972117002059788) (lf 117110136283269) (lf 117110136283269)) (node (lf 869299194305118384) (lf 747685508603494414) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 8707800044979138199594) (lf 16577798375) (lf 16577798375)) (lf 3375445)) (node (node (lf 31339370061863) (lf 14966718512) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249124504285802479628) (lf 9002812830075578630164) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 140203907735759) (lf 130854501072956) (lf 140203907735759) (lf 140203907735759)) (lf 13826023502))) (node (node (node (lf 11074117765) (lf 113262583201856) (lf 11074117765) (lf 11074117765)) (node (lf 16308936883) (lf 7674638242969750470664) (lf 16308936883) (lf 16308936883)) (node (lf 1826967) (lf 1062977066146562152) (lf 1826967) (lf 1826967)) (lf 16712130791)) (node (node (lf 26939175854089) (lf 7822320312737077985344) (lf 26939175854089) (lf 26939175854089)) (node (lf 136352328261812) (lf 6789167508031340363788) (lf 136352328261812) (lf 136352328261812)) (node (lf 193520556769360) (lf 6936741474914936373286) (lf 193520556769360) (lf 193520556769360)) (lf 3514795)) (node (node (lf 14564139145) (lf 122607493185586) (lf 14564139145) (lf 14564139145)) (node (lf 1026937276696404162) (lf 7674638246268285353998) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751456828358694338600) (lf 7231970450385677025328) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539297)) (node (node (lf 1400875) (lf 1098994320172548156) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 792723705108496420) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 130855843250256) (lf 62129722499121) (lf 62129722499121)) (lf 954870335466537012))) (node (node (node (lf 11208417415) (lf 131955220676686) (lf 11208417415) (lf 11208417415)) (node (lf 64325524332597) (lf 720654015100207116) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711950553) (lf 6567806592340562624548) (lf 16711950553) (lf 16711950553)) (lf 1121531563521802424)) (node (node (lf 114910844559503) (lf 8855365006862502707272) (lf 114910844559503) (lf 114910844559503)) (node (lf 1126004373065121946) (lf 9002803818478277361676) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1990887) (lf 8560226090190170095654) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 19193348110) (lf 116011228758052) (lf 19193348110) (lf 19193348110)) (node (lf 44535120437257) (lf 747685509006147604) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 9003074054247129382960) (lf 16040960235) (lf 16040960235)) (lf 3473785)) (node (node (lf 4094042125) (lf 16376291444) (lf 4094042125) (lf 4094042125)) (node (lf 7583965201) (lf 1062940782262845478) (lf 7583965201) (lf 7583965201)) (lf 132506789224625) (lf 1144037463741677664))) (node (node (node (lf 9597722763) (lf 138555109113976) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 9002677717688710758412) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810643) (lf 9002803831672416895012) (lf 1810643) (lf 1810643)) (lf 68727329366077)) (node (node (lf 1204243) (lf 950340894631034892) (lf 1204243) (lf 1204243)) (node (lf 1441187618913452080) (lf 103363488743436) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564517) (lf 97867943788586) (lf 7852564517) (lf 7852564517)) (lf 3293509)) (node (node (lf 88255274414891845003001860) (lf 1004399485335765034) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560226109437932765320) (lf 90169885884436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091627) (lf 12752191544) (lf 139104396091627) (lf 139104396091627)) (lf 10939924496)) (node (node (lf 7449403407) (lf 8707502788712033533960) (lf 7449403407) (lf 7449403407)) (node (lf 1080987069898621072) (lf 846773497706807344) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 66528305913909) (lf 864770297587630096))))) (node (node (node (node (node (lf 1106053) (lf 8265042144118633463824) (lf 1106053) (lf 1106053)) (node (lf 532529) (lf 765699906710355976) (lf 532529) (lf 532529)) (node (lf 1728659) (lf 1062946279820984368) (lf 1728659) (lf 1728659)) (lf 139104933028083)) (node (node (lf 11476787339) (lf 1080962874132037672) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 792721504743063564) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 9002812838871671652388) (lf 1826971) (lf 1826971)) (lf 14020088509751603462204)) (node (node (lf 1220629) (lf 950350790235832332) (lf 1220629) (lf 1220629)) (node (lf 1441187618913452080) (lf 8560226075896518934540) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443613413) (lf 8560136020396645777450) (lf 16443613413) (lf 16443613413)) (lf 3375437)) (node (node (lf 1026919682161262724) (lf 1004400585250062384) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 647243) (lf 9002776801278559600660) (lf 647243) (lf 647243)) (node (lf 138554573168874) (lf 12752224316) (lf 138554573168874) (lf 138554573168874)) (lf 1116999919636250640))) (node (node (node (lf 2483101701) (lf 17046683688) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446953) (lf 6789149491433807593480) (lf 62126769446953) (lf 62126769446953)) (node (lf 1540295949653000262) (lf 936852087324147772) (lf 1540295949653000262) (lf 1540295949653000262)) (lf 9298276040563618513076)) (node (node (lf 647183) (lf 1135039055815114792) (lf 647183) (lf 647183)) (node (lf 8120639541) (lf 7674584201973245181964) (lf 8120639541) (lf 8120639541)) (node (lf 16980386013) (lf 107763145932836) (lf 16980386013) (lf 16980386013)) (lf 210015244730486)) (node (node (lf 10134659209) (lf 950349690858405902) (lf 10134659209) (lf 10134659209)) (node (lf 565315) (lf 936836692953399310) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 129753781469226) (lf 16040911015) (lf 16040911015)) (lf 3408215)) (node (node (lf 57727112241161) (lf 14966734898) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322785372643846045710) (lf 101165002326036) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1080995317913796814) (lf 15839248492) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 16107462768))) (node (node (node (lf 7231862348606289805445) (lf 138551351017536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339638579237) (lf 101164197019656) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288981) (lf 15973220462) (lf 6510288981) (lf 6510288981)) (lf 13872496543863466164312)) (node (node (lf 44533509398541) (lf 9298086860234290741312) (lf 44533509398541) (lf 44533509398541)) (node (lf 12685041819) (lf 8707628891700623392780) (lf 12685041819) (lf 12685041819)) (node (lf 1013431976714698912) (lf 7674638259462424887334) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490065)) (node (node (lf 972878685320429704) (lf 116012436684880) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1630279) (lf 1062953975194419214) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1062953977476120624) (lf 136904835915977) (lf 136904835915977)) (lf 3375473)) (node (node (lf 3288686605) (lf 1827006) (lf 3288686605) (lf 3288686605)) (node (lf 5436465169) (lf 882795697656070180) (lf 5436465169) (lf 5436465169)) (node (lf 13577312605488242360368) (lf 134156257230956) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 927847081589628992))) (node (node (node (lf 79791760605864921497911300) (lf 131955623329876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325524299813) (lf 8707502790911056789516) (lf 64325524299813) (lf 64325524299813)) (node (lf 761931) (lf 8560054952304818077732) (lf 761931) (lf 761931)) (lf 8523833451)) (node (node (lf 114909770817677) (lf 8855446074954330406990) (lf 114909770817677) (lf 114909770817677)) (node (lf 68723839311925) (lf 97865930522636) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 134151559610406) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 123158188531856) (lf 1044957720103157796) (lf 123158188531856) (lf 123158188531856)) (node (lf 128106595147973) (lf 846764700808478740) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 8707691962986127622194) (lf 16040943819) (lf 16040943819)) (lf 3375485)) (node (node (lf 7315169293) (lf 6493884492663606050824) (lf 7315169293) (lf 7315169293)) (node (lf 123709085573321) (lf 801734202898137130) (lf 123709085573321) (lf 123709085573321)) (lf 1085497268139327664) (lf 9664004112)))) (node (node (node (node (lf 1597573) (lf 9150512881256066826256) (lf 1597573) (lf 1597573)) (node (lf 3288670225) (lf 936836692550746120) (lf 3288670225) (lf 3288670225)) (node (lf 102762089264516544363790356) (lf 846774597218435122) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576181)) (node (node (lf 1155085) (lf 954868679756480552) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 882793497290637324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056395) (lf 8560118002699601379364) (lf 2056395) (lf 2056395)) (lf 139104664527069)) (node (node (lf 10182981059645083369476) (lf 950360685840629772) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115691389105) (lf 127552744914956) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547813) (lf 1062953977073467434) (lf 16443547813) (lf 16443547813)) (lf 3539277)) (node (node (lf 15436406946) (lf 950367285326413872) (lf 15436406946) (lf 15436406946)) (node (lf 7315480645) (lf 6936768486617095995412) (lf 7315480645) (lf 7315480645)) (node (lf 69826572574799) (lf 8707800054874742849596) (lf 69826572574799) (lf 69826572574799)) (lf 12080930868))) (node (node (node (lf 2483200005) (lf 116560312827956) (lf 2483200005) (lf 2483200005)) (node (lf 16107700401) (lf 7231889363602151653384) (lf 16107700401) (lf 16107700401)) (node (lf 2023641) (lf 12617777212) (lf 2023641) (lf 2023641)) (lf 9298276040562678857908)) (node (node (lf 113259362508938) (lf 8855337974269622157364) (lf 113259362508938) (lf 113259362508938)) (node (lf 66524816023605) (lf 90169349013516) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 8707908128071660404772) (lf 1827023) (lf 1827023)) (lf 1148555360443547838)) (node (node (lf 12416376969) (lf 950362885400789012) (lf 12416376969) (lf 12416376969)) (node (lf 1613893) (lf 6493992582353198022670) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 9002812845468741419056) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 31338833158153) (lf 1062972119954849848) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967755) (lf 12751896596) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 114362363281476) (lf 1974385) (lf 1974385)) (lf 16912769148))) (node (node (node (lf 4764852231) (lf 123158724870216) (lf 4764852231) (lf 4764852231)) (node (lf 33538661834773) (lf 8707745983091911983112) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967257) (lf 6789149506826970382372) (lf 8120967257) (lf 8120967257)) (lf 13872496542763149099064)) (node (node (lf 79724190736521) (lf 9371900858127027437632) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819194011) (lf 6789194529629104635916) (lf 12819194011) (lf 12819194011)) (node (lf 106994141370981130044981282) (lf 7674674288259443916838) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293461)) (node (node (lf 221195) (lf 1004393987374891044) (lf 221195) (lf 221195)) (node (lf 15503794375) (lf 107761669537806) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803273) (lf 8707746005082144538672) (lf 136905372803273) (lf 136905372803273)) (lf 3506545)) (node (node (lf 7315218469) (lf 14161674320) (lf 7315218469) (lf 7315218469)) (node (lf 53331750412305) (lf 1098968479770247204) (lf 53331750412305) (lf 53331750412305)) (lf 132507192107185) (lf 1135012670153392192))) (node (node (node (lf 9731907719) (lf 131956428636256) (lf 9731907719) (lf 9731907719)) (node (lf 101716973740197) (lf 6051198665889813790732) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007699) (lf 6567833613938326896676) (lf 1007699) (lf 1007699)) (lf 2072827)) (node (node (lf 114910844690577) (lf 9372026969911710318676) (lf 114910844690577) (lf 114910844690577)) (node (lf 16980123837) (lf 9002839847275296391180) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 855780697632538666) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 417827) (lf 14161313828) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 6272631656766815633428) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 103366038880306) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359103)) (node (node (lf 7449485355) (lf 76974940848136) (lf 7449485355) (lf 7449485355)) (node (lf 123709085573265) (lf 936842191719497770) (lf 123709085573265) (lf 123709085573265)) (lf 16846315699) (lf 113259361976336)))) (node (node (node (node (lf 1597575) (lf 12885426216) (lf 1597575) (lf 1597575)) (node (lf 7583703057) (lf 10738532360) (lf 7583703057) (lf 7583703057)) (node (lf 9003002018649834406084) (lf 11946688562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905641205973)) (node (node (lf 79174300680324) (lf 1135012667535654952) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857885867424645268) (lf 1098966279404814348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 7674692301558441803812) (lf 1810525) (lf 1810525)) (lf 1139548161054703836)) (node (node (lf 12147925125) (lf 122608298328076) (lf 12147925125) (lf 12147925125)) (node (lf 106115557171361) (lf 134149814779916) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 8707746001783609655338) (lf 7047274567) (lf 7047274567)) (lf 3457359)) (node (node (lf 31338833174565) (lf 1062972119417978928) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315431437) (lf 6789203541226405904404) (lf 7315431437) (lf 7315431437)) (node (lf 140203907735787) (lf 127555966140476) (lf 140203907735787) (lf 140203907735787)) (lf 13423108168))) (node (node (node (lf 11074084997) (lf 138550545711156) (lf 11074084997) (lf 11074084997)) (node (lf 131954281685136) (lf 6789194527430081380360) (lf 131954281685136) (lf 131954281685136)) (node (lf 1728663) (lf 1062963872007028816) (lf 1728663) (lf 1728663)) (lf 1040503)) (node (node (lf 9346855575561) (lf 9150666023434607001652) (lf 9346855575561) (lf 9346855575561)) (node (lf 136902151184565) (lf 91268860657676) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585320401323098192) (lf 130852890460196) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260675)) (node (node (lf 12416458889) (lf 122606553661476) (lf 12416458889) (lf 12416458889)) (node (lf 125908377215173) (lf 91268994875406) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 8707691961886615994416) (lf 66527500509225) (lf 66527500509225)) (lf 3473761)) (node (node (lf 57728186064937) (lf 1044951124644003900) (lf 57728186064937) (lf 57728186064937)) (node (lf 8191291231262545068174) (lf 134150351650836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913457) (lf 127557308317776) (lf 62129856913457) (lf 62129856913457)) (lf 98966985670696))) (node (node (node (lf 10134610055) (lf 139651399532616) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412501) (lf 127552476479496) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885013) (lf 8560036937906308562980) (lf 16711885013) (lf 16711885013)) (lf 136905641238713)) (node (node (lf 97316511015049) (lf 9298239982621621616704) (lf 97316511015049) (lf 97316511015049)) (node (lf 855787295240175770) (lf 7674638245168773726220) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1876163) (lf 103365233573926) (lf 1876163) (lf 1876163)) (lf 3473695)) (node (node (lf 2342938) (lf 1004399484933111844) (lf 2342938) (lf 2342938)) (node (lf 8486430125394151096454) (lf 129751902421006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 114361021104176) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408249)) (node (node (lf 4094042149) (lf 1099008065611399276) (lf 4094042149) (lf 4094042149)) (node (lf 5436416017) (lf 846768000148668454) (lf 5436416017) (lf 5436416017)) (lf 132507057856721) (lf 1117009268907638868))) (node (node (node (lf 13490069641) (lf 136355548954736) (lf 13490069641) (lf 13490069641)) (node (lf 99517816152213) (lf 6789068428839538032652) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007643) (lf 7231916400593078714404) (lf 1007643) (lf 1007643)) (lf 2056435)) (node (node (lf 7674638256168252850316) (lf 950360685572194312) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114341567) (lf 8560136003903971360780) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 9002803834970951778346) (lf 7047258149) (lf 7047258149)) (lf 3522881)) (node (node (lf 1466531) (lf 1044957720237375526) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 6936714443421567451156) (lf 128107132035209) (lf 128107132035209)) (node (lf 925805) (lf 134152364916786) (lf 925805) (lf 925805)) (lf 3473791)) (node (node (lf 2886000655) (lf 6493893499862860808200) (lf 2886000655) (lf 2886000655)) (node (lf 132505178546321) (lf 1098971778305130538) (lf 132505178546321) (lf 132505178546321)) (lf 68727597867093) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 15033172008) (lf 1335443) (lf 1335443)) (node (lf 4362477585) (lf 855774098280972296) (lf 4362477585) (lf 4362477585)) (node (lf 9003002017000365523092) (lf 1062950677867495480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461493)) (node (node (lf 1171471) (lf 1135020364117164072) (lf 1171471) (lf 1171471)) (node (lf 170432221610022) (lf 6567779557548658819084) (lf 170432221610022) (lf 170432221610022)) (node (lf 761941) (lf 103365099356196) (lf 761941) (lf 761941)) (lf 9335178535360133824700)) (node (node (lf 954862087049461892) (lf 1071972719187050508) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 869299194305118368) (lf 765699907113009166) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257863) (lf 114360618450986) (lf 15638257863) (lf 15638257863)) (lf 3391829)) (node (node (lf 26940786663433) (lf 116011228872754) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285802430476) (lf 97866467393556) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 140203773485263) (lf 134153036005436) (lf 140203773485263) (lf 140203773485263)) (lf 14228414548))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (node (lf 16308920467) (lf 8560081958509419560968) (lf 16308920467) (lf 16308920467)) (node (lf 2023623) (lf 1099005863165591656) (lf 2023623) (lf 2023623)) (lf 17114783987)) (node (node (lf 44531361898505) (lf 8855337980866691924032) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819341491) (lf 6936741460621285212172) (lf 12819341491) (lf 12819341491)) (node (lf 123709622460577) (lf 93469628776486) (lf 123709622460577) (lf 123709622460577)) (lf 3211529)) (node (node (lf 828750302433935496) (lf 116010826072120) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 954873085387358340) (lf 96766553096206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807751488355205487591464) (lf 8560136023695180660784) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260771)) (node (node (lf 15771984011) (lf 14161510460) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 801730904363253796) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 129757942218856) (lf 62129454063665) (lf 62129454063665)) (lf 1116999922052169780))) (node (node (node (lf 13356032135) (lf 136353267253326) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 6124958620587021942796) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843417) (lf 6789167521225479897124) (lf 1843417) (lf 1843417)) (lf 9187586568371679461560)) (node (node (lf 88520417976457) (lf 8855446071655795523656) (lf 88520417976457) (lf 88520417976457)) (node (lf 1126003272882405530) (lf 96766418878476) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1892547) (lf 114360350015526) (lf 1892547) (lf 1892547)) (lf 3359023)) (node (node (lf 12953329809) (lf 122608298524708) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 765699907515662356) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 129754184122416) (lf 16846266603) (lf 16846266603)) (lf 3506553)) (node (node (lf 7315365937) (lf 16376389748) (lf 7315365937) (lf 7315365937)) (node (lf 62128917192777) (lf 1071947981517602854) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367919587536) (lf 1117024662070427760))) (node (node (node (lf 10403029131) (lf 139654620758136) (lf 10403029131) (lf 10403029131)) (node (lf 134702859493557) (lf 81373255860236) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810635) (lf 96768029491236) (lf 1810635) (lf 1810635)) (lf 14020088513050675347548)) (node (node (lf 1812111379) (lf 116009215295500) (lf 1812111379) (lf 1812111379)) (node (lf 1441187618913452080) (lf 1062953975060201484) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906709733) (lf 8707691958588081111082) (lf 15906709733) (lf 15906709733)) (lf 3375433)) (node (node (lf 98967120789636) (lf 1004406082405629994) (lf 98967120789636) (lf 98967120789636)) (node (lf 8560262138234951729288) (lf 6494019607249497178132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091621) (lf 127555697705016) (lf 139104396091621) (lf 139104396091621)) (lf 13087408144)) (node (node (lf 1360147563826987022) (lf 720657313366704136) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 696403) (lf 104465417109552) (lf 696403) (lf 696403)) (lf 68727329169461) (lf 900799095143464976))))) (node (node (node (node (node (lf 1138821) (lf 8855337954478412857360) (lf 1138821) (lf 1138821)) (node (lf 401425) (lf 792721504474628104) (lf 401425) (lf 401425)) (node (lf 1744981) (lf 1098975076840013872) (lf 1744981) (lf 1744981)) (lf 136905641320661)) (node (node (lf 13624270987) (lf 1116991671687872552) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 801728703997820940) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728715) (lf 97867541135396) (lf 1728715) (lf 1728715)) (lf 139105067245805)) (node (node (lf 1243022085866012676) (lf 950356287794053132) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 106115691421881) (lf 8707800028486463782924) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676933) (lf 8707709972986590625834) (lf 15906676933) (lf 15906676933)) (lf 3391821)) (node (node (lf 1368103) (lf 1004403883784994864) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 93468420816916) (lf 15772278987) (lf 15772278987)) (node (lf 138554371817700) (lf 8707746011679214305340) (lf 138554371817700) (lf 138554371817700)) (lf 1144021517400522768))) (node (node (node (lf 4630585349) (lf 105565196386356) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446929) (lf 6936723444023752441864) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777875) (lf 1044938478381236284) (lf 1777875) (lf 1777875)) (lf 9298276040563618382004)) (node (node (lf 113809185431691) (lf 7379562419573154644020) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362543145) (lf 8560027917512914272268) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 8560226089090658467876) (lf 16980353237) (lf 16980353237)) (lf 210015244730478)) (node (node (lf 12416376981) (lf 950362884998135822) (lf 12416376981) (lf 12416376981)) (node (lf 1614019) (lf 1071944681774759950) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 134151828045866) (lf 16577781927) (lf 16577781927)) (lf 3424599)) (node (node (lf 31339370061861) (lf 116011228921912) (lf 31339370061861) (lf 31339370061861)) (node (lf 12322920481182758551566) (lf 8707709960891962720276) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1144046262788374734) (lf 16376119412) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 16107724912))) (node (node (node (lf 1006706695) (lf 139650862661696) (lf 1006706695) (lf 1006706695)) (node (lf 31339638579221) (lf 8560136001704948105224) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385289) (lf 16375873652) (lf 5973385289) (lf 5973385289)) (lf 13872496543863466164280)) (node (node (lf 44533509398537) (lf 9371873836529263165504) (lf 44533509398537) (lf 44533509398537)) (node (lf 12684976283) (lf 9002776796880513089548) (lf 12684976283) (lf 12684976283)) (node (lf 1013431976446263456) (lf 8560081975002093977638) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522833)) (node (node (lf 972878685320413320) (lf 129756533358700) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5302198343) (lf 1071961174449176590) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803301) (lf 12752126000) (lf 136905372803301) (lf 136905372803301)) (lf 3441009)) (node (node (lf 7315267627) (lf 1062965523690389572) (lf 7315267627) (lf 7315267627)) (node (lf 62127843434569) (lf 936838893184614436) (lf 62127843434569) (lf 62127843434569)) (lf 13577312604388730732592) (lf 1080969471201902627))) (node (node (node (lf 9740205152082650513412) (lf 136353669906516) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325524299797) (lf 8781289767206029213708) (lf 64325524299797) (lf 64325524299797)) (node (lf 1007709) (lf 8707628904894762926116) (lf 1007709) (lf 1007709)) (lf 17114833147)) (node (node (lf 114910844559501) (lf 9371954909019137376334) (lf 114910844559501) (lf 114910844559501)) (node (lf 8389140541) (lf 7231952416195958210572) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 6567833617236861780010) (lf 1990851) (lf 1990851)) (lf 3506487)) (node (node (lf 303139) (lf 1062965521542905892) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 1062937482922655764) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 9002839868166017318962) (lf 16040943787) (lf 16040943787)) (lf 3391869)) (node (node (lf 7315365901) (lf 6936606350433440595976) (lf 7315365901) (lf 7315365901)) (node (lf 132505178595529) (lf 828755800662409258) (lf 132505178595529) (lf 132505178595529)) (lf 7852679219) (lf 98965710602256)))) (node (node (node (node (lf 1138823) (lf 9298086833846011674640) (lf 1138823) (lf 1138823)) (node (lf 7583703081) (lf 1044923083607834632) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632852) (lf 104465551327282) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104933028069)) (node (node (lf 139277) (lf 1008911876090232872) (lf 139277) (lf 139277)) (node (lf 9002857885867424759972) (lf 1044923083876270092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1663131) (lf 8707691955289546227748) (lf 1663131) (lf 1663131)) (lf 139104664527037)) (node (node (lf 1243039680132456452) (lf 950362884863918092) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 106115691389089) (lf 9003074034455920082956) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369543845) (lf 12752076842) (lf 15369543845) (lf 15369543845)) (lf 3359055)) (node (node (lf 126455045701766) (lf 950373882396278832) (lf 126455045701766) (lf 126455045701766)) (node (lf 7315529797) (lf 8707655917696434176020) (lf 7315529797) (lf 7315529797)) (node (lf 8523751535) (lf 8781587031169715273788) (lf 8523751535) (lf 8523751535)) (lf 13087703092))) (node (node (node (lf 4630683653) (lf 123157382692916) (lf 4630683653) (lf 4630683653)) (node (lf 16107577488) (lf 7674611221371986198536) (lf 16107577488) (lf 16107577488)) (node (lf 1777815) (lf 1556640) (lf 1777815) (lf 1777815)) (lf 2023543)) (node (node (lf 113259362508934) (lf 9150485879449511854132) (lf 113259362508934) (lf 113259362508934)) (node (lf 66524279119913) (lf 6494001588452941152268) (lf 66524279119913) (lf 66524279119913)) (node (lf 2089183) (lf 127554355527716) (lf 2089183) (lf 2089183)) (lf 1148555359906676926)) (node (node (lf 10805747849) (lf 1062965520469164052) (lf 10805747849) (lf 10805747849)) (node (lf 5704851525) (lf 90169483231246) (lf 5704851525) (lf 5704851525)) (node (lf 66528037642313) (lf 97868346441776) (lf 66528037642313) (lf 66528037642313)) (lf 3375457)) (node (node (lf 57728185999397) (lf 14966784056) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967751) (lf 8707800032884510294036) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 129755526299716) (lf 62129856946281) (lf 62129856946281)) (lf 16913031292))) (node (node (node (lf 9597689991) (lf 131954818023496) (lf 9597689991) (lf 9597689991)) (node (lf 64325524299827) (lf 107761266884616) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901705) (lf 6936723459416915230756) (lf 8120901705) (lf 8120901705)) (lf 136905775554793)) (node (node (lf 88520417992845) (lf 8855446067257749012544) (lf 88520417992845) (lf 88520417992845)) (node (lf 16845889707) (lf 6936768482219049484300) (lf 16845889707) (lf 16845889707)) (node (lf 1892581) (lf 8560118003799113007142) (lf 1892581) (lf 1892581)) (lf 3326229)) (node (node (lf 1269907) (lf 950352990869733412) (lf 1269907) (lf 1269907)) (node (lf 13490512007) (lf 8707800029585975410702) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579048063176) (lf 107763951239216) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277173)) (node (node (lf 4093992973) (lf 1062977069569114216) (lf 4093992973) (lf 4093992973)) (node (lf 62127843434513) (lf 11007164452) (lf 62127843434513) (lf 62127843434513)) (lf 132507192074449) (lf 1144021520621748288))) (node (node (node (lf 110510650499207) (lf 136354475212896) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716973740181) (lf 6272559594774731063308) (lf 101716973740181) (lf 101716973740181)) (node (lf 679963) (lf 6789194542823244169252) (lf 679963) (lf 679963)) (lf 17114816755)) (node (node (lf 6493974569610265067656) (lf 9372026976508780085344) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091061) (lf 101164465455116) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 7231916403891613597738) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 1351843) (lf 14966620196) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 6493992585651732906004) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 12752142386) (lf 1941613) (lf 1941613)) (lf 3383707)) (node (node (lf 3288653839) (lf 5460875831733246869512) (lf 3288653839) (lf 3288653839)) (node (lf 132505178595473) (lf 1044928582776586282) (lf 132505178595473) (lf 132505178595473)) (lf 9224480056519836713138) (lf 116557896908816)))) (node (node (node (node (lf 1204363) (lf 13422362664) (lf 1204363) (lf 1204363)) (node (lf 4362477609) (lf 6125057697579801018376) (lf 4362477609) (lf 4362477609)) (node (lf 8117540287063797563540) (lf 846777895753318456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641205941)) (node (node (lf 9664831626) (lf 1144019866924613672) (lf 9664831626) (lf 9664831626)) (node (lf 3825623079) (lf 10738565132) (lf 3825623079) (lf 3825623079)) (node (lf 6510321749) (lf 8560136017098110894116) (lf 6510321749) (lf 6510321749)) (lf 1139548161054703804)) (node (node (lf 14295408773) (lf 950367282910494732) (lf 14295408773) (lf 14295408773)) (node (lf 106115557105825) (lf 720657313769357326) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274535) (lf 107763548586026) (lf 7047274535) (lf 7047274535)) (lf 3490127)) (node (node (lf 22542605918217) (lf 1098994319367241776) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285802479684) (lf 6936777493816350752788) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 132507192090831) (lf 9003074060844199149628) (lf 132507192090831) (lf 132507192090831)) (lf 13423370312))) (node (node (node (lf 13221568645) (lf 139650057355316) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 6936768480020026228744) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 1071971071261786192) (lf 1827015) (lf 1827015)) (lf 16712130803)) (node (node (lf 26939175854093) (lf 9298239976024551850036) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622837) (lf 6494019602851450667020) (lf 16711622837) (lf 16711622837)) (node (lf 193520556802136) (lf 134151425392676) (lf 193520556802136) (lf 193520556802136)) (lf 3285391)) (node (node (lf 14563942537) (lf 116010289201200) (lf 14563942537) (lf 14563942537)) (node (lf 117111478853765) (lf 7674611224670521081870) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487820872) (lf 9002839867066505691184) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490145)) (node (node (lf 57727649128457) (lf 1062965523153518652) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 747687708834709540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856716849) (lf 9003074071839315427408) (lf 62129856716849) (lf 62129856716849)) (lf 105564055535656))) (node (node (node (lf 11208351879) (lf 116562057658446) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286629) (lf 129751499767816) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777877) (lf 91270471270436) (lf 1777877) (lf 1777877)) (lf 1121531563521933528)) (node (node (lf 97317584773263) (lf 9372026958916594040896) (lf 97317584773263) (lf 97317584773263)) (node (lf 1126004373065187498) (lf 8560081960708442816524) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876131) (lf 882809991709884454) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 19193348110) (lf 950362886474530852) (lf 19193348110) (lf 19193348110)) (node (lf 1646665) (lf 130851414065166) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465800) (lf 8707908134668730171440) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3424633)) (node (node (lf 3288637453) (lf 15839420524) (lf 3288637453) (lf 3288637453)) (node (lf 7584096337) (lf 936839992696242214) (lf 7584096337) (lf 7584096337)) (lf 132507057856689) (lf 1135023667417153620))) (node (node (node (lf 900799099506311300) (lf 138554572243056) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702322573477) (lf 6936642381429482881036) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696388744587329562) (lf 8560081973902582349860) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 950362884595482632) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17047224511) (lf 8707709956493916209164) (lf 17047224511) (lf 17047224511)) (node (lf 7315693637) (lf 96768432144426) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 1351717) (lf 1062965521677123622) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 8707601874500905631764) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 9002857885863061717048) (lf 8389501029) (lf 8389501029)) (lf 3506559)) (node (node (lf 7449436199) (lf 6567680476157833232392) (lf 7449436199) (lf 7449436199)) (node (lf 132506252353681) (lf 11409817642) (lf 132506252353681) (lf 132506252353681)) (lf 68727597867061) (lf 138548129792016)))) (node (node (node (node (lf 1597587) (lf 16107044904) (lf 1597587) (lf 1597587)) (node (lf 7583834161) (lf 8560027915313891016712) (lf 7583834161) (lf 7583834161)) (node (lf 729159) (lf 1098979474886524984) (lf 729159) (lf 729159)) (lf 139104664330421)) (node (node (lf 139279) (lf 1117009263874179112) (lf 139279) (lf 139279)) (node (lf 1515577) (lf 6789140486433576091660) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 1044939578161299492) (lf 8389369941) (lf 8389369941)) (lf 1139544861982818492)) (node (node (lf 1237139) (lf 1098994316951322636) (lf 1237139) (lf 1237139)) (node (lf 869299194305052832) (lf 792721504877281294) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638257831) (lf 8707908131370195288106) (lf 15638257831) (lf 15638257831)) (lf 3473749)) (node (node (lf 57727649128487) (lf 1062965522482430002) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 6936804515414115024916) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 13154893892) (lf 140203773452495) (lf 140203773452495)) (lf 14228676692))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (node (lf 1089970077883973778) (lf 8707655911099364409352) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1630359) (lf 15570567272) (lf 1630359) (lf 1630359)) (lf 17114783975)) (node (node (lf 44533509398543) (lf 9298059838636526469184) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819341483) (lf 855777397084340236) (lf 12819341483) (lf 12819341483)) (node (lf 1013431976714764496) (lf 6789194543922755797030) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293449)) (node (node (lf 972865490509791368) (lf 122607895838776) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1026930679425286276) (lf 101164599672846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205353373736) (lf 8707709976285125509168) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309929)) (node (node (lf 128654337392778) (lf 14966816828) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465225) (lf 828752502127525924) (lf 5436465225) (lf 5436465225)) (node (lf 13577312605488510992464) (lf 130857453863016) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1135014320561684532))) (node (node (node (lf 7305658333200028598407) (lf 138552290541646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864357) (lf 6493893502061884063756) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711885001) (lf 6936741473815424745508) (lf 16711885001) (lf 16711885001)) (lf 1121531562716496056)) (node (node (lf 97316510998665) (lf 8265096221399022469198) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126004372394033306) (lf 6789203536828359393292) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1892515) (lf 127554489745446) (lf 1892515) (lf 1892515)) (lf 3457327)) (node (node (lf 15100813457) (lf 950367284521107492) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874249) (lf 792721505279934484) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 130853695766576) (lf 15906726091) (lf 15906726091)) (lf 3539321)) (node (node (lf 7315267597) (lf 5239505895649074839560) (lf 7315267597) (lf 7315267597)) (node (lf 53331750363153) (lf 1098969579281874982) (lf 53331750363153) (lf 53331750363153)) (lf 1085498367919587504) (lf 1144046259834699888))) (node (node (node (lf 11476770955) (lf 139654889193596) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 738678309214519308) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 6789203550022498926628) (lf 2056413) (lf 2056413)) (lf 14020088513050675347516)) (node (node (lf 3422724115) (lf 122606285062156) (lf 3422724115) (lf 3422724115)) (node (lf 175926223011896) (lf 12751831052) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443580645) (lf 101166478721066) (lf 16443580645) (lf 16443580645)) (lf 3408201)) (node (node (lf 125356406513826) (lf 1062965521945559082) (lf 125356406513826) (lf 125356406513826)) (node (lf 8560262142083443769480) (lf 6789167512429386874900) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1135039063399416036) (lf 9003074058645175894072) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 810737552788455440)) (node (node (lf 1360147563826954254) (lf 81372987424776) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 1745107) (lf 882802294725836848) (lf 1745107) (lf 1745107)) (lf 112434528969722038816768052) (lf 1008885487810969616))))))
set_option maxRecDepth 524288 in
private def p26672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc03d8099007a00e4792c3791e4710fc09f4f13972604c469c47218c961634789875a8def1ce439046c78dee1b1a387c76f0e1d3c8633682ef0c261a6278fc6311e3d37c60b98df09e3f163c2e286a91cda1d1278ec6391cfa3c6e32b8e951c753aae1ff8eaa9e33108414e4f178e763c5637a83049e2717143a4c74b0e9138ce2178e329e2318ec2a086569e1f0cd420a4f0d856e184c34b8f0d0cb53aae3088eaa9987062466146e3853a1b8c3b786eb060510661ff84a7083116a666381b90b513c362be857b1d393c2e0c4829c9e130f9c6e94f078eea1b7e3a586de9dfb0ffc20c47679dfa1d9a782ce530dd93c0e77486489e03182c2764e31889a02042fd8e309d7f126c3318ebe9dff11d43524efd8ed21d5277dcdcd02a93be622b81409d9712bc7654ef788fe120416c4ef587fa17d42074ef382aa3bc671583029ddf12ac22e84c29ddb38a41804eeb80ea376275ec4ab1d793ba629e87549dcf01cc03680209dcb08a41914ee38bf61922770c6311c913b7e1fe832f08153b7601880949db71dbc3714ed99cda1d4a391c76f0e46109276bc63d0c7e13b276ac4751cc13b4e25583f108b212fa768c24b177d1bd637b86f49d9f08441814ecd8eea1c563a587149d97199c3564ec98c3e129c34c4ec7894a1cda762c2b302793b0e2fb86489d830bc415983229d7f1a9473784b69d7b0fdc26244198232106275dc44f0a5e192a259c44b07ba12ca75cc51f0aa53ade03e80209d6b0fbc1dc4eb38a8e3ac4276473785da1cda758c57b0cd61a52757c50302fd3a6e74d81549d5b0f8c25c4eab894e1062754ce370601383e1ff8e0e8db31bdc36c4ea7982e30ac12f8bc09d4b01d42a94ea384ca321a750c2991d3f1d643724e9d8c7618dc2764e9b85ae3982716ce2d02a93a663b487670d051cde33686988da31bac379876f0e721b4439b815508d212da72ece5d1cc138a6714876c9cef39dc3684e978ce219bc2764e95880619bc2f74e9387fe1062748c49b0dd61cbc3b28301097216ec3414e8f87fe1052746c7390e6d3a2e1a380a5070a0eaa744c55b0b923872743c4a50d313a1610883009c77151c71d41918a3213f40c84e83813e0562740c6090c2e13b273fc213060539f631c84af0c0a183c33386ab1cf716542cc84ec9ceb39d40404e7988c6050273bc76f0e5d39d6397876f0da20552739c08105fe1cdc39c86f29ce3117c2a6865e9c8b391438e4e6f8e5e39b63b7876c9cd715342f24e698cc602043978e678ede1db47304e658cc63982731c72f0101398631a86a49cbf1a9472ec76d0ede1bac17f4e5b8b1e1a9a726c49b1c4a39243b384211c99396631a8e489c7f12ac71f4e5784260c0272ac34b06fd394e3b4876686c70d8c728c71d0dff1da437f4e4f8e3a39363b48731096d392e1fe8445081e14fc0404e498cc638943528e478ece39163b487709c8719cc31c8e41895e0bd43564e3f88b638d271ec5190d551c5e38b87669c7718e4257854109da19c42ca86aa9c73181430784ec9c6f1bcc0aa86d78e721b5a71ac4a5098538ce220865a9c631924717c7370e721d72716c2ff1c571b44714c76f0dd5389e25786390d59389633186808b1312ac2c4452980fe379a293c5290a4e110a711c5670b4501760b8852900b9388601c80989c3f13f42a84e1d89fa160a70dc0d10121386634785050b0d026e1148097812e001c04d4deb8a4a159c6f54e178882050a70ac4630c721972709c50b0c4912f6215842d0979384628c85a29c1f128c20c4e0d810a06fa345c03901321a2c1794e0b80fa026237dc72d0df5382634782f29c0f0c341194333864a10241994e058b5a1542330c4ff0aa506462e4855280bb01740c844138082104a32cc659085a19823a8c151029e0082359c6b300051ae628485808d171a4c345807c830b05bc01f828503091a7e300810d821a1ae43a846978d2e11fc34f4343864e0d0a701c5190aa5380628c85508e9f1be435bc7430e9d042e07f86f90d6e1b2c0854dff82de00ec0be4dfd80ae063a6fdc16f0086143c0c14df98aba157c2494df782de14342f48185001208fa6fac16f1be6060426784d11bd537ce0028007031e13640df4df18ac206fa370c6b70dc137be19380430a1e0cfa366c3270086143c1a046b98d721b326f6c5610b0537ae0c7800f037d37a60b780430a1e06026f3c567037d16262518451098116162c284d10b1137963b786d0815f141c34a40ad815a003c0574de38bd209dc3144de186061d5c3ac86ee897b12ac25e86ab091a0eca381c74b0e051566255845907e613022abc559099e155a50fc19f0326287a6efc4ab08b6130a6e9c4ad1ba505ae0b4816702d631221b8c07f01210d961b88365088524562b385a49227244c48a84428ad315a40df4ddd85ba0e0633b867509d90dee1c0842b06f5104e19384130a160d0a2b1c5650ac6124a6edc4610285376623081448a7f1cc429ec7690e39132629f84c90a791c5e3b487308d771aec38b4dd788b212ac1f28dd108fa12fa6eac4ab07ca374e1a583b89ba30d2c25583e50769373e33986ae8b53288c51a81a31479169e2d484d90b4d373635282d78dae1ce43bb41478ad6124a09ec147085e04f216ac2d709220b52040c445092e12da03ec07d0102124a6e5c4e509a200fc0c24dc9820208fa6e3c0390125) (ReplayFast.packedGroup 6 0x41667ed872ea0af175c32c5055806e0d0a065c0630195414e24b84b4a0a3166c1d9504f842a027c0654ebf8c6a3afa826c5191d2d412e28c84ff09d941262b5808b037d3b563b98ed4a08f156c2764f679cda3d9a800c0a120020e9a822c0a102a5410e0d48d38a083353c2048b92a07f167c2ce84eca07b3a4c7478695022e287a81dc44f0c6240e61c283470b1a0e8c3898715084a1dd423686a2a06f0d542215035865e36ba819c0a11f893ba60bd8ee90c8940c638c86d902ad40be35a875ca05b1294790502b89b61892814c32f1606409e285833aa04b3a3425b5023824201da810c57d067d407e1a583b29ebb0a947ae501d88e20e6a80dce8d09713dde2be8f76a03310b4220813ea02f00f419e4fb988820502727c497088a0f441978fb88817393c2054c1d8c86307280ac5351e55404e05183a4a02318e432f4f658c723d92807ce7709694036333900b8c721aaa206c32f08194026215843f028518b61a3862ca00f143c1a1500588820512801c7150e69400623981529fff0d2c1fc4ffd865a10327fdc55b0b05392e2288e4a9ff311641f884c69fef1c543ba86a89feb14642d24363865e12741b1840c9fe73c0c2054ff1807a0cfa7f7c5ed1b913fb61d18ecd0d453fae33686949fd319cc3564fe78d56162c0ac83a71fcb1c5436a4fe38cc63f427f0c66d09253e4e7c9837c9fbf129425f4fdd88e21a8a7edcde51cda3b5676a81549fb30e1c2cb83b29faf198c31886a29fab0b4c2494dcd813e37340ac427187fa0dfc1bd8345065a09c429e817a9ca339440bd4fd3810a379a7c4c6d30e263e227e8cfc11cc13f3e31886a49f9b164c3544fcb86960ed27e4cf111ea61a6229fc32f0a7d3f1e3188ebe9f8b0d1c1d24fc3806e0cf27e0c7771f7f1b5c0ac4fbd88b612fa29fc4970bea020429f817a9f770cbc20683970e121c7a7dcc40d0a7a1cc425a46bb8d761d3237fc3610dfe0e5a7dbc6311f6b198c3524fb38ae2170a7d8c52d0cb93ebe774817a9f5b1294262462d8b220ea2313c62d09a6189a7d5c45b098d3ea624b85f5096a14fc2054fa78a4a063a2b1c5630b493e962b786969f47140419f4fa180fe02627cecf9d0c893e7e2518451097d1b262b885be8d671acc3644f9d88460d827cdc59b1f33199c3554f799ef21aaa7cbc38507453e5638783a282373a3c749811b067d3e4e21e865e9f23010419f4f758b1e1aa27b9c58d0745396e7368e5a9ecf198c72d4f618a020cea75ac34b06ed392e25184c29be71cbc73687589bd700dc50fc507067d1dbe0198037082d1da602984428ec70f5c61c4761807e106a3acc6350d451d5e1e185710e970e5c1d1870f0e091d0e22b8f72866b0ffc19a474188c63d9a085c24902151cf62308f608e73125c725472d84ce3dd2395c4ad1d691ca60b98dea8e4f067450f440f82e637ca11cc16d0471102e1fe840e82f70ff4205416782ce05ea35ac7390d691b1639c86c48db71d8c36d47098e961c22212c75908491c963ac875688ef1da423b47078ed21c1a36ec76f0db91ba637487408d7f1cb435f46cb8e861b2a359c7610d65133639e84cc88ef1cac23b44258e4e109235ac729084909c6392842480071ad4001410384e217a4081823e9e1f129c7874e3d895e38f271ac4af1c6938360b98e0c9bfb05c46fe452982e614a26f1c50d1bc537de13b8df68ad305cc2b44dcf895e373a0c1c16f03050cee193833a86830c9c1a045ef880617ba0bfc16f02fd06060b7818082fb05bc0be44c589561312261c4ab0985130625584c0897f12ac25f418f82e2063a0c6c1710319062e0b8818a883b0ffc20e441787fe105a20dc3ff08350e2e195838a867b0c9c19e433f864e0cfa1dac4ad0769131e25584c686ab0ca41aa41bf82e606fa1dbc4ad076d0ece25683b2877312b41dc43bb895a0eea355c4af0d551abe25786ae847f05d411f4dc982ea3722356c4af0d591ac625786b09f1f199c7134e958c7a3a527c6c11f027d3ace32d86591e2218dc7594f8b87ae15c46dc4f8982a611cc1d24f8786960fa41bf4f858b0a3e0e2b88c429f0315c47bfc385072d3df622f8f7b8a9a195a76cced90c913c3e1ff861b1e1d38f631f8e3c9ef3186c3058e7a9eef15ec76b4f7584c209a46444f73828205140898ee686d70dac2214f718812265a7b7c4ab08be0fc4263470b8e721c2a37bc6f70ed51bfe37f87069edb111c38e4f6b8a06154a38ec4b70e621da438e8ede9ed3062466a4f678c720adc7b2c65b0cbe182471d4f638a623caa7b0c3f500ea04fc7afc43f06fd3d7631986489eb71d543224eaf82de3aba7acc6130cb53d5e71482fc9eab1bac1804f538cd619a427647018eb21c02798cf310cb13d462768e390c6e195a7a6c57d1e993d3e17086989e9b15ec2764f4b894a3b4a3b6c76f0eda1a927a4c4ab1c693d1e717864a9e8b184c37ec2b70cb1106622b8418882b1c3c37e440d87fa103219ac415066a160a7a1ce3705f53d062c58dd28dcb1d643728f0a9e7f171c3a3c7570eb21d1a79ec15f0ab13aae22a8eaa9e770a9c11283029e6b3cd432b4f398c72196a79bc32f06c13cd62e482bd0d2d3cb61478f2d05213cce15383028833187c20c4de782e6379a798c5c90d2d3cbe0dc8a209e5b00fc0c04f2b8c660aac3254f29857604f2793c44d096d03de230807501f2)) (q (ReplayFast.packedGroup 6 0x327c0dc8a1ca2ab158470651538b261a9a8a8c5e9047d453e12e824718d9236e1e083d111b545362ad857ea297115425386111d1d0dce19783d31b510d061b98501006e0d028a4c0750e7a04fc2a4843f06860de28a3c4fd0a0a195a86cc44b21b1451622584baa2870f2c2c683a39fee1a8c2108423096a400c1d14ff78eea1ddc38a8e8d0746107c25a4f738b1a3dcc31a8ff6a283115c0398117027d44fe22583dd20d944f65678c7103ca34fa89dc0370a020dcc19f51398ac214242c1512f8076026287bc7a70a5e1e5a30ec66705da43dc30e801b09c644e4897869aa27343dc30e913909aa138c2c15139a1ee187400684e30036135417686670d5e17340df80990302424a89bc5cd0b0544d63a48734a25b129c1a151298016006404c50f782e60bb40ba82d49a0b141c28586969447213c2988816910b207c2978816910322142978880942f288c0d5819f036e285a511d0f703620664511461d8cce0bb489484d1225a0c6c30e869905663412765cecb226a350a87bd0f7143144d663e81e115b942ee63d81e115b53b2e7658c9d03ae2bea765c1d503b62ab230ec66705da1344282861d0d3634161768ecb0c7a199c85d4c6598ca341464b81c11a79319689a81c303aa319289acc77039233c2553caa7192e2bd40eb8d3c954f44d456b81d5154d44d60f081db18ed44be0df90d2a25b44a426882ed1d9618fc21e86670d5e44bc7bb85050d3211f489a912d012d44d6176912f0a0a13442849135221f443c6358ac903c2342a887d10f039e0724556510fa21e3272681cd03192a072c5794d03839e07245524ac39a062b0c0f08c62a26b199c176869908fa3b2c31f843d0d5e38340df85a500fe0ed411780ed185a44ce54b913183c22f3a897c4d105da3b2c31e86670d361a5c30e90baa25b44842d2512985da3b2c33386af22523b5a883d12d220e2af40e68aa0a20f074c883512d95ee32640e58d06a25744ac0e781e118cd44ae56281c9155144a62ad856721a61a6a893d0d30d31449608e8142a247142434b512181a2039c1da511f9a420724657511d8332067c638511b8b92387a041c0830151446600d800d0131445e77b869aa22b00d4889c50903014446363873a9e8f0aac7a3510f95f6072c685510d82c23d22885c50d02fd442654181c914fd441e0f28c5ea20b01f46e3461b9a5e34e41248247048a35845c9908318f902be253861b015e3a3a658cc691962071c63d5103955632c40ef8c7aa203094c5da50ff98fa2ab40ef8cb2a1fb310c0e98bf6a1f709145e750f99a1e351c0e081c7038a328c6d290c515fd421e843864aa1ef06946254f47889a14c47a384b6a1eb0a8c0c48bd2983330641228bc299f334bc64381d91ae5316e62d8cf91a5607046414cf9838e07346364ce7802e047262dccf919ce076462d4b95972a43d4642826116e143d612f825d17352e566b38b9504d231fa879d0f3153a070456550f3839607146364ab99572339c0eb8c5aa1e314240bf50ef80720472876c5251bf943ae253857d0c361a52874c3a708ca12d2873c49907ae12d2872c499096d438e01f841ca1c300fc0218416a1bf137427185a4a1bb13442d250db814a056283dc633089a41ec7bcd059096d0a6e34d8f790d3105b66aa80e515b905a60b4816d0535436624d84b4a1af05d40b982d488d71b5438a86d301420d1c212846b074943562828624a1a711fc24082daa1a31c14867c70f216943361c48020a197114c1bf50c9837e159c2b085e0a18f00e401e84169fdb164c1a383851fd93de63338f771ef13fbe16d8fef05a9431601d908aa03b19f4047901c9c8319cc720442f885e10fc1be50c383b23182860c4e10c51102e24b840aa17f093c14c50bd87ea03e23b3c6490ece1a1285dc4811dee0b6c11f8017037d42e629c8065216f1afc39f50b5870a0e9a859c23f05b142c633682d8a15f053c11f50ad8bda08fa7b9c3d3070a0d1c7b950ab87da1312471c59111c540be817864aa15311641f9837ea14f17d478150a588b20fcc26350a38a5e30fa781cf0302f542862708582a13f1b5c373509d8c4e311a84dcadb039633d284cc5790d05424e849909b213233ac0f08ab6a13707040eb81d5157942660e481cb159d424e8498c711536073c62c5093a1262a640ed8c5ea12f07040ec81d51a0d42560e481cd1a7d424e0e281c3154142460e081d7158d423e26d8628a11b350456d81cf19e9420e01f90818a1a060a78fc52f1e3d39be23384b68a3b39bc25a451b8a3a146c221506589fe419283cc1c903aa33da751d07921023a8c6b65081849e094c64e5079996e41e46ce507da0fa420a836d06d096941f683e824f2101422e2848182a10730ac8418c129db3276433d89dc8def1bdc71246a58cc63b6435250898c92421e71784b48ad30b642b482d4a10b001c0df508384962f32840c265177941f683e8c0ca0ff0fac262507d84a62f0283dc46908ce3bea83cc24b1ae93fce22485f5093e3fca750c6351d421dca83bca5b13e2030458f50758da20bfa839c61d0d2d41c61978b02a0df0bd46e7859b015a027c5a5506d8eda1cba835c5f50c9141a622f854d06ed3e962f88fa49eeb18d47ba4fbb888e3eea833ce530d01419627e86968d73158435c50638bb212fa830c47d097d417e82b8696a0bb01fc0df505b8102) (ReplayFast.packedGroup 6 0x3dd2850c4d321410e760ea8cb287330e64232839ca39f0bd48e784c29f4716b4298888086db0db47d1426f820209bc11f4ef588923bd28fdc5070abe15fa8fcc4d90afd47de33d8dbca3eb13442708624a34b198c8d251f38ae231028f8c4d109c2188a8f7c50d230147b6285803d0685479e8f391dca34b46947db51eb8852124a8e6c5e9239947a628285070839479e26984e10afd47961c28fe69fef0e141e085931fee1aa28f1c229064147861f783b6a3bf379474151dd8a0a188a76ac6d31da9476e6858cf703aa31aa8ecc6670d353ebe29a849d065e3eba6e7c2f51b9d475e7368e648e3b113424c85fb0e3947566c88d1d03a236e28e9c59b0cce1aac7bb869aa3a315e4047839a9fff0df47ff837aa39f10b47f444778696029a1c6ce530a7a128422485f502f60e3423b51cd8a1a18928e5c3b707760d2c1fd48b18bea17dc458438d871a19f280ece530e0e12842bc901ca1831344860480787a2201a8e4c52d06fd0cd622983348de31d2437851c785ca0bfc71686ed08ea3c1672982e50bee1a0233fc2fd1e0a19fa35dc3db0b22471435d8e34a38b164485a51c39e0a0c028e0c005000e02a279fc45907ca3952778c09f1de205620a9c3850142054c7f283a49cbf3cfc3254db79c5a11d472f4baf9b6e2ebc2048da88edb18c41818ef30dd611d43b6474d8bee15c433f470b8e161d32781c2a51e0546fe63c909519e5288e2ba85c2910b288c29a88849f1b115c0898f8c9f730efc1e888589f5f11247d74f959c3e13f48b84cb199623e540ec81c11a453e566ad81cd19e929c656d840914e134567ca81df038a34527cacd4d03a633ba791c4d109b21552771c42d1f712e3669d8d4108122e32728c42b1e4520261bf83790e4314041a146e1809e00c403b464d88923b8a2fcc3db07ae0f0c404447787fa127423b45f38f3a1e7c01044cd8b5a14bc51142398b1a08e42e2841f1f2a1d1211cc6310e4101ae728836080d317e42f982390dc21332000c069000201aa323c64708421932724c631094217dc1728e48a37b18c42c68ecd8d523b3485a4faf9f5e1932781c44f093a0cbc2fd8f029f970fa47e551bb88b20f9426051b989420cbc85351b78b1a0f0c2e151b5893a10327a3c6331e8d14fe225853e86c7111c1b148db87ae236a525c261149542560e09094a34f12bc8d351b385e21efa88dc519223544be03f912ea36300d40be51af88b63ce2342c4510d09443622e910ca1070a2c84151ad894a3ef2787c4531e1d46ae1778ec8a19b0ee41db8353219946a625983dd0e6a1d242e346af82c2392a1b3c63f0c7a3a5c73d86ae80a7014c1b383548e970e143a54757870a12843ab51a788020ca4231863908851efe30986968f77469c3dd85f50f7d469e2fd85f70fad46963b88e530cf9468e22884a31d1d467619584e3065213741f6919ca3430c9c19484dd09aa11641f9855106ed467e19384e709aa115c20b8e8f023218928cec5a30765466e5ca8ba3048a2de28c9c43b028945962d183ba8923124434d47df8b22164c3ef4a1787ea464a393ca1722ca1c9c62a81a91451340e230837c885f10bc6ec4ac39a062b0a8ccc177220e078c89542cd859a124a67ecd3519fa07646744d358382073469a51978cda1a6a8cac457082d464e193832900ea11841bc517587de45ba8a4c461229145be195832920a1459650b8a3d18ee065c6635069864e0ca4834505988aa105a73cc2b91cf13f365b0825316b13ea63098463056e3ce2053c0a707120ed275ad14d0afe15743554e3587b63eca4e9c3e71d691a1625184168cff19fc23386849373117471a4995889a3ea24c5c15d012d25f682c84b892f71b643bc8fcc92cb00f44acc507068511e648d8479121225644c589550392078c4bd918d1329256648d8479121225944ac81c303ba25448c6896892cb246c23c890903aa07044dc918d12f9120e4b789bf03aa266a23cc47904da459223cd15f123611e40c0803f006a45d223cc48308f2142428685030d3225944e98894938b001400380b092372714257894b06220bda488d16f1222240c0f1891aa32306fc16e518f82ea05cc16e518d80fe37c28c5c5ef09d9462626c81bea30f1b4418149b99372262c0ec8958a22700ec8895185888a3de28c1c503230300ec0c0517f9e2e0202489c91312b9270e02880f0922710dc21c843b0852270c48949839306072c491517d930e077c4d6517981ae02b2484d179121224440ea8902a2f345e44aa81db12b145ee00781bea2f3075c0f0898aa2bf0be48af49d983ca27624e9c9d3133545de2819172a2eb10ec2148142a2e700d40c0516fa2de07940f089b8a2e313642c1516f92b2079c4b449c383ca270a11ac5d70469450e1c286632285274e4d781b513a545b63fa916b8ff241ec3f8515fa2be27128b4c525031908ee11d85ee9db3147c0c6405780ae062a4c8c051031d25d6028818a92e3014428f818e92cb3b644df494d92e225944a681ab12e925960cf819312c925c64aa8991033225c28b3c2b51eb10e8e331849b070a0f041d15165890a120c25782f705b1458e05980aca2c316d42898538a2bf12bc17b515d8b5a45328adc499070a12d420f83a4a2b3197c32d85411d01414e2229052a2af223c1e0888a993f118c32f4a4b84b2097464d4a1d943a06bc0d68a4a943b))) (q (q (ReplayFast.packedGroup 6 0x221442482b104710a0e141927481e328545e7819717c1021e010875100fa124c04380f085070a741388ef5055211843208283105e12bc40e82bb127a016c87a4283855219b420c82ef10c60a0c224886d0552207490e8de0853b1cf414e907b249e20da444c44d1d790a761388419089a41ec368829d11111cf61548c2104e23bd4792873d0c820aea39ec2a90cda0bbc141844d230e082c109881e8507118403a83f518420a0c08a90191ca21cf435583790ba200f485e428387ea118403a914910120a0c21e8e5f247e1a5a792cf2504e10116230811700893c9620c86410552422277ad25d10993af637586f3114b39b474688a49cbf0fd407b48bb894a3af2446c44d21c92226040886a868734141a1430585c60c1229fc6330a7e4052138c00304e221123a6c58d0b4e311229fc75305561d32138c53f000642a444685f5089209c444487030c66491c8dc42718bea128403a83f308920ff422e863304e23f3c2968ef4911322348548f25000622f42b888bd0bea19042ab88890a6230f48f38c3a911b42a47928003119246ec45d888d0a5e15c431982ab041e397a722ce451dd546ee852853e8e9b3b6c78542af8e9a0aba8afc8410a6220523a6c7551ca61d32854d2730a7d3f3e03a86490c8a0a7c2968eeb087e42a2792ce4b0a7f14fc7924ef59dd21d4c1968723068a0de229fcfcf000620f429f85f500ea18cc77a90a785562052844c2bb184140be28385051d1d3f3e0018f25089a126c93087330e4a3f3c7f9c8411e8e20527e7c44d1f9e209c2fb8f5c9f9f046440a8f2b202a14b439e88389f5f1c3c8e24f25800620fa29fc83d0a7e20e21a4c3490eb93bd6230849b089a3fcc8539089020a0cb41de8f249c8b10fc40446658ee61c94322440d9f6e391477a43499d1a49a2034c49d08920ff431985351f5e405481787530eaa0d2476d8e6d0a7a0a647e7840d0cca01a2835c44920d542762fa87029cbf113c72f5015889e4052737c869065e214a452ce6f1f9d000e15480028dc7084c10588a480071b8c001845d0c6648643fb925910ee084c18186eb0dde3794387872502b2471475d809d10be214c8dd847d1ba11b8e84e800305521b8a84ec2a9089a000c368830302d3082c4114003a4b605a484e82410006218c0b4925b08ae0ffc8af881d24ef016c0c48be0a4eb0bdc617527388ba4962938c6f5060105a684e824124e2000e2fa849f08920ff431982a92442429c7f98753064a00bc6f28edb0e4605540ac81690005085e10b821d043e2002938c45d1c960aa4938925924321fba938c45d24e20ef4263527190ca15c4154881b044a14c418186f10b8d3a6625085711d3149be0568b28860b087c182524b865e492c7454337a18e024a022c3370ede431c8708044a4db05342cd83eb08fa11fc1d9926b887a1aaa934c44d24c13bd624f8ef4a4c3126c25b5089889a422278ac2131de51d7e78a875ea4bf11a471643af875e110a709c4171c263a4a84ed261213a20bc92f925b8942113492d429d8e5e3b6c6f2829ca13b392c84e526789421a0c2388396a4cb0fd42f25263981228540d48bcea4c3497c8e3c2ad238d497e41a925f249f126422684b70e5e3b6c3998725055a1134319924ea4bf42747258870a4bb113424c925b896e1cbc39d8de51db61bd414ec2a90539488e1569222a4b30fdc263470387a61c0a92bc20b0ed9427684e882d24ae190431385f7188d495e84e8868a4ab15c4436509da4aa17d4320909ca4ab1904929c627188e17ec41a429d8c660a72927c299249e48be22682a920e90abe157922ea4a340ec461524f849e192211cc385044a08e2926c3472065229e45382af1111492e8f0924280d303fc0345249865e490a923c2ab112149161a3902e8e071274197852f0e05490e224849d02f5490617b8d7aa06702841c29032a47f17343554de18a623784795523d8a0e0cea381c44f0e0548ee3198766a4730d2c1f48808a13312841739098a46f35bc5d68251194548d61f58f9e9dd311247744f3787a63cda386c3db011e1c341cd523388b20f9425f42d785ae3f3a819c1591fca40ca918c2e11b6d3e7610282fc8e0705ec38f853d0e061d547ce522f8a62191a916cde10c9115ae2b5838a9de308441548ef0a45717d48d25033878a0e92707c3d5070a40ca475c4cf0b4922de2288e0e916323ac45888b6a45311641a583e506f11c3606486c70e19489e1188d5ca44b023c58852238c6236da782c707073512f6782875487370f6c0478575073505362cd83eb20fe12f425f414b87da1622026c1c11939000e026814b029a000c3658106a44318cc1548648a43f0aa4716521d8416084c45046e3914618cc10581890dc5486e25082e70af23a6617f8e2d0dda11d474c429d82b20a740f78302a433084477851c78942471a90bc3e91ba547161e180a52389478638a871e8763166c8f040f981f20ec4077521580764202815c4cf2055484e6bb8263192123ae45885fb11d5484626a84dd0aa147e626791f8a2cb137419484e306564592907c4d709be1542027c04f015142f603a90bc926725bc49982511349401e0219006a41b172c355520b9a0a0cea904c4d109b21542903c27f240b00fc0c15203807e422a72fc3d31cbd480626b84e50b05016e0c5818d00b6149a8ffc5750442023c56c51fd9cda) (ReplayFast.packedGroup 6 0xabe2fb82ae9d8b057403a8ec4a223444406440f1826603c2259c44d0a5e12cc7178644a27b00d47d1c503030522b620283ff023922067d188810a6a22b2875cd590c863582780c4a721d63c0434a4efd85164812023c047004602d40324aa1a27a2a826bbc4571df9359e6bb8c851ad6095c6b34d77a496326c1228d76a497090c1258c90a48f3cac4d144bb889a12ea0ffc18903fd294631d863709da38e452852458b364032920c5610aba0b6a91fc3b3076e0d4c054521d88c6196a82cc62b20b218928f3c281210132366378c8d033e31325b9cb7304aa324289ed1e7227a07540eb8af6a27b479c56c81e12279479e0f181e503b22b3a550d1e715422a6c0f3913c9543077455051e798f22aa40ed8c98978b2f345ac840917891ace3338e8682131acc08451c989320f6425c51bd894e199c34a4bb5976a360c12e8cb6a01f0ffc201862a9fbb0be402243a987b2403c74143a787520e9c2118fdca0cf18e46ef8fab08fe174c355500189fa15520adc46f02b511961e690010e5e419c232453f8a7e056266dc6730d552e8e66d8f74973f2e7c5d1826516e546ee15c8c9ea373129c3088736a36b3bb473251a98b16492a8afc3f71f553c5e1138f171d59452615082faa237152c2a28e96a06337940ac50018e1e379480040cb8446032a29fc6d50a7e1c5420f83a888cb12e42329030a1eb126c25c501391ae1cbc80950e9888e46d2370c0cd0dc140ee1e1903aa07b129c81e461b8482186a235c3c908d53fb61df8feca1cb09dc84fc5e90c5542260568b52a0eb163c80250518b1a400a809c0a1079a414425d846908ca107c0ab8fe52025419e23484b8a063028481883a6a0a30f3425c88d70e5d36de1508db6a0370a8483a50199c5a0bfc23a90670dd9401639790039bca39b4353847502a93a467368e909fef198c17282a11cb92a860ef8aa09f7f3a0c73b84b89f5f19f412d86829f1b198c3414f5d94c6030459d4f2b880a100c11f4f29a2a61ddc0528fbe9e07198c35347b7879602942c887b69d8702944454eb78a9a0dea66dd01b0eed329e00a801b065202a41da4a518a8e196246bcde5119b02840ac41fd813e08440fe429d889a0a7223bc3e908ed232601d8370918f0aa418148c3839e33da460c205060122f610e80c88f931f243bb48b987c612ea455c52f0b7d22a66358cb303a62ab2453c49b1c49225e38b8682901f0ab476147c99d1a12ea3e3c0a5101d1f161108a228f87477c39747b78a7e055c2348473096a400c1d3471da13e056229fc6d51bca1c5439790e885570fbc828428381ca038c2f242718d361a642be8628810f2944653819719b501a629791a8808b0114141823904e2021c252845d137222ec2608633077a0fb40348f03119a49444644069810e117402282711372129426083bd07da08e445d82830e3a14fc29782ab2076230c3e187c500d10aae319844f119a231c1fe82ab24891c760438271094a117426083ed047226e445d8045089e0a0c46488d70f921f1c03488968ab317ec3814045847209c402284a50ab220e2209c43502423ada141c28304e2021c4dc8589077a0fb4209453f889e225a043c087047220fa141c2710472129c02289b9117615642c488c1117a0ef41f682831171104e11c9019108e40ec41d4087810e104c258804504721c7441e441384721264209844d1ef2211a209c27109620114226849907a212d439980870cce1c9422b84a706ae11347ae85f12079021e11c84b10a7e209a022c239008a104c29f88a90c820a9415d9240808b104c45384990c8214fc0228087047218cc226884107ae12d439987250f6e0a947d747b7896a1cbc7368f751155021e03a83f508c20aec7948145087e20240208378808b08e429f80450932113442083d7096a1cbc7368f75108d011650b83f5093209c4253804500ea3e341ff8461089a08e432082bb028a10ec21f812106fe14b425b866d0e66021c3928f2b0f6d3fce24c8ff6914f08e441c4413847220fc29f82390c82104c03a88a721113ebe326883c882714fc209823909323fca2a4cfaf0e5d104e138844d0cce08e432082bb027a192c355858b0b36401423083f51dd610fc1bf83790a92446c2098041225a1a52802c499117202941e090b5200612d2034c2ab00d1192e21690048a7f08e432590e50a7e223a872c64b089e08e41e884bb0e661c9480a8814a07318cc1558f0a8d6b047c088813e8c9709c411c90390892192c420883f07ae12ec399872522be1ad2373c58d10751ad611c8f2b1029192e1388239207211241fe883900ea11841fa8633102a0aac7858edb0dce1d4c35a864b068a472281cc4191079225e44b8891111618c481c4f4187d23d0281cc3d3207142a6749841d08a637ba1b3c3670d5940960e68be8a03308e413888bb10813f3e5e7819317c13c9601f811c9d7b079460248a58de63a348a2475d87ba12ea14ec753114a1d7211cc23906ae190414e8557110a30fa14ec27104720a7445d844f055220743688de1840a0c0a14ec23906ae190414e85570a6a30fa14ec271053a08e445d82b11bc2495c4394de18562113c1059186927b4094379473d807e05f214ec271056208e429a83570c82199c8448c3f05de38f48328554850702948de4239850609c4252845d09820fb41de8559117626e442a8817109e)) (q (ReplayFast.packedGroup 6 0x143e34f8bb9006a45cc2878beb16ce30461ca8a8296cf037c508cb7101211b0603d8e1a8d3f07345fb40678a2e012403386c10dd217fe2ba853889df4b145448a8303a22a42178cbb9179607445e0410d881230ca07fc0ff03c6409207fcbf1039230a2021c5d71c3900ae1788043021a4b142ff803522ee46c48b992af1bd20904142827304f613bc01581d31bed00ae6188c4116ce304460e802b01fd17fe50881d314090436021850922e6285207fc4090bce03fc08685fe8087010c178cbf703962f3a11ac235177207845f44235839e072c5e04043846a4b1428492c90086401c34f81cf046a308c962806116ca4b5496942358d3e43f402192bb258e481c2848b9b25ae19642eb8eaf046a0bc42c252d78a121a3c1438587259f13843155207a57e481a95ad0b700cd481e0e98b67200e30c495a8c408d3f1a7c963869f0086401c5f58b5d257e4ad45fa469f8086401c5f590fd258a2fa428492cf17ea13e496b90f1240e09b415a8b5d17ca102434f82e710794b5e962850925924b46030813ca59f4b1403092d6a1fb018487e92cf25a22fd496bd08325ab4b6409e52d1a59e010c87e900717d614249688be7240e4ad45ae52d1a57643f496792d517de190c96552cfa1fa1424021900700c2073c96792d71846061496852d9850243c296bd0fd0a12010c96492d316d54b562eb8f94a5a7073c2848061256a30ac968cb9b027937de1ca8bea8087010c6fb90fd259f1434967828725994b3e5fb81cf185937de28692bb0c32115430881830012438423f8481259e37dc16e52cf85e60c248a882dea59b1a3c8fa8586a597023c3fa52c9807e0602963c03f050a05f2021d2bb008643f260ecc41183a30ea962d2c517e2073c61452c583ce074c5f452c3988e30fc3218c20808714240c08de90086129c2c285d918660e4461c52c18fce17dc3fb52bf850e442a95ed2bd1506070453f52bd83ae07145dc52bb812e4ae654b8c09038a2fda95bc4e10b0d4ad620492b3811e1fba958d2ad012e4aaa957c28721011a7e204802f01fe179c12a869ea55b4ab40ef81d317c54ab65f881c518094aae5428a91038e2a0a111c2231e654aa60af8044a54f37a420d50e3823222da1d3c6d90ef21b5438a80a10b1a0e9a7c9c45f1f25010e02190e2a54b0f84827d04f013e40c43614399811e15e41cc51d1870a474278ec4631e393c6e31c8f1a9167125c24d88b281931b1c06448a5914a0c0a352c4490bea18c4352440b8bea102a7f4c6391fd1046e25184510c32468c82c811aa547058c72552a1801e024a94fc4a709250db622e84a5097e18448a58eab022e4a3c1b68658a53b164c622529b82be38fa94cc463056e050a94bc15f2255444609e8ee306ea327a1b1c659243a14b41b150878c3235da0a7c2d505b6053c8a848a7a22212e22b2c5f1114d0e2e2b2838a8d8b1b1437950598a02195a77ec4cf0a3218ac32b4d1188be0dfa629c50d1dfa0b5486982770bd237ec82c40879a22314c0d280869a2305dc0d88086945f34441ae8a2e8a6b0ac429a8631210d337666e81fb16a54a5627e857ea527127c948c5f51dc14a3e7258131116d425610681fe86c73b8c325810500c20d8a448c2451ae1200e0ba817305bd1ef610b87bd11221fee11087fa8f7b086410d88028f771eec3de4c99950a02d4503476982421da2474c8e9177523c60e98c5891d32f8c0e58a848f7b1f543de85fd0fc122c645888f1116a17f44744413823e104a62fcc5f212e42546754c5f98e232640e38c5ea51b1744337521385164a328fbd1f71b812e7e6ce86431b291cb65cf872d2425358e1328c7e9913093c6b34c819912092412f8c80991332241298d628c3b0bd430e528da2e604f2839c57d20e504b60368075025a40da945c5cf0cdd04e609c812b088539f62528e7c9f2f1c3c7368f9708461a8a944c3d709710e960ad83a49ed3016c7b44d7b9eee17347cc4d479a8e0c241838d389a8f35ec1898d469e1b118c78652878e5e379486d4fc7889a3f1a49ec93d06014a16052816516514a0e8a385829cfb39f48d6415b8e261c6421286d902b548361548e7e9e3f084c78f4e7d8cce18e49068e7d0d294a0617d927f9c56436a93ec63919b519be71d866f20153bfe17291489c6f1bac3688e371cda108477f4071824201c46ec527b9b3232740e68d0a9eab400c7aa4f4385423d0a93ac61723d313f432c46b18c721ac2749d1e9083a3a4c2298ff08e9f13e43a7512b88ba131a3a7c40906661d3c301510788120ccc3a785fe9ad7039c04b4c8584a209545e64b9b84f605fa5cbca5b150607e45494a8794d649d45434b71801e001c03b44fb96e213ec5cb826504962e6a5b8cb71190a326c12a8c80990b09341338c8496e32dc45ba824f16f12e5e27d8b9704a62ea227dc26904c609446b54167a20e44ac0f381d1153100b627d8269005a059a93cc4f502cd30be6168c2f0612302207bc22902ba03da777c15f1ddd408e0b08eee82830504811813ca4eb03fc20485e70d3d496e92d825d04a235a292dcba5048a2e7292cc1970352332a92bcb6b04a23052925d24b1ffe0fea928d25124ae2dec1268c86a4af098c1258b9ca4a332745d582511ad9493e524835d1b1109e613c8dc8a497117c22d83fa8b6b16d42dc8dc29c3f47e470f5087889a421a902c3c110bd) (ReplayFast.packedGroup 6 0x336c2d289c320d21df49268796a5bb005426e801b01621e6c27185ab05ee2d1c3d94e5985ca396296dd2d50f454b660288c04a5af003400d8092a36f1d148db52d58f364a1e1e08499250e12e22a4c3c10932152425c5005a00a4512532c08f14c94b4e2e58b09016e3552968c395161114fe05285930a7d450e24c91428eb316343ac52c5814a055a95ac5a525692d1e2c98b46a4231184193832924220dda5abc5f502c2311a58ec0a516ad2c6e58d8b1d03ee2c9a95ac591164d46661138302879b0f341e5878296e72dcc7a450df99662c440e58d249eb70c9c7cf8dad065e1e7a723ce471f192e566858d43038e36625b9c42d21be3e62342c6852106468a340c6811ca63d6a178c2f1172a09241298b7282cf46640b34d639ace4ad46b18c80a56b359c12d8c80a563097460552718f46478e24d91e2a40f16343ab51ef854238b272cc5fd1cb1478e24b919aa0d30fc4834519f87ea41a28cdc327001a007c00d80150be6452c3d751378cf60e5a891c6191921102e226840a9cc7128c8cf4c9188ae398a178cb952336091c1288c9081ff03fc17844918902124288bc66d222d441e0bc8c6ea1fb129c74750e585da1612855c0e5012d3d7e28284ec9bb337642308f5ea0bf116c32b4757868e0cbc3ab50558a1a43924f0c0b713c141368f3865695772b3454f81c115753be615981191df1226e44d832722953ed693084211f69226e22a889aa08b0a0489181808ad315a40df84e1047d40960d38cca9fe7084c60846f18de2170a7f6c6110d313f261188adc9f2f11747a44eed832a34ca768c7c32391398e08c841a9c3718d47f94df7a006398a620c7c3010130ce39d821324e1306681881f320050e9e1e783a6981f30646074c31878615c43318f8d183b16347cb8764919b17c46bb43a7874e2332608ceed0d4d2fbe1f584c697db198c5f4c6351fd911ae235842508de41125afc45b1da60fc42a68e710946196421e8b5e97cf18d42124be58e461c6c92449fd93fa3f0c09e4be387da4a5a475c55b11d63fea5ebd0e121012ee6319846b02b12d9e150928096bf0ddc688850b20a901ae223832f077e0d1c0354b5b8c6e48720a3c14705bd09e62f482788adb11fc2b64a9397b206bc5db4a8f8c76150432f4a8b92ea2f4a543c61320bd2a066058ed1182d284e0ae8ee4875312641d44a11999e06ac65f4a0d82ba478a358c6390d624134356466f8c7219bc64f4a05895e45a402d8489201527f6020833c9387057c8af489ba29618442538d051f9103de1fa80f68c7f06348b4863f1f311bee1f3901e8d3f43c488586968c07058c855429b894e199c14d45ff87e23e7a29bc6071cf505360a6859b0a4b11fc80544f189fa17242c044cb8ab644da142d23f015909ce01e8e0a821714047f840518d3e2f3c0288de91865014608581d30d3e13c40288273179e09ec7578dff151d09ce34f8bcf09960144278810b03a609cc54792d1050a37fa139c4cb004e13c427b810b03a6140c0c291831d5e090414382730c062a52265c0510216074c0e38537099627848c18a0e899745dc60185e7151d0146278810b03a6071c34f84cb06ae0d741ac852500a217fc13d8dff02fa00d44f045ff977629fc18985ff045514962928bbb14fe28042ff8039142114962928a85140e3004300c0e1012d149614286008a1f115c747405189960d741ab84f10216074c0e3869f0a1e2d644fe8b6314d62d7c01a91b101be01dc139805116c20a5c5ad450f8d3e2f3c265835906ba042c0e981c70ade14942878601a36218044f0452589960d741ab84f10216074c0e382870a4a301c5098a950d6f00d45b3452589e209cc120802f09960d641ae84f70216074c29286010c0715e45434601812e17fe06f80e714191496265835906ba042c0e981c70ade143e5428a07183a3002265c4f10216074c0e3869f0a1e2eec542803b1bfe4abc120828504f6301c5af84cb17f1143e278810b0a1e14da265c6430995143e0e985ff15160c24115822d0a4a2a0428b81f514b603544f08027034a143a292c05714b607e454985250ba6270c0c745ff812e00ec0c084cf01a2039c04c800f031e0e3c5eb81f51649179e06f80968a6f1a7c5e7450f80924ad427b85fe89e313c408544cb805e13dc199874f220e1bec2b984cb0e7e14da278c1d11859042e34f856f177213c41ab85e717d6042c5f3860109de00ec287817d04fe2d72300c10b17ce179c5f5869f177209ec6ff8c108217179c5f584f709e20d5c34f8bb9053e1804085817d02fe00d4281842e8c0315bc2f38beb09de2fa40ee8be3071e35ac5f6450fa3062fbc017850e866700bc199410b82160a140178b5c8bcf1a7c6f48bb882170a141438b5d17ea042c19944f18d3e2ee46f48beb09e22fbc8c18c1089e313c4502869f177237a45f5856f06ba179c01f908302fa2fd4142827f17d22f9c33d81b90d2e226a2f3c4f1140a1a7c5dc8de917d60d740138b5d0a1e3042085c28717ea1024085450f9bd22fac27b803b23de05f45fa824108120ccc37c86b702162fa433d86030c02190c2f38be704da2f92085c27304f62f940858be689e31a7c5dc856f22ee2fbc278850f17c607745f48035255e2fd495692ab22ee2fbc6f4817d17d60904139828504f62f945ae8be70bce00bc321910706b22fb460ec0e12561)))) (q (q (q (ReplayFast.packedGroup 6 0x227c2b0850911e9227e47989ce8683077c2138729050e10cc13d865d038a26041a081ef07fe10c46f4889f11ee103e28489270302103c29548f7925e275420489c691eb0bbc2c348f393aa190c4d547298e5241ac82c89ca8e53140c0e289810ac21ca42ea8de903b6161c17789b1072226ca394c1db038a260435c82ef13790d0647b819b03b6077c1a08edf136e09ec4d5434183b623dc0ce8193033607144c083ff11ea1ca4479834112c2257a47ad11511e923de47b8978924b07cc492496187220e544b089670baa158470e48f791ee063428f897511f3258c0d581a911f1258e47981b712c523de47b899103b607144c088f7124e10d4213897304f6050a4b9c9b720d624a61ca89b0924f05cc20184010ac2142427648f78a3e23dc0d981b7135209ec0ed89b491ef147c47b88f9036a076c47a48f7899e45ca394c19311ed07be0e289810ace076c7e98729037e0afc00789271f4e07bc4b94729838a26047e989290e5225e2494c1ef1251412e2018401209541ae1ff9006a0d30ffc218842712b248f401b837e91ef067c4b148f591ea09ec47b5063886a109c0a1505f83da260282cc39513ad25de14b8976a08f0ffc2028435084e4492820c03712b13d6e28c8f5aa07b14041bc4fbb81da12fa7b6c47b084e418a7adc403080213f4823497f807222b24a7c97f12ce07444a7497f83c607244bf4ceb884e47aa57bc1c315ed2aa65548ceb156e07445674ceb83ce074c6754aa995b233cc0e78d3e95332a640eb81df038a319a54cca99155207045624a99838e076454c4edf83ae077c4b34e299bde420c747489184be22426b3c4cf09a2168a6b1c015003602a2644c4471dbd2ea61ed83d710092de6197882896eb2dd45818dad072636ba5bacb751b720e445884b75871e4b42574c08501511a9e1818e290d4d035e188917901ae358c0b28ae7a4da0bda525cae915ce2baa396c72d16f2292c5ba825f175132066448c811acd358e06b831104652b9e1c78ae6991332246b14b798e5a292c12b825b16f10b3616782cc94e329c45694abb95763d6c63781c518b93d6e0eb81cb19d123a695e88e88f8f027c3e34f158676409c82c4eeda07e403228ec49b089a14747eb47cb8bea49223c0ceed0f9608543c04eed842608443c1474f805e1d3a35dc2150d751f4625087d080d712740354ead89323db227cc63920bd13c62ad84f0866713e41994e63894a41fa622c32b1889000e33c80029b6345940584d33a33a02c2667c03523cd15ae045856a998f45bc0584ca7a2ea02c2646cdfd09b23832386c2210e191aee05186ba98ab115c81e47c587b61f12626c49d1f75311665380b08ebb112c3ae4be58b8a44d48294b738de63a347564b1da57e4a9a559cdbd196606c452b4a7b807e09fc0be4a75807a25948658a1e948707640ef8a7e946b094412a8cb6945341046b04a25991e077c54f45a9946a28942d481b5036628a2512ca35144a32fc0db8cce946b29d451a819d033e290a51aca75146a06946994a758336068c0d08a3c9423284453a8c8d0336068c63b4a1194f628440d381af198d29ee6268c4b036a315253ac19303323bb2539c5611c31299e26892ce942f44045bd480b8782202a3efca7514f6092453947d99a5631e41288b8e8fa30f148e847cf9aaa2c240ef8db883e31f3c0f881ef14cd1f3e55981f314b91e6e12892b08e87062440945b1988a30e42d88c428b43057c9394153823a008409087428163054c3cd906901624b543d187af0c82003427184e7003e006c26a801502c2398c11c86230be618cc2328797253a1e9c2bf91f288cb11241fe834717c908e619385f10bee17d43c78c910f3d054e3c99069016211943d1879b0c660aa40a986d321b5054e3d786410e4a41ac731879e81631e6c05881530f2618743d18e1b0f65054e058910d0f2502c611c879b02a602c21e6c45d1fbd0e962528eee82a73d2c3cb83bf02a61df41fb8f5a82a70efc1a38fe10292054a058c01b002a08e405890690f360f3450b85a10fa218cc1c280a5068e113c1df83a48b43497483443cd85f24a1211cd0690f360f343e785a10c3a1f7c3ec87cb0472404c3c147df8b4218741e6906909c6011400a801b01561e6c26e877d01424ad22d0c3cd09c613742d0879b0036005405887df25c51f3e1e684e309ba2c742d08b731b6241a43cd801b002a44343e7858d008a02ac3c080a1164d36c688687ca96e741a43cd82f90f4e1ecc02283a70ef92c761e68b728f0f10b47cc43cda0d21e1c1e687a31fc20524320863302aa0aa43698de50e4a1bac3d391991d761df48d087968fb70aa478a43cd879a1e4a3c3c3cd08cb41a492e8792879b0574232861d079a1e6a232c4e309ba18742d0878708ca44343ed4787a21a1f62232c79b0b1a0c9c6d8801b002a2c7405580cf01b22c4c1c88dba879b0f343c387df08c90f361e6853ea5cf176426352e59d1e0a2c20b52e1881229f296ec2ed0d2d4a760b08ff8a0d341a43c9929d0f56390c3d952db82c6457a94ed2dd253a058496d529d80364a7400a80ab0d421e6c2c9879b25c24b8e0528b26a5c3138c26e85aaa53b4b6c3d592dd0d421e6c27184dd02c6457c2d0929ca5bf058c85252dda0d21e4a7f0c4ab065610042528fe09cb3127c72c50698f36029417c87ab25b6138c26e92dd0c72) (ReplayFast.packedGroup 6 0x1cda2aacd0d0aaa0bb4114815d1d8243c47654aab9556326c0ea81d715f1326e85d8d409557326c63d81db155534362aa82ed0452057476090f11a1346340264ac596de099c63d45ab87fe431c705455585da1a5c114815d1d82284c15c8d09094e43042aa85e507de2b142ef861d0b553426114815d1d820bb450982b90aaa17941f78ac50bbe1a6c8ec866b0b5504b609d812c958b1a5c26784db158a18a22aac2ed0d2e284c15c815d045203dc76090650aaa2b1468448919a1a2a740ec88909a1b0914124910298c331846b48c8704be35d2641ca6d1a1a2dba54eca9d18da077c6414cdd99ba316a630cc611926094c6c14ab9a1e62ae266ec9a1048e337283ccabb20f238727bec57d22963a740208f7d143d423602b897501dd41e612282491359410e0c79041800a003c04c50258092145c85c4e8f979e30fc0d58c0891872af46a188c315b92b1e1958ac69a73120416e4abd957a342c0ed8ac8834f3a3c0d38971204a34e40c98cd0a04b06548124e8f992631f40d9819b144225c462b4c79834e324c63e81b31441069e63c8a45034e290263cc1ad208501368ed8c79009a350a63cd079038631f2633c32906560ecc0584c5f98be3a3c63c81c303ba319a63ccc7903a23162747cc5f212e078c8df4d0989b615043144ce980fe33a2683c3b319833f4c82483b4997741041bb4cb9a1b62172644d0850301313e24e8c888c17129c334860b0d3131266248c4b0386313a57bcaf7197607046604af783aa072465c4ac786523a3c0584ac5894e2ac6176919693d342344f48af9038a34224f4c1db03862b1a4f1c9e3033e06744f449e393c606dc5584aaf93ca2abc0d28ad6957b07140e18afa95532aa455e8ac5038a2bda562cabd1a0e076c5624abd83ba077c0e38abc9353005c4d44cdd970633744c2c98516dd33a60188098996333a4658512587fe4a7a7e7cfcf181143f66ff817d006a03ba876ccf703b2349275ecc6b18e631f2747c3ef07693036005801d023926864d08c0c94a3118c5478e3914a24872708ca9900fe290a63fcd2918fe07646b24c0d981a31ba650c45717ad2dde6508b769a4705f4963907e953301445f88a99180933f62ef83f51e452fc60288bf0953307045e54a439532290c5e581d715212a665dd8ebd150923c654c88f099eb113425a4bd7894e37ec5eb90fc883b129c20e4cf396fa077c5374ced99ea2b1c0ef8d22991f2f5c7474c738382071c6594c698382075c5644c5da1da31f255bc55b0b923842478ccf3156e07944784ab79536073455b4b7799da31ca4d0ccfd134126b655581c518d126a60048098934331740e38c8e930b2e0c0e38b76920744944c28902930f496c4d48b7a930b26140ec89a1048a26b24c2c987048a2612892d17d224a25a40ef8954a24b09140f289a0a20307645d9425da20209745c582511a51097612e824517114406637914f16dd024600b8009012143b667b81cb15b9430e6ae8d4583ca2b72676cd45039a33b2673c00719cd42b603f8e209b772ab463e81c518d533760dd81c119b934d60ef8c8e9a1b07145b64bb584d22e2c0e08b7e974b2ed45d28ce984be09845bd4ba5974a09a46494ca199d232840e08d0c99d3071c8614cdd981a09745be8c17839a2e3a606cd3519d12e0e5c18b7d03b22db25f9c201018e02ec7ae4bdd840243fc0ec81d716212c9e62183171ab90c7e17a831e96370a048854a9396362a4c5e94b1b9636306c0ca8bc8963706640d18bbe8f0f1e1c7a44a818f8649a20fdc119027907d60fa81fb163507d65f98bdd03ea2c9a293c52713211f2666e8dba84b70f5c3e442598c6a198c6e6424f849e2a04606825904ae096c5de908318252a0612282490486091c6158bc121062d92127cc1718162a04126824f16c6420c60f42599816303412c8b609d4f477c2c787450b852f3616a90ad05b5098e1318c17178209745b24263979a2efc1318b62979b095c12c8b5884cb3a9c5e6826504b62efa5e6cc1f04ae2f32400c3d907ae2002865c5fd188d41fe0ae8073027941663398e3ca07b029c40c43678ce60d9a7c3c4611f0d1b261eb86c89f23059409e4cf3953231e467981cb15b13dee18086eb0de63d667368e8d1f6931861228249196d2bf60df904902a2124a55fd2ad25552a8e57e8abf18c2074c5514abf83ca073455f4afd95fa32840e58d0c9dbf01f47104e1d9c3a3b7c696824518f53b7e12f824918d9387669b8c6f04a634a2709c45f0c723dea6b7d1a31f2222da592c3eb1f552c7e23182b71eb127c64f88a53164a02ec60049f1963e02fc06389f0963f281c05e8b1e9a8f133c8b845ef8c0a17ba5b9c1730596462a513c05115222fc40e58bca80ab015405449cf8a0615424e3c509030926d66a38ca3048a35ba4d9d03d0aad26a66498247190d103e2078a2692e711544b94979865202c46538d630b360eea4b9c5010c2a195a38bc7170cf925ae051885e8a03140427f8e8e92c7002403b496180c64a924afcb731d09249e8e18682924b18e422d91af09fe197a207c40f19a523d6291835491e7115c709489fa1da3352394c03f1f45103e0d88c4e86df096c12c873886830dbc7e141ef83ae0d040e289811dbe07bc4b5915512490d061a0872903de07144c084310866103c0ed81df136d0d0639481c513020a1c13d81df0682)) (q (ReplayFast.packedGroup 6 0x23b2477c58f25d523661e183d311b1239e47785a71b36163c2c888e691df239447785a70b26366a978c855077e21820fcc1f91a154bbe8898d40a5db027c05287eca5d721e42c88860a5d30cbc42a52e583962bea44fc1e903d607b444f52e38fd2028441d52d58fe24b4e04b92d1811e2bea967c8430bea20f2618cc3110b94b362c28a951b3149566cc923d1b11305e2508f8c9707163c3fc4a958aea15e443b4a8da4aa21c2535ca6b151a102454a4985930a2e0c0e08c169c8b057c03a83f31c894af60288c28a56f075c5e051679852459c5e052b5837e0142958c2c30c354ab60ce8c569a6b075c69a5245a48a350a955d1b102fa00fc09e4761a2161d840be4c8b82f20a8c6454e5b9cb61d92952c4d3256d4a8622b80f6991f37ec647497b92f64b1294fc9fd16054a760988c60a50b160c2af901ea4eb0404877527382ba0c8a92dc25504c20a6219bc3ff066d49260f58b42a48b0c6461647599cda1d62766c189111d34a62c983c501463b3259cc1611859227e6cd889f1685015e02b8d28827f038c06f813e946f28dc05a8b388a0314042a8523987d60f32909cdad202e2c223afc63305521d7c32450cd840a4a0213dc27b02f930c62508c309ecf319c8664b1da58e2c7233ac2b31ecd08ee33a823a8bdf18dc2f751cd84ee473241ec0f7107947ae2cc85950b3602c427651bda01a16542cc9245016238e28a2c50d242541162e692d284f709ec82244138876104a345c97f0d1541de850869699331414966408780c2021a4f0d077193202ec4f0433780fa0cda804c15b1af53df66fd86849af70e148044cc79af617646634f0186520cac8a24e919d22399273dc63923d6181c73d927c9d630e040a384ec8297057c0a54365a296184419384551e22129c7588eab1efa19b47804127a2963aac308845507fe12bc31c900d237a3ce432b812706ca064229bc63924fa384c8f585369e630adc23186190232448c09e8ee31e6147ce05883ef18cd47ae22a86150a8e195a8f3c44b096d40261df8fc49a2301d42a690091a21476e2cd927ca15f0b5485782daa3971bcc7469288a31f186415b8e33231d46ce2c58c10a12b164c84a518f8c32046489182b7253244ec32c4f31a27619723b0cdfb0ec1165e2b885969a2301d41fa8d109e4319b430982b7163e3d141778f210a8e3cc434b84810af617548c78c671d39456674e9158a2cf079454444c9840a24f2000c4c9216e00024e9c54d13a5441e2a6845f13a53fce090806d02893ec67d885c68cc3196c330865e9e67163c3318ff2986730cc0404c2b8b363c22611d1070b8d18b61058f32878f0f1c3164b6596ca308c2048c2aa2872af46a1513f97a2300c0d28a06829b053405885a10c720adc3a08c9f0032002c0b781730a4a49f42e8913ea12b028c84a50378022047c81b414182ca050289fc09311e114962ea85c90a4a3ef283ac2a71ce525e61958978a0df451c252860f0d29405626d8fe69d2f3a5c8054553a1ba154a7f3c4e10b49249e29985c48f8b30cc25b479f870a02947f3470b894a4034333861309f2064434a46f184260f5c2e2459787ae170a29fc2130ae2249a1cdc6f105f909662269074842b1f14385839a81ef1e743cf80f7221a218c12c85550fde0f6430e886b042a0ae4528857b156214fc23e88570b2e1bec1d4844b1095096607b910d10c6126443283d70c3a25f4435421581ee4434431861d10d61264433844d1ef103de07b87ef10d2085412c886a842b03dc3f7906f042903de10a88690942057407b8e431dca21ac41688e18af23eba07bc2150d5a218c434886701ee212c1e890d90e661c9480a881a8d5b0574939421590d2219435688e10fde0f6c721886b0ae20852470c8690d5a390c435866310ca0ae423185710942057447088632286215c7d78635105a44fc7b3916710951ab643488650ae2219c35682b3105a189c2fb85851b891ab68e5886910ce1ab44358e650ee63a7c81c881a8d5b05743565075a0ea439a8b3c0752471370e0ae82b31b85441e2968f869d4b0a8c10191069b87118c8d991671e8a351c93a8ea50c9523867d58e4307da23842d385851b8547462b88fae8d5b19cc17a86ad06420c74220864b01d6439477580df13fa2dd27b3c11520fd3a9e7b38764842b085475351cb8fde21a48d0c08f234146fe56e8a69017e2c22471c0052541238647185930b1e2382476c3e5098d238e47188ec9d6b18e48a38eb4a343161404b919d8af22c428ccd1cb07f1462e07680e3161145f68e491d70e5d45e6246848f05b145d61dd917188fa123434c4ee585d60ad47724fbf8a32197a73bc3e31f7d22e67418e77117118b6052862c9c5f38bc910516f839a357278cc189054e088c37586f31db63a3478c84b6a2cb140c286865ca29f34247655145877602c2881c2f5141943ce15c8a1297470f8c5d150e1840e2b7285fcb2718513d562c782131ea942ee2a68f8780ea3e1a786c2ef1e1942e63e190f4a1530aa43b6506587a630e2714d0651c51425e2b582cca0cb37bc9724faf8cc618d473087710ee6394c74f867d0d063ebc85f4fa38ad6124a714d0e11c5242048544d8380763e8a6b4c3d1228935065248c9d0362365269bcafb1b32074c68541a7834e2842694d16900ba1caa5c5cb8b1a6e09546944d0d935243ba64dc66d1a72) (ReplayFast.packedGroup 6 0x3fa2dbc3d507b22262246c18d0316133c0028180881f12342074513831606340079188891b12340cc81a51435123664b8a47032e334a228c42d00b510ce6c68c9503ca2bca1fdc5671fe90fe62288e2887430624411439385720c8a1c8ca37159d0da609b8129088509ce1f6855283f307e4108820b0fc907e640a820d0fd107de967884483d7460c0be8181056a185c32c41e989b63bf2085d04d0cbd02ee0b78e812429019621984890d55008e0118064816f02ec4f380b713f102ee05d80c114c101de03b84630ed101ee4dd89b1081224b2037c1d91b25011e3f98211108100c62b38c88805b0dd4289402580f6009488a802d00f600942f38afb193a00c46c880470396342c8aa8b4301720e446c485070996366c6e983a1113e1fb2023c025005a179c6f58afa8063327403d8025005a179c57d8201006212c41de85d901d601bc1fc83690b0a011c3f981cb1a1645546f685051e1e1fbc82987350e92288c2c59174808f00b401285e725a100b6012807b222a239a012c07b004a444c57d81e900f6042c01285090bb216142c1855d008e40840164047a00e3b246fd402d821601ec2ec80250a12132c01884b104e616146a3802d1b363ffc2168f99008e2e0c3f9404780f6009488992d0805b19e47b58eaf139e06046f4835704821904309803f1b1236743a78baa804b042c03d80251b2200b457d81eb1b2a011c1c992d283d729240128d91005a2bec085807b06be0e446c4850703d5011e2eb84fd1d7237b466a8d0b03ee2ada016c025021601ec04b80d1168600b4023837b007a141c04c84cb00fe07e2023cb431b2201ec01885d71d12366c6e983a107ae216a016c07b021600946c88a49006216dc1eb884f0bae350440b402594923274012810b00f617646b58afb04e60d5c0e581eb2142342c28284fd22aa36746ca8d411686011c35e86db24f200b41208ea31b922eaa139c10b00f6176401884b120420fea085c10b11ce201c57d81e984e61782085ca491a86239c4038afb03d2365403d8509091a2af46cd85610216161c6c49007083237ea0f4c07b1a86175489c81e8956f06446cd48e79d96342403d48079a8601ec8c692fc8b7b2bec0f28d9880f736642de807b15f60e542f0cde91b1116f603d8afb25ea3662289c5cf03d901ee6cc807b012e039c6c885131bd24bca289cc9d039a342c03f92fb0131033e1ec87e480f7350c289912f0076342c067807b0125144e6a18d9903b2327203dc07b249113d689a90e6891b172c7fd41f983f2366a066c3d901990e4e57d850706ae07ae64e8a490396132c6858d9b0ac245546f68043168616b46ca8d4109ea144c02390b70a7107a668581e919aa07ac28f8dfd168509ce1c88d9083db14647b5410b836e07b4685856106ba13cc8b0873f0d7e011c7068b42819b0f5c403406f81d60fea018cb3924aa01bc1398d43091a00c4066881d0216444c64e81ab0326365466a85431321042e1fa8d911b3249941c7913b1b1103361398d4300de495452480cd103a444c0d48c9c819b29242468b3900620fd41398d4324aa178440e819d22d23352018c48d04e601bc92a87a1167221341c980e1019a00c46c88fb90216287c6c483591b2a17244d48f66821736446cc85e5071e042a2ddc5071fe10e4e5248b3900de495442683930b6f0d7c1ad8d950217042c6c4448d80de2ce49668d9124aa21b41398d430b7616f42db8d991b2a366c27e8ffa819f07ac5a180cf18590e4e9668d9084e701bc92a8b3901be09cc40e83930bae4bba1c9d255167201bc0738d911b3215e41c788711b1219b434d803d1a0a44b2139c06f1672039c6c880df01a249544de89bf10da0f4c1e1884d10b23f2c23e848d070e0e4c021827306f50e4e92a8d990d362a32037d25516722bec7b4839300de20744738d43156e21b41fa8d910722362489d8d950bc6067c7d38cd4956f083c40e48e787262ce444fc0e918590e4e7b48b39249e0e4c1fa80f325aa450a1c9d24f1a863da492a8b3907260fa442c886d11ce084c2c8883f1b36227c7208d0b0a4224521c9d25510da493c6a18afb1b220e4c1c885bd0b6e36646c48d951b36141c8a68ab70c3a084c41f524f9672408457d92551b220e4c1c88d991b12493c2eb881d1bd23502927d25515f636441c98d99072236242838f6910da0f0c42c84cb25093da657d9255167221347b48deb1b2203ac6a191431d96077c01a8def1b32422c6c485610a120cbc2c3841910c537ae1c983911b3237ac6c44f69a4aa213457d8a491ed24bac6a18ecb03be37bc6cc8d89249e0d6c6ca85d51b214bae5249255109a20749758d910bb636546a08def249d4bae1c9835f1b32175c6ca4f69a4aa21b442689bd137e20742998d950aae118c7b452d5810a4322969c3911b11495659c85a124a94b360728c2ca4ab2ce41d292cca04303b46164b39a5aa2ce46a19255012e2bec96991431d96077c01a8d99211644e42b085090b0e3d2c810841925f1495659c8d431492025c57d80c122863b2c0ef8d990a1244e42b085871e961fac92a8def25d54bf644f8d0aa5f700f497952f99b124bde3f5832f0fdd2ce696a8b3904554bd60f28c9c80c7208c0318852a4ab3e7c92a8d90a5e70e3c6c4525587260e4492a52eb8baa4baa373c6e7108d4bae9278d94a3b312948ec48ed88b2))) (q (q (ReplayFast.packedGroup 6 0x299619782b906c617c4627871f0e120e6233fc0af042a02ac70c8fab077a392c07b8559164a212405085930fa1156659283fd1c7e214c42f8447068e383c5f3871286eb08540578e191c9603dc71f80b301560ad46db80970ab102ae0558e0d042a4b7c057845b0fe64434811816105721fdc24a8fab06ea16362b88baa81570b842c686791c3219fc10a80af1c9623b47d58e0d25be116c42d82b900e24444050837519ce02ac706821525be439404b8a9514c90dd688882890dfa196c1ba864a8b1b38340578e191f56377c71f88ed077a125443b885f070a02842c690b51e0a1c4270cc1610429383610a80af1ff20c545af4deb811e2c023e8d0d10fa115662c28a95206a214c2ac87ea9b6f409c7b0865898ab0bac10a48d787e64a5a10ac0af042a4a6c46b4c31870a0d1c1df87230e0a0e5a46bc21502be16842c28a9518851d2e7aa88768dcf217c42988771cde1634340436d844216b404791ff120e37e49414215815e1b9c3a582150ff2211c43c836d10d6127411382e105de20dc7a1914908e63c14376421591ae1d2c05786e7235a0db441e849d10821fa404b808f0aea085458883e5247a41c441c48d78e960b8446b8f550fe52f5e38d8c4e957b272c4eb83951241235e3a58097011e08747e4474b815e1b9c8d683eb11ae1fe43a5886091af02bc37391ad07d602c4252845b05c2235c3f4877b157a1f9c31a8db691af02bc37391ad07d602c47a584a508b637ac3c8883910760db455e8e0f107a209c38887130a7a3a7c62790e90c6a496a361c0a111ae1b0c45ec08f11792af630982b71d651d2e050874b08b63dbc1f88b5f0a9a04d41bf834520651b9e17086e7157a1fdc3f487f91e661fca55ec6e7157a468443f4abd8dce0b8455e86631bd6210472d8af8957b2af44224b139cb22192373cb130fee1fa437387f896d72d7c14f8e5c962702bc1708deb108a211c58983eb119a3e7c41c883d07aa0cbc2d58dad104e409c7b086fc9627211441d83c516260fc441c8e0f0e2a1dd47324b13a5c64222466c3eb164a116c5af854d026a39523a5c8551c1e1c6436c81588b5712842d546f787aa0f144244559811e4672064c199145502be17080af01921562340c3470e9515663fa83a50ab116ae19784470bfa1bdc0bd455990f62c4c43e40c9919a0bb446686af119a032405782e101ee1a0496f855910fe215484e85a110f1156696f80f70b5615642d088768d031fe434087f6919b0b8405780c9255223325abc15f1c9523363fc87e924461f9a064c2eb019221f417788cc962716845f18c3110e92336421887b0dcf198c1708af281930bac06445ab85f24a4c41e40c9819202bc17085ab09463bbc3fc84a1119a3b822d5c0c9015e0b8495487f925261fba064c0af05de4aa43fb40af815e1abc2d58679019202bc0b080f705d620cc31390ca821b2dac0868c468b57032405782ed10f50326057910d0b56189c07b8b5701911a062fa9023092a0b8477045ab85d602ba064c0af02c203dc886925301660acc04b808f02c244340648ff91cde4a7a064c585152a2c42057c0af1bd6210a057cdeb108e37ac3408e0d08ba3f7c25284ab0cda16ac057808f019221042ba8b110d1e3fec62a86e716250326047845d08322f5c25584a50cda16ac7ef83bd01663d2c91a883918aa20ec971868f1c1e2f740644e0d8d0237ac706883d104e17ec41e80b3012e023c58a868f162215d44208f4b205220e2706c2ef0d0337ac1708e0d1f3e38643188845104e198c25085f71c4a1d943878e6d1fae1b9c41c844f1c1e1a0441d852f07d62102373c3f107ca1b9a70cce0d1f3e0ef42518deb1aee17c4422901d0ee23992706cdeb0166025c422808f259e15e458a8b1123e23862064c0c90e311db6156876c9bd70b8455e455990a6156441a4d9d814242226cdca951b35085642082151075366e2c29224977338ac8a4446b868e113c319846b1f112cde22780a117710f261e480a1169e298c0e98b369b2718e422d84f904fa197a6c6c52d0bb91b9e3738840842b0e142c6821486d3391c732405380a60da2685c4a3210d2b6604b8d0b25962b62642cc85182609a45de4d41940e300c0d88bba9a1708843fa467f9d4e2be20a5c57104260bf433f86eb0bfa1c3c43391c502962172684c7f50fa22172669d27f1cfd089611282270fc9325610984a10a7f14fc23a8ea8982f0b847994bab8fce3ebc3fc4ba98e0e394c9334b4385923e8a59cc5f724752c8e1188c0495f315c460b4af3a13208148e1480f940e2ffc1ae8c02897b198c31884bd101d2b3e05f80c513bd030e0618a5e957b477c3758e84956f21f42c9885c94ef0e446f647fd87b21ff2523c4cf148d29864058810948f13642c34a378ac2142464448db91b623741df88e4859b12bc16648d987ae2362505c5611415288e27e856102e6150474e90f109da3a0411d4a1b92ae26240eb890e941719b457e49f98cda44924f3ca7715e2102457c48e79eee3e62329c50523d1193e11a8a8886d70dac5054391899e13448bd818e816f02dc1c8436b951202d45914077806a4202024c64f0ca60dac03b40238092008a44fc3190465201e8b991770b4f143432c4523a092169c7118fd30a451da60bf817d09a2421236dc30d056a42ca35ec5291b9d148e29183b487c30f845d445e18622) (ReplayFast.packedGroup 6 0x225410d80af0c7212bc116828703123b646654293815e18e4257822d05262054143c463056e1974143839b08ca2842149c0af045a0adc76c8293050e069c40a42939db202bc1168293102a080c661429385c20af41498841107a0f241cc4293856e118c08c8b1d0525119621a805a882b08b476c858519910f2623a8e7487370adc231865d05120a1c94c897514210e6624b8573112e02021bad053226a3eca1b6c3cb0b222f921b3d1eb24f90bf632082fc815f02bc43d82fd85fa02bc1028367089a0b84154875f1ce617c449e8869092a35da1b3c0af068301ac43842fd815e0abe1758844846308145fe40af815e0bac421827d2435056e10e893c815f056c17092690e5e379424d815508ea15e4057415b85d601ac41f82a92435052e0da819b17b102be44b926880a3014462140ab838a3492051c9f313de09444fb406b815e02ac33980a30296058c951806b094a15543c38e3f0c0623ac34a90c10b4a133c847406b8146052c9518163015e02ac33982e100d6116c31c92db1fd2402c7d5830707da24948d7865f0c5638f47f3406ba54603dc1fe92df20462f8c2d0849502b608c4223832f055e01ac43d885d0ae239043178c3080d717ec84e852f00d6217a157c8751162216c31984648463214c428884f0bfa112415286330ae21d9a0adc833106a20a484e88308297028c1d280a3015e02ac33982e10b42052c22d900b1d6a162c0ad8231055e21047778be311ae128c41d88390eae20f2157c58b05423bbc94b8be311ae128c1de82af0ae2084c1cd42af90ca216c42785fd1d1647846274231906215c450282158e8633820adc8771dde2f8c46b84a30792214c2998822829716840ad82152552210c43a82a1029508560af837482b720cc4138831106a0aa474c40a3815608540ad80a30c3a43947218a9510ea2b6410bc317188508560ad80a3015e02ac33982e105e608543be877b0fea1fa43f3845b0c723fa410b82a120de0af42f792811dda1fb210ac0af05e602ac25283cd02b6028c04b84ab0f7a08c410a88411086116c31c8fe905820db210ac08f120e02ac05783bd05e6129433984ab0d862b4416082bd1fc2124c565821523fe1a3c6a390a1240237e456d84ed09fa142427c8a9b04a620ca10ac87510b60eb4805415b815e02ac0ad80a3012e0b8430e82150fee1fcc3f382af0fc90856055861d1b35056e05180af05c20bcc252815b0fd21fcc15482170c660bf437586ef1bca1c9475d87eb24664bb40ac415b815e0bcc0518097011e056c420882704420a941188acd23fe1a3c9478adb0bf620f20adc08f0146025c10b8fc88147056c055926d042a390c30e8dcf0fea217443d858b078a028c3e842158156056c93680b1015e0bcc1e683bd042a0d0436188430f2239f21a0d26d01621dec73e87f4842b49b4058885d0f3239f20adc641015649b4057815b05ea187405682150fee4b049768579168a32645a442158156056c720842d24da02b46e7861d05ea19040588097015e19cc10a8e4b0986131c31384810b9e174c2e5880313c20d9c1a091b10a21085604780ad012e0c5c976820714bd056e055821524da02bc17987e910763d2c37b83850c66028c41c8fc5089e0d1c0ad4215815649b405782e105f20bcc15483cd077a085486687ec842b0874976821486c72ee474140af85de02ba17dc32f093a1a02057c0af05f642941b180ab0732364c7d583ed1bbe11fc8058e3d0aa50f26434887710a6217c22383471d16105479b439985d602bc17d836306ea01147c2887486eb21147ee887a86c7168417dc2fb152a161417580af0f7a2c8a17dc0ab24da02bc976926e815f0bbc057427d854e0aa441040af82be0bac0578585152a1ef491340af82be09f4055926d016219cc04b80ad08ba0bec6c9900b015e13c42e781730ef61e541e4879885f70bac055926d25da09f417082fb06c621ec42f87f7166e214a17dc8430fd220e441d86f708d509f6055827d0a9a364a13ec0ab07e249b417082eb012e02b417d836325c61fa413e883a86c7230437687071ca6342484c8475243d0bee056885f0fee1f1c13ec3c5011e298a135c2331a9d085617d86c5117902be7b28e3b04fa09ac74a40ab81560d8c057821510fe128470c8fab1c960ef407b8c55106e17f41ba885525d2313c38f870907321fe48af83ed10f23e044304399842a02bc70c8e4b01ee02ac1b1887f18aa20dc2fe837510aa313c38f870925d23eac1de839886eb085405592df0ff23864476886101420e141b1887f1c1a21e4250870c86c70bb410a40ab815602bc10a82e106ea0d8c2ac8fab1c9638fc07b85ab0cfe1634057821501560dd41b1855905c23eac71f85ab1c9603dc19782b51b6e161454a8dae8cff377c24a8e4b1f560ef471f87f707da2a5437345ab877a1fac429884f07da198c57c8c1d109116362c683ed0b5620c4903882a8b1b16ac3f3455986c60dd410a82ed02c61fdc3f98c55094216321b1c375015602bc10a92db0fd61abc0b082b901ee3eac59283fd088e0ef43f6863506c60d1c39185f117ad0dd605580af042a38647d58e4b1bbe0ef407b84950ab219fc1ba8a65109e474441443758ab20dd233fc559042a02bc70c8e4b1c7e02ac73782b913fa02cc04b8585152a37aa2acc215015e386472580f71f560ef405585590cfe)) (q (ReplayFast.packedGroup 6 0x137400a80a9188a0eec6e883eb0b46469c31c812b0cc12cfe2318e17193d2b6656c8b9519ee07446ae4b3587ea3ada591ce3705fd257e92b8bce86df111424b84b70e761bd4113895f06de0c0a38bc445092e1c5a18fc06b063d2c760c481ac95f311143688f3a95ef17c433d8fb095e70aa47674adb8dd61bcc3878e8d22b52b665ca81c303ba3492568c87705ca20c2548c57510d92a0e93d8a83196607446354a838392078c6924a5594aa065c66f4087810e294a29ac813105e20dc4138833105212641e8853494ff27b455681b11619260e4c1896e93b325bc4ec89229007200c0f181e11521200e53f81e7179514462aa8ad90afa2b440158a83039229fc95581810a22200a56cc69701fe14449554ad18aaa025a537c1c314de10245604acd83b6073c5be840919dd2b2e96c81c317e12afe5e78c2f03822fda177d1b102fa43c4757803b05dd2abe55781d503c63012557cbbb03ba2f2a54dc1e71ab90bbe55480ef191a44fc17781db03be30a2532d0f114c92a265428a8903aa29fa504cbf9036e2822543c1d319ed29962c68abe8c9f43946214235846a44243274a59995e36540f08b0c924f037c955892703ca435462341e5979e310c0f28a96924f155c61092ab187e2f3c12f8880871f111424d85f5124e198c3188fb7234a41b43b8853d071e05ea493cead10a920460d3897518f120161eb881e87c3083c49340cd87c2033440283d3102118ee31d8fbe949f358c7804a2b88ae323a509d039103928162338e9a940321e4436907b10e9237631a8a0117450f861ec83e107aa23720d6ccd1145606b462b4a03871e469238bc5710e2e439a500c4671b9927fe4ed89cb081224c24fbcf79106d27ce14a8101051d27be32c85a900ee28424f1c5f1052126b66578d7d035a2952492c09f124925fe7ba87770dae3a0a3ccc4630f32196432d913d0c95258e732858f0eea1d242cb4925967e2cd40ca8b2e91d7068c5e848db885610fc0a246658c6217d43328fb691b346a440c41a99a8206a450081b717910d461da83b706a2388a468c97524c5064e0c988d124b24ab2458c8211162207246bc8251046204c8e8881e91ab063476c805b099e18ec807865691a72964527840913fd064e4688a21032628aa468ca4124b231f2467c7f90fda4bb45a348c18ae221fa45ec4d3047d00460c6818b09b6004411f48b59d423992372c6631cc218d43728772916341ec41248af87ae21d20d5c19f140506a66a081ab0352283a44bcd631b61225611f8c809103220444388b50a6622ba448c295052209d495346c987ae1b2489a90f4911f2ef41238bbe8fa302bc3e84861952e0c4457f485b8022258a401c115027a00d401982948fa30acc5094799a10601dc09e478781be04f2259c0af185901a62598fa500d11dae04b8adc8ecf137427185a318cd159672985648ecb425478391528ebf046415b8619224637bc14a475782ea05bc147474b803e0c9c8a5811c8e3f43ec60a470d9842305414b8be082a7001400881528e1327b457781b916191bde11f915120ed15a62f884a71e9d080e2b48bcc83ff080c0ff46ed86323b2a373c18919b11b165868aef0c862c52361cb9f1af107ae01d81ea8d6702bc704468b815e1a2a17dc3bf05f51abe46c88da87c302cc1f043f989460fe234ac6ad25511a060578c988cff02bc5434603883232822fec0af20e50a460578290852b02bc14a428f815e0a3a146c0af05190bce05782f28bdf19a42f745cf815e25fa2d5c06b0d6516360578dfe88f302bc23c45598ace2dca2a9c201112114fe0578f2c8a230a048a244f1880a40da235c1a52049119605790fc882b02bc69141478cee051a1e4c25f17690da62aa8dc285df278c55742eb95ee3122157c2ed1935056e84889ac815f0bbc05741418a9a3d12057c06b015e050443840af82b60504057887e82b70b840ad8e371181056e157814182b601ac057814110e5056e0a082eb05c2056c10291b482b701ac41f4141815e0b8424d83690792050443e844d099105061e482f9015e0da424d806b05c205040b287f91e62056c222886a82830da405782b702820b8420a886b0232448c688832d10aa15e422583d124c22ea43984415815e0f241b482e11ce60a9c41243c9815e0da4175884686d3126c170857906d10d060c681a685fb43fc5ee8d45164d0a265ee90c321fd0a1e62e8c691b75087e3b28f590ed5086e56481e518d50506035814110e20504057806b10e60bac0a0806b107e305c4364141815e050443f82eb02820b843a588448283050410f82870cc639843bc86f50eee3a34170821b05523e72143c66305c23a4210fc0af10f205041708c94843721d48c7808110c905061758841015e211c331849b05c215cc7c68e670ec902be0a08341015e050410d806b0f421e8c3a0421b8436050403582e1192a21b20a0c0af0c72086c17c806b05c2118c15b821f050e48748c78e710512050465387410f3a41d43c4421f84360b8417e8877043e3aa4180839b88d2472a17ec2e1040a3aa423a8af28527126c109853e84370bac10d806b015e118c15b8639243a39c414482870282329c3c88740850f002c006874084370bf4035829311a2223c10d8639095e08b4143421b80d60a4c44788cf0436234c2b98ecd08290e665c78d4d0812356a149c29311aa) (ReplayFast.packedGroup 6 0x54e26790dc803f40c4375400f85da007c007814f809a048e878817d00762aa206dc18b20824232058c075236222042ab8c64801f19b400f82ed001e434c0a78736801f0bb400f800f02ba0c3495580b101be08d2058d2ab10261d0c0d6400f801a05740b8818b12ea004400782d5061a054c09e401f8aaa007c05880eb0a26187429180da8163144c2aa80b11bce187406dc831106e1d0c2c78ce2816305741768555003e02c433685130ed2412403f808912224494673813d0e860c3466c40b1a09237c400b80890cda02c409e8ce708ae464c89240b18cda0c3437b82d8803f1da42aa82ed02ba0e4c00f80b11542032e8aa80ee8163144c3b4807f037e134426c85510e4e204a00fc15d05da0e4c3b4855500ea155c4408ce9154d006e41784a5253611740af89b91176130479e83ed106e20cc414882b207620c200acc931af2072467f400d801a036c88687a30c3a1ecc83d86f0801b00343d387930656036c00a80b1095a006c333912502921f6c378401b801a1e4c3d382130f261ecc00a80db0de210643b6878e801b005406d84a70de202c42568327065610041949235001a155415591f30f46162c2268499008a12dc22b872f082e39b409184430c5e006c23a86a30f65006e0588015246a00343d186f1089a126425b872f1bca2b1c04e8156801b079400f80af01b6032c006801b012602c400a923509aa060c1768165144d079600f80db002a02c4256832b058e27e200fc01b09c606fc006801b0126079400f88c283cb003400d80db01260054301816681b7036c27184d50b0e44643d18015064e01ac3428b4681b71ebc378844d09c6135488c858701b61e9c87387330e4a3d8c3c540db89361bc422680b106de0ef41f784b50efa1cc411c901c81b30bf418b81e48197005425383270d1e143a00fc4d5099613aa00ac01f09ce036c26a82210c46137428887ab002a153c87b8dc0802b007c06d801501620f94908401f802a02c45f1801501620fac622401589661e4c11087af0196005428887a30aca113463383bd1c5e12d200ac0150162166c11080db0b16032c3d1856509ce135431183270a221ecc6d98a030a3900563d180cb089a00542c583df0f4e084c27a8596802b08843d78f0118ce12cc065801501b2011200ac0db044212cc3d1856501961354271857f09ce188c006801f003600543c085f3064e17d46d98dc51e02027463383bd0ae20e54453878281971e8c06d822101620c9c27184d50faa1f8422280cb0afe1f747c590e70ae2084c39a8daf0e920cbc2cb87d30b160fa452740cb8f46036c3ea844504421f84058832b0e061e141ec92610e5e1cec73686c70e963c0437d809d0fa6032c3dc474b81b602c42c5859b1e061f8a381c0db23e6329c2c58df70fc51bc606d87aa8acb088424b849b0fad144611080db001a007c00d80150f5e1eac2fa85f289d7176463344b38f460f7c25984eb0ae61e9a275c51109c6135411084b30b02139c06d84d50442188c058832b09c60ca400d84eb1b8a44843dd80af037e2b62288c4b309c6135411085810036003404a83df0af213ae27380db09aa088431184e300362c446e287bb015e36640e781bf1a4912ce1ef84e709aa13ac25991eb1b9d12ce07b8e690f650f7e11087ae86df0c9c5ba422186de088406d87b30f5641ec3d1436f84420dbc699889686df48e4058422184421e8c00f8015001a006c2f9861d0f26020439d86f501b61eac4bc920d0f4d0886058926d01b608842d585f1001a007c00d80150f4e1eac2f987030f2d0886252923281b7006c1ef84e309aa160c88c836f01b6390c1ef822101620c9c25987a30a2219e42b287930f4e466c1eb82131a9e355419783e90f2d159628884b30f461e4c1958221065202c489082010cf20f7c19387a723360f5c82987350e92036c31c8f990b161bc42e1856f16ea0fa43c585330f2d036e1ef876707be088406d8db08a2312cc3d1879307be1e9c3d783d721ea1cec37a8f3b0f1512ce1108be301610f7e11089c30442467c3cb8221194e1ecc3d1844b23c63de21ddc1e318f90dbe0df800d09aa2aa447880af03050d9e56592bc84434b5c1dd836704420ae405884e309ba13540358b251c7e161c4768b47100e3dac3258c9e84430d9c11082b90776138c00d836f05c206fc288861d112d0dbe1dd84b306ce088415c83bb001a139c00f823f0e963b8c09e91bb12e21c32110c7af06ce0eec27184d50efa0f7c1b787a70b0215cc11090be87bf0d9c174878f1c862df21b7c77d0f4602c4231832713a61e5c1ef836705720dbc057802486df02c400684e7003e135411f878f0306476c3d990d918c21594398436789ce13ac26a836f16921e4c3be87af05420b945b992710f463c5c7fb87a706ce1eca5b9cb490f260dbc3d782e501620eec27184d500d62c943c087a70afe15c41198d3e96930dbc1dd80b109c613543be87af0f1e2d2459287a70afe3e0a5a4c01f002a003400d8327224617cc62087a286df0eec71f87a30cf202c43be87932336416c3d986391f363ea43d3836f0f1d0eee1dd816124e20c9c7218b4922962dca5a4c3bb02c24b5c5a48b7da4e20c9c8918b7381ee1ecc8c287a2969313542718587001a060c5a3831705f90eee1dd8164968f138c00d8b45837e059a1ddc46301620cac27183290036))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a92037cb1d1db226b403781af03622912037cf2f192500be017804b827602aa017c18b057204ec0258f95005e062c159804b1d5e2a8403f813b057248240df404b805e062c159876903160ae409d80db009603ec03a80790212325c0378d3c821304240ea81e31aad042665681dd18ed03ee0ae81a881b700bc0c582b90276057455380b10e4e323407740b180ea01e644288750a662142025c00d005e062c1598013027601fc02589a91dcd012e3938d47208500be017815d01b500be0c582b3024604ec15c8c5f1f2a3194175819f03160acc09182eb02d6317c84982b9027631943938199223a01d409980b10dc231642dd8b6f0bf22cb463a824d005e14140258079064a31b48a885e901f618a420381088443355c69e81e715ad062e0ae8323082a204209dc7d10276178417782208277178411483410b7a17cc177855502ba397c0c5813b16ee291c800413b82ba08a472f86ad0aaa28443938133027601cc07085e5143e1a0420d80f7095213ac271418ba082062a2f9c229060e20422dec5e105de16f22f0c2ef04520574532812285df08a40ae85f305de17cc1a085e08bf32b1463845e1845217841148eca8be708a40ae82bf06420d04289822902ba178485e8769058e1ab42aa85f31be2001c04280f501de0fbc2ea8133027629cc50f894d083603dc25489ff168517ce3b482888bc3417403f918d0a5233f486445bd82ba08a447443418452057415c8ee50f32118c54783408b470ba417188448b03379c0b3457f89c2134c30585868aeb178462f45658aca1e6c447456596c22d8c1228b588aa7141484f45518e722072259c4b3135d153e6e48c608a3b059428e8c208a470a8415188148a3b059438f451180d60b8441288231c9a207225ec9af12de09144d244b392de097c4ee429388c619720adcabb02b60a4c130825f1b9212f42598b6e89f726347b8892a89eb25bc49181d7133513ae0dd82871d2603dc51481c1196e32942048b7a89cf2c549708b0289c7349c5c384091a2d13766e48ba4839732dc0e58b1489ab0c5c10f44bd9b9208fc5bf8b850012097c8458b6c896b10a421c865a879323c455d868f02b60f241308c82896707145364417801a47e42c084e50ab63a5a200c40103924b92200cc9d039e2ab21c9c393193a2ab40f38cb2872716f40f1839287bf2afc5e781c917ed0e4e0f08b10865732a40f08b06834f200c8b3418584aa307a06cc0d919da069c2048cf281b3071c0e98a70815702ac05780d902fa001c0bf84d1256a0612185c3930616359412a8d7e86170e4c13082471ae1061632780ab8656036487280af062a0c2c5938d8101562ecc84181851b8a134c1248dc91ae502ae0578261048e37146b99215058602ac588430b862e0c54185832b07be262c57f43df83a6077c9588cf687272ec45cc824917410cae057883121ca08242ba8b26842f2a7469581d715c1036687280d9015e20c410b8575196635740e08d25057e369210bc0d9015e20c42ba90e5042d0366872839301b20cac649830719450cae1ef81cd03b20a241958cf687bf32cc1448d5d03823494195c2c3215a0cac67c40d98726439414f80d9012e057454c90ad19d204f21c9d0e5061208046d289b5194607341618d0e81b3439406c436f92a225a40e38954865709448808b9286532a745bd824714490c9e18a8a4285fb0c4c63042d99c3a154c63f8d3515da094c54f4293a0f22ae212bc5f904ae0f142fc8a6084af23941ec880a843b01ac74341a79a2a2b020b8ccff1b02074c577415b82b6426c63d40158396324a009c0150f1a069c8e38171034e126c10e82e10f1a004c15087a920363fdc80c844b0f6217c470987948487126c22684bc834f069c3d6421f97ee2f3c0e58a96843b069c3c681710f5a0b9410e87b10ce6095c8f7421d85ca05cc0b7821c834f05c410f81a724ba1ea210fc1710f1a1e7417184452035069e3c6816f02ea1844755929d034d087610f849b1f1a3dec2b7820118bd004e3c6817100260b9414987a48027004c3d641a782de05d400ecbcf182a094c623401380261e940b887b11c6e3cec3c44013802649740b840138f5205c40b7801d001600640ba80130f1a1e94093811d0be64944222849705c21f120b8c7a1002a01ac0d386730f1a095c0b8877b043a090a12bc17302ea052416e4243802a1e341508ef282e3057c0b842398bb2059a0d3c0150f621e840d3878d040208e43b687a90f1a01ac0b7817524a23a8c3088c0c84731eb4172866305423d5c73040938126059a0b8ce4b00d605bc00e800b02ea04740b884fa83cb28d450b41a78f4201ac11c4015802a1e420cac17302de424a0b8c4e909ae18ac71f8628802b00540f28015032a05bc0b887b5034e0c547e741a7832a1ed40b78171034d065600a816f04861e240bc8195062a2f0a121c243002a0c1c3c4816f1d49090e00a81e586260c5c0b881750e1906560b78c8a802b435c0ca817302de05d411c830d03ca005412b8243190d08e60b9816f009907960b9816f02ea32746b6804d048a0c346bc4195a1ae065417a87c0832b1a840f2883109ca05cc0b7817109be013418685a30f6a00542c78cb5032a338a0f2c17302de0794110c2290099079600c80130efe02a404f81e503121ed20f2c17302de05c45988b3303922caa0d6c6351a51) (ReplayFast.packedGroup 6 0x159c246861d000a1554054916d080e076c0f84407811e027c52f43cb87020bb42868181000e46046f888c287030f2c6f492dd0a12060401f841d000e444c17680f71be20e021e5cde925ba14240c0803f083a444c176866d01ee101c1e58311224d101e51b92dc86eb101c1ba8d56880f070c0ee8d1e871f03dc1b9c373071e076c0ee8b01161e102453c42af8cda464213dc2ed163609ec878869684f709ec58d82ed000e1a5c6f8826d16360aba1e5cb6514d6073c5f58b5d08122fd21c0c9e907022e344f381c517021024680438f8732079c5384381959a29bc538437583a233c21b9cb8d13ce077c5d38d870812365a1b6c76902450da65578c29178207645fd434f8ace01a2006c00d14450d060068f508673003447340bb801a02ea195c00d1d2d0c960069158860f003475842f5801a14da177c00d1cf50bae0068a50859f003474e429b801a1562149c00d1dd90a3e0068f4c84df00343584265801a0a6a131c00d0cdd096e0068f1c84b3003478d421b801a4a32104c00d082507ee0068e7c835f0034786418b801a4a2a0bbc00d223505ae00691d282bb00343a8413b801a40fa089c00d0e8104460068f528207003474040cb801a3b9a058c00d1c7101ce0068e3a80e3003476b406f801a0e02036c00d1bb901a600684ec80430034010404ba1be22a40e6821a805f127c915400f80de00bc034881f0c3a20947ba802f001e0ae4410804b00de113412d881e80d3012c00782b9056601bc017829f103e208c409882105d215cc24d806c8097003c15c806f005e012c03492df254603dc40f88231042427440b4069805e2072025c02f221a2072007c04b221a00bc40e800d00de01cc017804b0f12032c0078369104218cc40f867505da03dc24b844502ba3b041008069102e118403a8ec500e2236c35a8105004211dc058881920a60db4398852d0a7a3ff421740cb80960bb40ae82412556093c132827904c501ce025861d005e012c886881d00de207c41291b904b22082025c07300de00bc0ae80cb00d611747f985850f12208c02584a10cea235a065c07300de00bc40f8823103a2094104896280e701bc72182f500e6057418e8e41015e1104325863d1dd6249a039c15d05ea0c82037c07305720acc3568555005e01ba039c555005e440c03980af1046209440984a111c101ce039855501ee05741148e5f0d5a00bc879882110460e3c40e40a7857e0af466e407380e608a406580a708ae05749558675023222443108180814f05747088a43014e388483f40cb80e605741148e5f08ae1554065907f027a287c20d850522e614142c3856107bd032e03981190e7a057450683df04520afc939407382ba08a472f84570aaa0acc15c876100e6040c50f8111254a435420d850f026609bc23f848105be3e84065411184520c1c8a7410380e6115c1598761057215541148007022e040c6f8804c82071a0420d8339007a161c2b0828680e7115c159876105721554114807318be2a8403f80991c4200f420d80dba3ea4172039c45705661d840ae822900e6029e7088099148501ce15983070aaa115c3b0822902ba045c8a08289007a106c0818c430af248dc41a406f853e208c40e88131042126c2bc82e900db113459c404ba4e600340ae804b00da01bc07380df027a236c082811100424a5c06d406f801a01b407b804b045200bc0ae806f020a044401080a711b6036c96f89fd00e62a5440b83bd07da31341c2881881b708a410080f7005e208c40f881d01620dd44ca858f1042390c41240b1877a0f2c81e40a781d601d407b8229005e3f0c039c823103e205c2b8837280df03dc114802f02ba04f47718ec501d6029c366818122ee143414980b1104201bc402888500e62eba037c06f151a2eba058c15d027a03ac94b40a782ba069a037c89907a62282036c00d009608a40ae92a303f6115c08c8ef900ea03ac06f8891087e047c310802122e6029c35780da809700340ae92ab0096037c09e806d022600843a8807f0aea3fba036c15d01be04f40588105255600bc07b811d24ea047c0a284630c4e208464088350816220a025c15d2556069a017c06d005e0ae40ae8463027a192c0379165259100be0ae802f056601b4037813d04ea1234386402f809600bc01240b1a5463432017c02f02ee039c0b5806d00960574058846106f637641bf830d1ca20d3c006803d00261d448568fee816305ac058813b00f105de0b580b100da012c09d815d02ee37a439e8e511a0601e20bbca7f08020e4c0f08a2118d6069453b8c5682d7012c09d8eaf02d63e541c9416b82764824757804b1f2a042682e8a82816302c40848dff195d04260bb81e3223e46346de40fba31a28c2058cb0d03ce07846de90f1195d01b6025802f0276037c03a806d05660ae48d880b10aae296206dc0db086501ce6c581e7160901b601780d500e601d403680eb01be012c09d815d063a4a5c07d81a71bd245cc8d8850d1236324434b84a909de00340b990490ea20bd4167835109261abc4e640fb801a012c09d9201214216146a380fb0abe3d7c8b840fb805e04ec2c2911501d64a5c0ae804b063a035403a80df01f6141408482cb051e32040074109809600bc075929702ba0c7406a807501be04ec56186af076e0bd46b340fb899637b41db86af1585036e19581e303ce)) (q (ReplayFast.packedGroup 6 0x3f623f8d38805f198c7db87710ee614f4318824107fa112420685f50d4a00bc332838d0f96490c158857701fa0cc408386cf0dd214e428a842486a739242b48002867b135c0b784e50b0e317a11dc9810476070c0e88992847726240e389b683fb164c7e086a8839b14b477440f5929e26044db81cd12ad030e1ea88be817f10fc0908ae90769016602c83eb00d6412404b8f9f1a0e10ac1a9834b1fbe2ba41db85671bce001c19e80bf0b9a2dd205fc0970bca161c2848eca80b30fac02c90491a0e10ac0b08bee817b15e4275405987d601642e884e30aea021423e828480b348e402c84ed0a65016602c83eb119241248bb8d0706a62ba43f480bd14a6115c05f4059818602141f580f5015201647ec81be8377040c11d40f587d64a5a061c3eb20920edc6f380070a52374406185cd1f3e0cf45ba40c3818606ec8248dd110a60fac1db852901ea16f43fb40f582be03d20ddc1bb01860fac82483b71ba20ed4215843d03fa162c33182e7040a30420fed26d0b160fac035887f040a0b9c0fe887d1f3e3c54435857925d234ec2e68d8683fb0be493683010dd61b740fe92a90ff102fe05f89f48b7b084404f83d5167515d622e84be8ad3057c3f3455982be1f92061c3eb1fbe138c2158cc0817b02f406145378a6e2a240ed92b68a6f2a245fd81e1177514ce0358097154113b62b084fd0b0d0c9615b832489d71fdc3fa87f9005e1fba271c3b9076e10ac830445788ae2fcc52944b995ca091c53e44919592071c588446b952e310c0ef8c0888af2fcc567434f8a320d3a1e4c0e901ba0f22219c4331dbd0eb61d6838a885f0b1c2174433894e3432210c99d134e09144ad4407926a24fc122893a875f118c32b407180e2336a099c13314210e8e630820a826704cc39343058fde0f641e288de85ff261c10540c7908e211441f83a31075028e05180bd14a602fe05f80b913c902f605e84328147028c061cf5d018e030a17dc20b0d1e079217ac0af05750b7e6428fcd16d10a6606c881484a7082c057924712da094c4ed4269895a0eba11bc131003907960f28c87046e35d212dcda7194609a45d6423784d22e7206cc20b05420be417080d9046e096c179812720360bfc73984210dd63b6c785881a84b70b8410582a101b22c8c11b82f9015e004c1798e2d05fe39cc23486f310d63a341b284b907ae088a11bc20b05420364170922f046e0b84591887c846f08dc17080d9245e082c150901b05fe112c3758de502b202744288c2b197108de17080d9245e21d411b82e101b248bc10582a1060a1bcc74688af097108de170820b0542497a118c95b12ba016c62841498b160bea06cc2f501b20be417940d980d6036443982311f1e199c257820b054201ac170886f040a18cc2038f430dd61bbc0a48edb0e4a0a6411b82df2092449432688628463082c17c806b05c20bdc15e820516ce101c42c86eb1db608c4509886e8463082c057801300d6118c31c825b201a17bc2ce859f052602c48a38f390cae04c45488eaf045a1f6206cc20b05420be4057801300d608c417b82bd057e081422b825b024e218c116863f103a05e40c48c4b197e37ec58d858d258e43c406c445780d60814170846b041508c611884570402082c03582e108d721bc1b18fdd0fe1115e0358f8f10e50bd631a820b054248c2105c06b015e20bc10580af05ea115600787e685eb02bc176883505ea390c540883285eb003c17680af106a20dc8be87e68417082c0578826841702bc17082f5106e38dc105830085eb02bc22b883508aa20cc00982e108d61114225882d10520bd464a883088d702bc22b883509360b8449e820b8416204a22bc0af08aa20cc00982e11f1e0af4093825b105a30cc418445585c248ba219cbf31eba02d456a442f828e2bf21ccc92103b6266206cc0d90731106e279835d08d510565728a7d04aa2c52156cb931a5e09546b0429da05e161a111c223082621e414e905b01ed0a76111841310f212c4500800f0fe646e48be88768487115430c88908447210411181150486497443a424390f2088c1218115053a106482d8864853b21e41118243022a21dc8c78e6910c9090e1118115106221e420a8875048621dc156844d0c620a744448e310c920bfc432866d0ad110564188879082a3fdc43b441590f2088c08a8415164621e4111811505c219b424c918510ca129c7f64415854220c2111c8791fb61bac111881e866b128c0358eab0c22452c10e8697008219ac19a8a1e82f701ac308914b1a0a35ba08ac4150fe621b42098841253621dc0af8879022a20c47258b12822b4a6c43b815f08b6342c15b886502f6041408a8e45109e43a48eb871a82f70adc250813d103e01d473282a7109e1dc445a832f088e14f411b89e302f51056209886d0fe64aa443a441390da4434007887723421fca205c00f012d101e17191488797106c1c7438193020e040e181c112ad0e064c481c912a50abe0ee8b0a83e309ec0f883810a1a4604176802510c2073c5fb83111a1d09ee17683812216187c3098de30a1a00940f88181000e46046f8911706222a5c0f38c4283e309ec17683810a1a060400391732216187c3098de30c3a12341e5849115620abc25281f1241216a445841f18702143417683cb15621294012918115520604003910b0c3e184c6f18491055e) (ReplayFast.packedGroup 6 0x1da41368ef7098a473c2e988ce8407058404b806b034d018e059809702c2392c07b823d1ff201ac22e9023221a0acc24080110bf6018c1a98aab14f643c41b9406380222fbc05980971ff201ac18692e700c62dc442d820280c702cc056836b05d2018c05980ad013e27ec0f389de847b05847258b1b0c8201ac0c391f10472026c82e81a68137059c04d8c5e84734a948ee418780d622ec7d68097030e085611c88c2830f3d2473184a50ad62ac46f88687011233aa09bc5610a12161a07fc50d07f247c4644409583a22c42042c4011591016e25284ab15623db4505404f801e08ba008c20b009e0044878817d02fe37fc00384d1037e13ba008c2150166025c105804f042a00447fc805b034e0044027805280b702cc10588c3154237c40428b7113c1014e22e92e6809f0bac0b0801186da016c10a80b304160dc416a801107be02542f682db091e054402780ff0bb21734142818717c1013e02d820b06e20b5404a85ed05b60544242821505d617ac72085e9047a136c1ef80111e56434c059801306321a644098a83105e2c742ec85cd05f20f0409b876f009e3d9c029409588aa082c02d837105aa0f7c857866d0cee02542c38166812b082c02d837105aa08fc0048017042a02cc04a44558416016c1b882d5042a02cc269823f002e002404a82eb09a6115418c805b06e2082c857866d0ce60b541ef90d302ce194c86a850705f220ba22ac20b00b60dc416a823f07be0854059809104690f7e0be817f001222f21b8c2eb00b6082c188837121e237fc277437185d60c4402d83de86db082c02d814e85f3143c1e0405b86da0be4175846f05720854059820b00b641741b886bd09c2002401c823f1dee445c479846680b70bac237805b0ed20c6417c820b034d016e17c82eb08de082c02d8dfb163637fc39e845480b70be4105805b15410db610a82eb1026086417c846f04160c3c1868d4306da2aba17cc2eb08de0ae410a82f91106221c22683a885f3144c175846f21e20be409a831903250be610a821908de43c48c682eb0416491417c8a9688df144c3b4846f22aa204c492821488df016c3b4820b0725016e02d821488cf0f04417445586e64a841e543e79be2001c84543c185d603dc459844513ed0d0e6a18a9b15b90be60f08743176d00de883854d07ce117c72a803711360d0a175c01b104d0b5e2cd8338842b006c22a882682af0f047bf410785720baa02dc0b3012d006e00d87e724320a9c409401b803620cc17c804524ba11ba00dc01b1062041c8ed882b014a204c00f862c8037055c02d801b1069016e0ab882f0166119c33c8157105e16b408384af08b63ad42b889d700b608520abc2d7020e055c0fa87350e92162c1eb872f1bca004c10582130b86165c2b788350d2e181430790db027620aa0abc0b3020e19cc0ab882f2016119e41985691fb9055e0ab82d7a4ba20ca0abd27d020f20dc083883102ae0b5c41483dd0b1e401216bc157020e20c441b82d711ba1f9a16bc1071062055c16b83878e5e07d216bc107106220dc8189051200602747a0882a82af20dc0ab88351cca1de437a810710623cec40941578036041c41887e712fe20da083c83702ae20bc0bd802f10520f54059820b249a20ac02c83eb1f3e20b45bc810682af20dc0ab809f014a1f9c41582d7106a3f1c41983870e5e498422590bb10510e1e7ed883685af20dc0ab809f0fce029441583ef013a38dc17c84b100260b5c39790031832162c1818f09076e0a7c1c382eb0a690b5e009820b010220b444d888d1065055e009820b20621cbc0408495105a20d444d88331e4e11a423382d702ad12567e08fb48163403479c863b0b3a02c20fac499251100be2ff802e837713a40dd4187830e07d220dc027083511be0af882e88af003c954434f82e60d3a21fc757002505d60ba85e900d110663338e27237a096480586391e69103618986da83d314840f443fd8eae14fa1c6c8ef04450d4e91e9007202e2a8210ec32f0e0a1c6c89b8c4e820f484c6d6808d247a0e32017c21d020e0d4c172802f16be233415b882a805f041c1a982e5043a16b41fe885710ba00bc41543fd820e198c769847d07e205ec05982f9203e07e42c5827d0d4d0e36803816686a7087408386631da6125423e83f102f602cc17c8b6b06a6407c0fc91b286a7215c948885c843b06b40bd410787e23d2c0bd810710be0f1442f80b31b39041e7a5817b119a041c90c419588b601ac7ef8613043a1a5c04b85d9032905ee2d083fd07d61fb41f887eb068e0d4c20682b70fce05ec7fb87f682f71fac0bd87ef088e0e32206c5a10ef60d4c22d806b151e10643fb84a5043a1814307840c883316841fe83f10fd60fac5f687ec87fb16841a9845b09563ef423d86a105f2016c17b86e70fc90f3691e9007202e0cec2688b4486a71684215806b095610643f383530fee129491c83cd0cda025c171869b137a36142ec83fc883310ac2d684190fee3edc3b98725087e128c8718ed30be21fac2279220887f1fdc01787ee883301ac25584a51e96106491c83cd241619b43f587ef012e1a6c19785d91b3e272c1fe442b8b421fd210ec45b00d6087434b8f110cd20a3a212c5d91a9d103614781110d350ff684b88c2871b0e34237846d1d350e3631a84251da90cc604f80a51019041e43d82b11045))) (q (q (ReplayFast.packedGroup 6 0xdf4300837680f707440e78918805303340148281086a376c014850d22e5016e2ea91388053016c0148431084e460c2f3837c80b700a489780cd015e444c11d4029819a02bc1ab816f0862109c086837d06f201ec02d8029120e03a47ad85d52272417c48e402983de00a202dc427086204341be850306f2033405785db00b6272448f89bb072a04744ea405b80f60ffc06680af01ee109c218810d06f20df42ed824106ae041c02d85030b0a047433c8f95125a04044d8410791f6245c07485850cf23e54080c6410e9d03a61ff847b09121a7448c810710d101ee2138431021a0df42818379019a043c27d85db020203a40668427086204341be850306f2043c27d85db015e01ec08e80fe820302bc03d891f023a040447b411d9bda073c4c0410f8402043a086d1150219043e08e81ef123d00a61208907132e24ac4c6833300521be4365810e823b13ec0f780e8821b033405780fe820f041c1ca89c90cf626c2083c90f0cf6247a080c9c9072a247a07fc48908f61a74080807b11ee03fc0f3891e82030ffc434883d0af20b9c4db40ff80f623dc0f380e991f6102448b40cda3620332067cccf0cbd033621384311d5e0df2044c8fb123e09544854085925e275412a899e80b7016c076823280b723f44a383951285014e34d900e809f03fc50d401d803a058400e805b06320c5c029804f004a073c04280830112291c2c285d70bb2063467f8d211a3a32f40d180ce8113007402d840b009e0c5c1b54085803a016c18b804f081608a41b5858480b7016c87880848107023c3f8405b8816013c05788c280a7013c205805b0112014c2e6855b0b0e0bb44614053803a102c041831515de014c02d8083015e060c00482ed254a271c105840b047e12e2041c40b009e230c205804f00a6022400e831706320c44114805b03e2161c0c08005000e03342af85d70bb20b548e686c52482020c91f833114d103366299056811302ac027801d0816022418888c28113102c57f4053809e00742058053010b102c027828680b71424027840b050e1424027801d0816014e18b8084809f013c0b0801c809f158400e840b00a60c541768a73062e013c2c3405380a61584284827b0b0d014e066801d00a615840b9840b02020c642e691550bae176418890491be20edc044805b020e19b457f92cb01d21a3408681e1137a26fc249410d92da25bc249405b8816161c282805b01d20cc49658a688203102c76540ff920e075448040cd80a6102c89c8ecb0ac2161430e85830a0a13f489c8d47003a102c18c915501fe016c07492cb1c4646640668b0881d31b0c36281e1192632dc043c643195d014e2b0801d0816043428484fd0a0a141c080808700a60bb430e85551d960c648aa80e901da03fc36186c506a20dec0f086af1955014e2b08053021904062b0810d0a120074205811d0b0a08a40808652823b142417686ed0ca504362c185550b0d021e02985550c3a0074176850709fa142420580ff1d96455407480ed07220dec1a886af010e2082029c509003a102c2c2822900a6040618a8eca80a708a4282804f8a123b2c10582c318c100ae12b89f302023204008401d8056158402785870a0a1424029820b05860072029c02b0ac2013c2c38509081614dc0158561009e161c28284fd0a121614952840b040208a42e691550bb241246f883b7002e0224029847f047204740864239881a194a08ed2c3152e44c4922405380a600ac02785610b0e141c282850e821b4b2c22a40538056013c2c280530ac2161c20585cd1b9e37c41c882010a0e141427e8509021a194c54988b0821b03dc00b8007248a0c7c159811c80b70ae432940538056158402785870b0a102c02985090a6d013e015805b015644e4205804f1d95016e02d82b3005615840df808b01120bb4003857d03020044127810d04720b4c83e410d849e00ac2b081bf000e03dc4ac8ce70219093e0158561037e022c044805b05da001c2be8181002e102c34382391d961a34343830d216217a42068270847305cc205857f224a0a3c21c8437121217342eb85130a55016e176802b0c3a0c8c18e827b0bae016c16585131526093c008867f116100ae01583f9081608e211ac3d907a21faa015c3f9081608d4284818108160fe4952840106460dc41b6840b045247040158b9688ab0cc452d4401880214240c0800904da08fa200c2d5061a230a1fcc3f90782102c26a43f98782102c47443c1815e43c21b8c55b08160db42e688e90a12161c2aa92ba86db02ac2c2840b06d707c488741198232465212bc2950e5a0042066c3bd04ae374c0664353900221b41ed87fe863f2f140f08a6a85f307c435c4285978e30d40f18c24847b08f40e881e318c508f668d81c9195108e60f88234840714249644187811e1fda07fc5850abe45c42828582817b01ac252919680c705840358063064608a404b80bd01fe4b0c2eb81a681ff02f40b0806b00c60c8c07f85d7258503fe0b0806b00c60c8c05e8229012e3fe432092c31e46140c64484ee817b05840358063064608a404b8ff91c96190405e81f101fe08e427740bd82c201ac03183230452025c7258641030e08e41c94063801e018c0b08e4b040608f418f80bc847b08f476340bd8c8202f43fb420382c2014c0358161012e13bc0358161061a018c02c80ad0406) (ReplayFast.packedGroup 6 0x12042518e272016011c3048617027601945508c5f00fe0b2c6e382b70519019631c90550502197c1fd82dc808f0064885804680a744f40674047814603f4016847f2016128c22d81e91c4e390c036801900e601ac5508c5f00fe47b476e8dc711c60b2c48a9229031e011c27f8e02808f1c9c40a9251003500b6051845b00d612fc023802d1542317c03f927d075a030a016d27d08b618e4016865f008e12fc6ef8053025609a2029c45b0c7200b432f80190502028c035807300da03f402380531552143425790150c5619cc19b40538ad6030a016c02d22160062016c0190caa002c286860900d6116c05184bf051600b482c8068805b1364338832b005a0d3c554803b0412050a023c019001601cc0358065008e412c049802903d9011e05180190c72116c035865f008e0a0402940479332116c03686390cbe390c039810111f2011c10987fa820304d46ef40fd80d64762061c2cd1fd1028e22d8639228e01cc20b8ffb2019013e0278a1b03b607844a9406d96ae2f8c22d807325363ad40518019001618e40358eef0902336c80a81530c560adc32f863b069e317c82a806c8147116c03980a31d6a38fc07691ac814701ac8ec807301463eac0b1822c814701cc31c845b00d6039c07683f307da377c23f900b202a054c051865f0c760d3c7b5816681470fb40768ddf08fe402c725801900e640540a982b70c550066039845b09f20064061847f201638f405184c7214a09ca051c0c308fe402c0518e2709f238f4251806b0032116c03985ab1d6a18e407680e301fa152c14d8167200e2dd207fc715075503f67b08b748187028c00c845b1f76377a051c63919b601ac27c91af0032116c03985ab1d6a028c62f8aa903da030c79e826d01f9028e27c80730032159c28c8be30b49024e2b3855b18bd0066049801909f201cc0358673201606440f68aa10a52317a049d1af00e6024c23f889f1bbd024e7038e26803346bc27c800b00e6152c1378e070c7201cc27c854b0a8a002c0bb826f06560a6c8d7845b0b563ad40358c5f1552030c00c826d01fa377a00cc07309f2002c0bb91af0a9609bc18782330a8a0cac22d85ab1d6a18e4035829b18be0adc061400b80e6116c035816f02e6004c00c80931d6a059c62f800b01c64292049c6130b550066009817302de01cc22d806b0e16028c75a8c5e801705cc0b7800b00323ad404940a380261c2c035845b00e61eb43d2817302de002c26b86390f2a028c75a833f0236059c3ce857107a60cbc0738da88147116c03982330026137c31c82b50cc1026e3e382e525c501ce7218073029a49b42d0809b00221fa43f681f916cd01ce051809b08b601cc00984190b421fda039d27d0b2a166431c902d03761eb403940a38cf2390c05182e5002216840804073820601cc27c40a3813616843f4409b8166026c05180ff0cf20b94080801a81ff18e4083845b01fe3c54059926d013e02b40878b4c8147028c31c810708b603fc78a80b324da01ac04f80ad1682043e73781fb205a004a051c09b016619e4080801104220d8a04dc09b0cf202cc0518101a4fa01ac2cc8595021e04042e8811302e60cf2080c45b00d613e40809010821f165431c845b228e161a051c09b0cf2041c059926d0c72116c03584af002219cc93e80ad0b32165408785c90b9a172c8a384f920223ef47d5900f02ea12040988135027223d416e88e3146e028a087c0b324da390c97180ad013619e431c810708b603fc78a810f023a23245a68a69072a2d5208ec09b0cf2043c05980111fd201ac08e8aa100fe0b2c6e39250823b49f42cc926d0022004c083863908b601ac2579067043613e480884f122a204c4928410fa4fa16640098107016649b431c845b00d612bc087816718be238c833821b0ba60d548088fbd08f604e2087d27d0ce6004c08380ff00d6030c554821b0ba613e47de90551a71030e90a8d8309f1026e083926d0c72116c04d80130ce6106472180c30f3e231204dc0b308b601ac0ca82b7022640440b781730f9a149404d41078c72384c769847f201616642ca8f6f1ce215341f8806b056e04c409a801106f637ec285817524a1040614081030032002c0b9809281ff18e42518973023635bc00982ee81d33fdc75f8fc7003611143fa918f0fdd033606c80cd04161fa417687f709362382066c06b0fe1022622d806b06322a8458d8de914f60f2a042cb5f07e20c64735407b8ace177a02fc029010a1adc042803b00f6418c823827500bd0216042802907fe1b3455e4085840601ec88a906280bf00ec0b7848b0912101421884350b9e0b740428df500fe134401091730d82017a03dc07b0b1a37fc136803b03021344042c48b0912417416e407b819a43c403d820b257e1cf404280e90416100c202823f011102162018405047e0212074c07b019a05f40038b9b09a2074c0df898080f7033487883ff080a014c792807a80a7122423d850d00a501ee06690f100f503362458489015e09fc136828100f628dc16e407b87fe00a436680fe805341ac066802904ea0a2c13f8431084e04341be9115019a02bc080807b03ce24a203dc0cd01d202bc4db810700f637d44c0410d8a060ff2083c0cd005209fc4d5827512ee267a080c0cd005202bc074827504fe243c485890d00f626046fa8297120903a621884272306)) (q (ReplayFast.packedGroup 6 0x2dc0358ecb0b42025a05bc011011201ac7be8dfb23623abc39e90f11bfe442c2d0822b0bbe048c1b98fd30fde02dc17182e9119501ee03d8aa8811302240bf801d00d6058420581a68113032c39e808900d6032c2868509001e025c11782728113022403580cb0a1a142434b8f7d001e018c0088dfb0e7a37fc07b92cb13ce0ba443d408980d6032c28685090a0637ec7be845b0cb207ac07b83df0e7a0dcc044830d1dee130a065c01d09a201ac084806b0725029e0be83428123076c586407d9a9e076c5814033815e43146c18282802f331c34b40098066005c23180af04f2454416182bd0012047c84080910d1e01f4053813f1545029e4d488f08123032c00b80af006645440049081023e0b0c13c82f31cf2024418b828680fb0bb434780af22a20b0c115809111e101de03581648093336c07780f9138900ce024803305720bca024c0af0026005c02491bd00660ae4231910b00ee082c0bc82f7031208c203bc2b90531012600b868f0c2200cc15c80af0092442c03e8ce71c4201da03ec20b05ee48da024c0170c0a183c01982b9015e004c257900d1f1e0a4c344868f0d2202bc16082bf221608b44788c5b0092124c03e838a809323c410589810b9e261412881c68067005c23180af0026082c019800f009212bc31c8c9f09fe09bc3398cdb05820afc71e80cd0c221a4434780b1237a158c885822d080a23c487780a6819b00cc065c00f05e50126019800f002e118c10580af22160bcc30886910d1e033402480cb1a1a085c66e40cb815e004c82e81cb037a10d420285cf0196050a024c017015e442c02440cd802e00cc00782f30c0a183c3478691015e442c231801300ee2a3c06682c7057e03c4489830681e3108410540cd8066003c057801722160bcc34782f7154501de1168288809312f4105403382b6005c057803300ee0bb4885804914ce033417f831719ce192c6e381bf193e175c51340cd88c6056c54780af00ee01240c68017221600cc0c885f1019a0bfa024c0af002e01dc885803308c6056c54780130c0e1854034806f003a03c409e8317009103c61ff80af0026045c20880f1062e0c240a2843b024205740a340f1841603c40de81bb1b8e240a078c8f118b62684882824506dd0126057801700ee442c105809700910336082820b00d603dc0668551043205e46378247143101de00b806b045200ce057801700ee082c01982ff025e07541848c0e809300740eb4033815e005c03b8191041600cc17680cd040e097409780f0806702bc00b80770416261c0578033115a04bc092846302b62a3c4c8801700ee06442f881ef009227bc28841ef880e082a0c8c15b002e118c0578013041601ac8de90110436098c0c5859b1c8607bc0b280ad0f3215940c889f084533e44841851d04150756057801700ee082c035851c832300cc0928017015e12bc31c8c9f09fe403c024415b841602ac11587bd0c3503c6105825d05e61a3c11c4017815e005c15c86591d5e487431b820b09ba02bc32c8eaf0745019611b8c60808f198c3b2401785e602bc00b83df0ed2163410580af21e21cf40ea4017802e0bb410580af0cda094c023817912de019415e82bf03ca08b4219828680cb082c02381791945011e1768298802f02bc00984631e22005c2bd857d051e011c2f7804305860af487c4017815e004c1b280650416005c68681e500e70af412d401780ca118c788801705da082c02582c303ca063414c813101e1019610580af0b1a43c41ef873d00e61da4032401788c602bc105921d0cb238cc31b80170e52153a00bc2ed041602bc7718143227a0bc4161823f0792005c0c8822b02b608a213dc6931bf109ce45b9007071d09c60ed89ea84d307740f389e484c323f449b81db128109260ed8938848f06846254185830a09245b4824718250926124826116c1008e2798022838f259c0e3895284ab02bc6e5824e830b302c0c28b62849f06fc3018ce6847725f42348a04810b02147fc415181c60142045c15100fa124c045804a8473290c7088dc6845332c44d042178456038c3c341ef81b21fa20f6c30b03da077c0f78b8a83af075c12e41ed83da1f7a0e2c011106105f65ee821700db077c0ed81c51b32349410592bf1b8a05f401f82c300d905f60ef81db1b3202bc0be421797ba124458881dd15f64afc10592c705861052104c17b0ff107ee2d182ea83af0ca40eb81d915d6091410b41ef83de09841238d2c83df2e441248b8883db07b4571824715d907b6130825515bd07a605582f283ab01cc032402386ba145c011853a83a70d746da40cd819a1fe20e5c66d03770afc161842e834b0adc94c9177052906560e58d26832311042168edd1b8e050a0c7c841078620ea0c1c5b703060f443ff41838ffa22620bbcb2901722a5a0b3c08f0fd1058e65581e11611054e43d82e7108505360158895002104ee6c081e715dd047615b8b3e81d31fdc07487f8823715347c9410f88fa15b2083d18100fe371c12b410188c60c92067c0070301030e15082a3054a224a051c56f1b19024e6578c57034a2882039c41503a63714036cd7304aa2eca032ccfb170e0954693404780260b3c1d7402386ba1cfc35f808f004500b60e78bf6803337143218dbc8017390c005806d00e608ca005c06d0032002c039845b00d6028c07e802d08fe) (ReplayFast.packedGroup 6 0x6200bcdff002d005600e810503e20054286918101b2022c188817e81b30054286910b230207c48e681051bd232248f8811902b60c4400c4015802a00fc4648018802b025c0828311063237a400b80d90522043408b8df5025e00520b0c161020906fe0df808a820b025c08280f0802b0054012417da226012a082ca9703ce073c6218a3717ed01960328412820305f456e40d9803a008c16580d90049017e00b827704da09d425a82430202017c00e802309520b448248fd482030414165815c802f0f7c87891b1004a3abc6fd8017004637d400a401782020c343b481168013002400b41c98012098203dc00900f5071e00487be83830024207404f8012013a0ddc009050900de0048036834f00241e641a580121602091c009024506860048220832b00248bc419180121a7a0c2c00904c905fe0048c5282eb00249054173801247520b5c00902d505c6004848282cf0024682415d8012230a0adc0091ded05460048af4829f002434c414d80122bc20a4c0091b11051e0048d3a828b002434d413f8012363a09dc00918bd04c600489bc824b002416d412180122f5208fc00917f5045e00482d4821f00246c8410980123652083c0091b090416004831a8203002400c908b000e37c40a740f983b6077c03f40f783b201fa07ac009029d03c60048c2c81d309a451f40db83ba0eea011c009004634da06ccda503ce2bfa065cd1d039e2c22060c009221d019e0bd8824804f00248a740158276005438481e701e2295a00ac02703ce338400a910b04ee0a5c6b9402796062c4458689ed156a13dc1ae802700cd022658181cf1a2d0216042808906b628cc0e18a408113353c0e18d16810b35540e18d1c80c70214065926d00c63d2c07e87eb001215bc3bd87ed04ca0ce40a487ee810b4434031c0630182022400e87f50fee021415a80210c32185c2bc833b25ee36ba060c0cb00161fd2031c0630182032e10487e88183018c93680c125da05646f281f90dd6231a060c0630fd100960048024815f002452440ab8012350a053c00919a902660048c9c812b3f9486d408781d21fc2041c4ff02e900d601a8991099e060203fc0091b3101de3ac91b680e7002476540698012100c1c081730ac201a2037c009195636440e48d1c809b0024026406b80122a0c294839280a30024613404b80120d9a01fc00915b100e604b803e8067002434b402180421962015c00906d1008600480332306008462f807f1c42095a010c0090066460c12b8039005610fc2a085470ba20144025807f00420024231810701c63fca028c00916b60532025c00901ea12d412b843f0202043c0378ede8087061c3e38a4b13be068452e4033806600fe00483928067151c0c0803f1d5e00cc71981a480670adc7574023804634940f38ac88047073c04a40198012029a00aca571b5e36f45888ce10032008a004c033041602bc06d82f300e60144035801500961a3c90180cb13060304630825f058a25b413d80090086021c06c8842809701440398033009501ae02880730066012c028813100e600cc0579203043d012e963804a802b00cc057817115de33fc901801480a301ac02880af21e201ac0398033043d01ae06d82f300ee1a3c10583c100d62e9203bc07300ee00cc057804b013237ec041405180660142039c58d00e601dc01980aa80e7036c179820b015e431434780730d1612cc098894a80e7036c179868f015e4314105807305f502ae0a880aa81b7003c03bc09701b601dc18b801d013101de03b80da81e306e46de40db812e00cc057805121e2087a055c0331d7a02ac87640cd97ee2f3c0e08c08819700cc14340c180660652055c0331d7a31cc8b740998066022e0be8d5d150e2b72036ca2911a60304273406b815e002415d4065819a36fc6de85b31ab100ce019806b0d660192035c01d006701ac10582c300da019401982fc80db0b2416380af209201b4957850d000e06fc27080090c4a18a43488ceb191d01b682482c9058e02bc0368691001233ac045807f20ba43048638098811701b4004869120920b2416382c3015e276489290c1037e339c10589330196022a036c2f3015e0bb4161806b06260c5c95f80090c4e0ffc164820b080e159420881ba80d702ac03586b301564afc0368288815701ac032406d80d6019403680af0012430482e406d87fe01b43488fa1218e10a40e5406d85e601ae00e800900d64afc144806b015e0bb406d406b80660b0c105806b064e0b62035c0330586082c85682f1062a0b7a019c065015e00cc757831300da3f4c035406d8bbe02aa035c06500660c541898465119211aa019c0af00ca0bb416182bf041601ac19081e900661cf40f6403380662322035c0650586082c18b92c703090196004806b0586082c17a818500ca0954179406b815e01940358dcb049e0bca035c065015e0f9c078808d1bf60b0c105806d055a01ac041c0ed16e901ae03280af07ce03c40368dfb05e6082c03582e1083a059c9598083018645fa078c0650586082c897841480cb0b0c105806503c903362da8d5d0b5e16e46af40cb8416268c4b68251126102f65a880d7186d02de03580b7235a032c05e869f042902f6065806b016e12948d684ab017a1764066804f1415033605b83e70179032e05b91ad08b642ac7a440b7816e02244e1822a816f)))) (q (q (q (ReplayFast.packedGroup 6 0x28e04a809b8c5a0122029c053250e21ba029c09b00a621d41f883f7000a49343fa405380a61fd48e287190db23a0a029c09b07e6014c002409b873e028c55b887d1e5211d404d40a38156028c2c580a5216a1c6436c92971d061fd2055c3c310ea0f1421540a3814621d404a82130b2202941e18da1017a354a051c0a51f3e0e14433849d015600141a383bf1af60cbc22387110e261c1c380839701460d82055c095014a3b4c23f86ab0c5e05643698e9f009209f4785409b814a3ca4962897b08e21b5421180fe813308340244095800e210a041c083231605b2041cc091872039c54b4077a03e0012032c66d0289014e04a83c6808b001c02240438cce46ac0098184800b001403b8065109e2154029800b10a21a5404c4005800a1fac041884d07c6010c42880ab2172214a021c083000a1fac42683e300ca089c02184ba8107019403b8855001621440418005800e01dc032885501362144005884d000a0bac3af884b015b2be4024400580ca02b44298005192902b604d88510157019403b8855024e212c005884d01021cec37a872f1bca1e5486d8e7f10920a7c23180b08137019422b8ef480ef02ac04d8f9700ed02ae03288530153012415386e4813701dc0af87eb12fe213c04c8851016e027c8168fe310a5026603280839de21faa03bc065109a014c03b884e803b10c42438945138200744c74065800e20e2029c00700a6214c77a885100ca0bac0008ff710a9019677a88510f2a019c77a885100ca1d7c4254065909a014c4298e6910a9014e77a884d0f2a21441b2849910963c84003844500ca0baa024c049103a014c76887e480a7020c40f804900a6209440e8499250e20647ed872f1ad23c9c40b90bb1041020e0248053104a207403bd1fd070d014e0248083103e014c40e821300ee0264222844b1036205c0938823093639dc3f283d703ea15c4943873510321d246114099800e01dc0298049103a020c40f821308c618e43c488b90f6e461c36887e510320a7c2918e570162006c41192610e5e1cd46f2874902aa056423a809d0132118c024881f103a485c40b875f07ba206c57b8716813318e42ce859f0206487203bc07700a5020e029878900ce01de410827d0092207424c844d096e1cec37a8de080cf044c0004053800e2052024c049094a014c77787e480a7001c033882500162084029881f102a089c03b40678092020c91c8007009212940419233102e019c1ea80b3102a207c113809910420cd440d8175065e09aa04cc007103e205c78f881480cf001c02484a5010648cc40b86a1102a12c403387e5022a0fb41e991ad1042155c2668db48107001c3508049094a205425888190106019c3f281151e7a3dcc40b4083800e02cc0fc8077800e02cc115808f0ed5014e0248f4b102e1e242d580fd030a0ce416b85f111b2206a024c007104601dc41288151cca1ddc36b80491d06019a024c07700922f8c0294077800e2054005882108ae3bc43f24053800e207c40a82131032208c4128663103e15c403b4049800e208c0248821104a198c40a87e5103e089473287790dea3bfc00d8d0b1036127c3ba87491cda18d41808efb074e3f442398819013a0f6c71a821d0b16375440b40499046001c40a80031de21562002c00710720b9442940018152004c2318639001612bc00891db24fa16642ca80011ce2404432d818b0b920bbc32d808309e200144c390ef05110016003865b0e5202ec8408053138a03cc7c840019fd249f405484630c72004c000865704b2172416581230275000602480b30caa001408480a9015604c4009846308320bbc93e859923b618e425785ad0c822354053812d033e02bc20d800102920d5c8134049800e001405481f901550016003801308c61064008800b23b602a47f482ef015a026c25788d50caa19cc31c8049025604d4002872701323b0c8ab91e51115001693e91db0026118c20c8639095e042c6fd850d000a2cd480788f508850126008800b0026118c20c91db01523fa417780ad013649f42ca85990c7202fc08580bb00a6012205fc0070026118c20c801123b602a47f482ef015a12bc46a895f0266026440a409b800e059404d40ad859641542a9813a8153004c23186390436195c32f927d0b9a2c6c035409b800e02b404d8b21049a092c58b90831631026600582e511464a1c44e408b800e08b2032c2e30991017e00380110576030c6494047800e07ea021c73b0dea231a018c3990261008e15b8c9e8043004c7d487a8803b035c1da400f9d5a099c7274007801e001a00bc027002b005400b80f70131005e06d839c802b02ac06d8d5c800f007401c81f11bd2041400b8015056a008c00383111bea201c0f5816100be00947218a37032a019408d80210a1a420c6448181006206f400280a908c604740a185db017e010c467809f0116033c11a92f1008e2162067ca6303ce2d3a045c1831b45010e02187c7030e060c5314065804600540f5808a800f019428181810046001c6f8807ba3060062032c023021a005c00a82b501b2007403d80650a2616a203dc017056a01ec32c81bf0a1a033a032c01d021a03640118017002a0ad46f4816f022e12c422d86590cbe1434167856700c9045e92583530f9d043600b8015056a169c8b940d9a25e008e00e801503d6008a045c2f9045e) (ReplayFast.packedGroup 6 0x217c0509033000a107c008401d808e00740358871001601647fc805310be001459b8045003501ae023801d0146026c00d800100d5026e051804720263bc442f91db00a501ae0b48c08808f007443b804710be01ac3a6887e80d7026c02980a3008e217c43b806b00360f3c4b58591241a433c375409b8146011c42f887700d6006c1e7800b10e225ac56d80ac80d7028c04d887110ee07d439d86f50159011e023801b00d6026c04e887081370074051800b0135027643b80a3008e006c04e8005015e1d7204ec3e9003a1d8a035c87710fe01ac051409b9fba014a023c04710fe25fc43b4047808e21c400580531de2028a023c8770f8607d200ec01d10fe18d404d815f0036027c4bf81fd008e21da04dc01d10fe028c4388e370135019e0af801a803b028c00e887102be002c00d8ef100a5007605187ad003a042c371401d803a12c402fc0b3019d007605184af0f5a006c92e805300ce18e443b854910be0f5c00e8005114a015e1538048803b028c7c383e906963b6402483a1003a0a9c09c8ccc808f016442f4043808e0092010c017026e0062006c043001a184c0108017242a0062021c00d0c26010c010801707ce0572021d113004e008600080be801b008404b8021017e00cc00b815d001a1bf41f340218066000400b911302ba00cc2bd857d02de0b3c00683ae802711840024011868e4022004c35f06b229340e88a2c8003012408b8057001200440c8800102f2017a004c0570026045c2d08021001249743d040098b42004c08b80570086008404e8049056217f410080090be218348f58f990c5e48b204ec44d0892218a02bc013022e168403f810705c6004410080570f4221cc85481af00a5015e02b80da8043014c0108cc7038d015e15b867e8027045c2d080490176030c0c4809d00fe025483d80ab00a602941b28013017a20f4002817500ae0cbc66b40aba0f605640298de500261cbc055409d8186045c0248667001202748de80530e3a40e208bc049022e0464339809d02b21b4c36a8e9f0dbe40e40ff80530b1649f204ec09d014a02f42cd926b0e55046608b807f00920254051818919b21b9424689751db2287208bc5a10092045c03f810705ce21fc4388e370c59045e2d0802505ce21c43d6810a822b35241ae8d5081e703cc8aa815c82270df4002410d87ae0f0c42c40ef802e44bc01f40cd88fe1574088829c816f03bc4f0801a80eb05f4066404f82ba13d40278a0a80c73cfc00240378696001200dc0b7006e1fe400d8063018a01ae7ed86eb015900de00d8063018a002c0298633241a0aa437586ef19a6379439287ed02b23aec04e8dd70009006e00d806b021a006c05b877b00ea03141b287ef0ff21fc470d87ed006e00140ba823525ee3ab46d685f1006608142124075821a19b400d87f90fe22e0c6fb80750fdd0436029916b003702dc3bd87f10036042e03380dba4ba014a00dc7f1019e006a056cf3b0091006e06280db015a006c150830307363bca056d25d00a63cc405687ee80ab15cc02a410588b20012081c3d300ed03163f98081810e040c4368223018a199c92e805300ea0202081c3a5018b031443b8087020621d4001815f24ba21b2081c2230016463c436808190ca02bc04040c5810e2b4401240b9a37e040c05c80c51679040e8228b52800f001c85340ff800e063a07ec00705d5031e00380c681ef001c0fb40db800e1ef206cc00708f1035e00382ba819f001c0b240c3800e1e4205fc007045502f6003883a8177001c41f40b7800e1fa2051c007108902560038846810f001c420407f800e0bda02cc00715ce168403f848108fe0164092407f87d615d2035c007010e1fa2016c02d152d004e2d6801302820712009c3f50a9a117c120801306ca01ac2bd857d06820d3465d837e80d709041fa854d0bba06440354079856e192c58f4075894e18440a7406180ea001202ac2e700fd014e051805310ba2f8c051805310ba02543fa821100aa0fac93680b710fa00bc002809f07aa35546d180d716a501560038233009221d404a87f50422028c22e805310ba12b41ed807901760f944c780551caa354409a81290a4e34c40d18cc480ab001c051809500a621743fa8211046621d41ed809f009202ec1f28b3b2382263c1a5845d095a02f403088091366128c2808e010a36407c1c48054817b1fd443a83db209d02ee4b0800480f3012460083e50aae01e460140b78146014c42e83eb2255028e43780a310ea07d439d86f5012a028c43a821304fa0c0a057c73b0dea026a051c00710de025405180b710ce02bc021887b093602ec002844b096e1cbc39d8de50dea05640f98153060102ee04a805310ba30ac04e801f013502be43780af10f902de4378445092e02dc7bc887c816f21bc040873b0dea1cc4383872f1bca125c22280a3012a014c42e80b710f6056404e809f03e630ac3fa8301000a0ec41e8832f1d5a0e0c89b40b780a621743d48f9b02d610f423e82ab07521fd2051c86f00a62174057887d016e30ac04e801f014502de43780af10fa02dc43780af10fa219c040872f1bca0564433800500a621742cd809d013e1fd41f783b107a20cbc1c481a71b5502de43780050896010c43d92610e5e37940ac809f0fea001c029885d07de0014021859b07a2054c09f40af9c6e028a055cd690009)) (q (ReplayFast.packedGroup 6 0x30e41ec83c50032007c00180bb006b016405e40038006014a00cc0090b5a014c0088019008a00d470085b0806b00440298019008a16b48a692950abe00d201cc5ad0071006600c8c3e806b00d461c810d0766419401b404581e213f427f8044806b30e426383d3020900ce0248033142a00d45f0819d181100ce01980351f9d00ce8bb8032808b310c33d8c46806b00cc4b880330a3e37f401980b723062342019ce8f006600d48898509008a32348b980b6806b0114897846a806701a401a806d00ba333c035805100de067c0198bda80df30ec019c67b00660042036d11500b901ae5ef819f1879017602e81b7035501765ec819d141d0146090819f00a100d60348c03006a44fc5e881991776011451b912f150a333c603811f180a19ec0088feb094e401c1ca8bfe806b25d40d4805d006a37a44078013022501a6035806918062fe40dc8975140d01ae035814b1836067c5e9406b980623ac5fc406980d206d4504819f151501a660d81b30336283c4ba8bd880c300dc00d8030809f0414027405b8052162202bc0370771013e01484c0805f00143908030803f021c062809f0422007c02b8302803700bc00d404d80c2006a025c3ed0035011e06a801a8003000400d402180120082022c075257100fe24c8156807b0024021403b8012161201cc3570aad00161bf800480630de4002402f87d20012016c45f000900ae0498a5503620322014c00507e6006a00ec3f1000900662988048802f083c02440098032007401f8009002e013a00ec03f003a0f9c07a4017802e025a00ec017012e03640164017803200fc00e8045002d007600c80290b76001400e80dd01ca00fc8c68085004900a600c802b005215142a18f94805300fc00c802b09fa00a401c802f01b243140b84029805201a2017c03f006200ba01cc019005613f401f811102de005a017c0091c1500ae00c801d0056039406e802f0b76259401e850714ea41a421b834d2252114c00480cd1c1500be00e802b01ba009401f80e5005e070c1bd8005003200e401d804706b6463468c4047a31a344a01dc0dd004a070c07d403981ba00940e180e506f6001401c835906be4634516403981ba03948c68a2e805f0dec002802f0072045451d403986b20d7c51c402f86f600e4002402b807e00ac004804f003100ae00c850922e600ac00c803f02ba00bc1fa9138805f006401f80f28057001400c8509007e180c8b986cd004a00bc03e835d005500e66a88a3d06b6352a017cd5901220422015ca4103b627b200ec03f005e012c017801d007e44bc015402f803a463401740318076005a017c03f009a444c00ec03f08d600fc004801d25720724505402d807e00240188a0b02b9007601f8025049223fa00cc00900c900561ec80ba80130064017802d094e0054803801d007201ac004800500da0d64023805b01f2051a036c1a101f20abc0a84009803a00542539007005a00e4004801908fa1294035846b01a60ef47e5810d0bca0202035c02d003a005425390070072002400c912f01ba012a004c3bd004a0dec002806b225e00241ba406b804a016c1ad80e904d209c202dc04701f2079c6a64039802a00b403d4019805a025c05f8018805b129c00a801d094a11f4346802d0036025c1ea8005017e006c80383bd02ba44e401c85e30df645dc101806d060900e60ae8fd3017100b62528015005a11f400e85090072011651b815c80730ef400084cb0102040c086402da226005600e84a508fa011400a80cf005a038c013402d818201cc8aa8001010204347e5802c802b0074252847d00720052022c017003a0ef4252847d008a016c0008081021a00b480f8fcb09963a2406a816706f5016e00d8097018245540bb4045803a129423e803980720ef40008081021a00b480f8fcb08ee03440d2402d87a6001200ec045003a016c01680ed011e006a016c01d004a079c0168c4280b70074016808d003100b6022801d011a016c016911500e61764075822e80b7011400e808d094e401c0b38073018217646f6402d803a00940f08045011a00b403980c11442455459780b5003603b4899402d803a00940e781db0d1a0114046867900d600b42ea805b1a8e349c4e78f6b1d5e19041ab820304821d3c5c3406b8112353c2ec9138805b007401281db0d1a011404684a7005a05746b08a411ab244e41ae800d000a014c1fa90eb256610247898c08805b142400e8025008a02342ec8ded017e03b40164045803a0234022810f03b6058c0658d550a1237d48aa84cb0f91011600e808d0f9e00fe05f802f8002022a00ec01d012e129c0178005202e00fc0728d6b01c201148978016808b025c07a804500f2014a01fcdad007e01ac0379183222a074c529406ba31a00fe0878db902e6078c8978caa805f00740178017225e444c01f402f812e129c00080e701be00bc4b2837b230613f46f6806e805f025c06f80e701c600bc1bd9183037500be04b802501ce401c01e8fa10479007601780bf003a00be0178100808f2b4c58081dd029900be01784a716120574039805b200e44e42848b0d16060fd4002835d22e627b2017d0e10035007610080828023011c00e887f1fb61cbc008887120f608ec029802f23920f4400d90bb000900be00e887f002221c4902823a8023007443f86350146011c02c817b005e) (ReplayFast.packedGroup 5 0xa7c01c8027009200f4815851f050201340c940178be20a7c000852d0046014c323875b0e9213fc0398039004e01d4024803d2056147c140801d0022020c1008033002a0ef400b401d8046000403c84ff00ea01bc038401780fa32cc6708057032e011c52b40018002008c14f80110092014c0428069005603f400b801f0049005e011800100920a7c2f8803d00d200ac31380fd0022014c04286470eb61d2403384a30b1228ac1de804b0382005c00e82e500b900ae140802a80d317c414f80110046014c02480850c8e1d4c73680011f6e035c1408069013e2acc523818c80d3008c06b80d922d2014c024808513a201a2000c0230be20a7c000803d8092083401e40018046013409a8000807b00440248053010a191c041800d0e8e0052011c03d0caa194401140598a0e01b40438076800301640004035806a000202ec05d00010146028800080fb01f400040398072000200bc017000101ee03d8000814b07d4000403b8076000203cc0790001028e1f0800081432bdc000409f9182000204ec6c90001026e81d8000812f39dc000407580ea0002049d09d000101ce0398000812322ac000406f80de0002047d1c5000101b60368000811b38d4000408b9e8e0002044cf8b0001021e8ae8000810b14c400040838ae20002040c3d3000101fe1eb800080ab16fc00040338b820002017c5c30001009e7028000804314bc000401d8b8a000200cc20f000100562e38000801b0f6c0004003800200ec02a4001801a000c04a8001002a06b405e4015801a00cc00e400d804e0054029800d0022008400180a910e500560138021000621cc00a8fb70031005600a8778804f00cc0008003013e458c03f8b4a804301240108053001a004424d8f190001008600091c90e76005637a8af30001000e00a801d0002017c33982111de230240298003201500760008ed101750056005805300023bc4000803322c6027c00a80bd16a62cdc00e4013802600ba000c0010042009c00080ee804f00040048027026e444c0ae40278002009a010c02102b9007e2fb82e50c8e0d2405d4007800e014a00ac015003d01f62d6838c8007000c00f400d801a007a03dc5ad01fd00ee2d6803a80f316b490440758b5a3802039c5ad1c3d01be2d6920e80db16b48fd406ba3ee0422034c45119b500c6009804d006101762c880bc80b3428c02940518b1e025201ac6bb01790006000801e800f09f4003401d803a007a00ac015078a00d2022c10500c100ce02c801e8007174c0248003006600b44a5894924ed00ce61c803307a6007a019cc3907aa000401940038066000c00cc0090021000e00c801f0002))) (q (q (ReplayFast.packedGroup 4 0x20f4012800f01f9000623180a50e6a1d243988e530c7201fc24c86790106000433e86830be2028470a81f30029001605d80a50e5e379403f8499000a30e404b8016802b14b404e4005802600540088083005a02ec052872f1bca017c00280178036436c05e4005809a1cd43a487310e0e02ec03f849900620014196852d072e00fc02a8383017a162c00b4015805a02ec052872f0e1e003404a863900fe126425780c3011e025c05e801b0162273409c8c38802702ec24c805301160122006c02b0026129433c800d08ba019c00c804f0982026c02580bc801b1a840288013094a003404c8065200615bc3a2802e80271a8402880110002020c33180151e061dd43a4801f00ce008c026802900b604f446d80310082004a011c06701022fa404880bd00a6012c7d540158022198c35080bb018e00548be80231be635a2011c04d004500ae05d807f0475009e0148c38804700b400d806100b2022200cc0111c7e014a00ac053004619e400a80831b0201cc02480851af9005602982a90176014c03f84a1010633d439a8749009200640428014804719e4000c023009200ec00880011db206240538ce50cf63382011c03b0002008c15b80428047014c0088049010a01aa00fc099011900760518048802f006c03b4001802e008c00084ff0be2) (ReplayFast.packedGroup 3 0x128c00c800e800f0e7c01a4005801a0254002800b00a618cc0048011000e01ec05e8015006a005e0338026802b003404a800b00a6024c00a883c800f001400b80070096019c2c44007800a005c004800d012a128c008800b00a6001c00cc5f10bee35dc07e40078016001a00bc00500120044250800d012a002c029883d01ee024c003800d012a002c0298633009a0114031832d039900561c284a10106113c01083470dfe0cb48d185f1001f19143a987550e46394c236867c800f001c01e40058026003c0024001814a1cbc6f2815502b211d4000400f817602943978de5001a02540aa815908ea000400881271f52)) (q (ReplayFast.packedGroup 2 0xc00380bb000a003404a800b017a00dc009849923ce1cd43a4807f00020044806858b0039002e94380ba800f001400680950016002402980110c66001c007807b017a005400b400f800a00240088007006e012c04080671871001e2508083001a025400580530c660d1400380bd006e113c0108093107a) (ReplayFast.packedGroup 0 0x90022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26672 : (runProg 6 (evenMask 217) (s26672,get4 s26672 0) p26672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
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
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h22 h23 h27 h38 h64 h76 h78 h79 h84 h87 h93 h102 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u86 := (R u22 Z1095 22)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u31 := (R u27 (R u23 (R u15 Z1589 15) 23) 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have good : Claims4 f s26672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4795 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1201,(R Z6764 u16 16),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7337 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2971⟩,⟨⟨(R u65 Z227 65),(R Z5343 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,(R Z6918 u16 16),Z1348,Z1348⟩,⟨(R u109 Z2317 109),Z7435,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z440 65),Z6042,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),Z7018,(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2551 113),Z7598,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3654⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z6446 u64 64) u128 128),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1889,Z7218,Z1889,Z1889⟩,⟨(R Z2782 u86 86),(R (R Z7765 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1217 22),(R (R Z6792 u64 64) u128 128),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2213 43),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2992⟩,⟨⟨(R u15 Z309 15),(R Z5408 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u27 Z1414 27),Z6937,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7464 u31 31),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3211⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z6098 u64 64) u128 128),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1676 u128 128),(R Z7057 u16 16),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2612 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3713⟩,⟨⟨Z997,Z6520,Z997,Z997⟩,⟨Z2006,Z7253,Z2006,Z2006⟩,⟨Z2834,(R Z7805 u31 31),Z2834,Z2834⟩,(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5153 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R (R Z6828 u64 64) u128 128),Z1307,Z1307⟩,⟨(R u107 Z2240 107),(R Z7393 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3052⟩,⟨⟨Z365,Z5760,Z365,Z365⟩,⟨(R u93 Z1495 93),Z6964,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2483,Z7503,Z2483,Z2483⟩,Z3359⟩,⟨⟨(R u76 Z614 76),(R Z6258 u16 16),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1781,Z7138,Z1781,Z1781⟩,⟨Z2659,Z7658,Z2659,Z2659⟩,Z3800⟩,⟨⟨(R u22 Z1096 22),(R Z6606 u31 31),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u38 Z2051 38),(R Z7298 u16 16),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R Z2862 u64 64),(R (R Z7848 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4466⟩⟩,⟨⟨⟨Z141,(R (R Z5177 u14 14) u78 78),Z141,Z141⟩,⟨Z1323,Z6892,Z1323,Z1323⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7415 u31 31),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3104 u128 128)⟩,⟨⟨Z392,Z5839,Z392,Z392⟩,⟨Z1519,Z6988,Z1519,Z1519⟩,⟨(R u113 Z2515 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3559⟩,⟨⟨(R u76 Z822 76),Z6326,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1858,(R Z7177 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩,⟨⟨(R u22 Z1112 22),(R Z6715 u16 16),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2068,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2068,Z2068⟩,(R Z2890 u128 128),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 (R u22 Z1205 22) 23),(R Z6769 u16 16),(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨Z2175,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2175,Z2175⟩,Z2976⟩,⟨⟨(R u65 Z237 65),(R Z5373 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1352,(R Z6923 u16 16),Z1352,Z1352⟩,⟨(R u109 Z2323 109),Z7444,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3191⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z6056,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1653,(R (R Z7026 u64 64) u128 128),Z1653,Z1653⟩,⟨(R u113 Z2555 113),Z7603,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3675⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z6458,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u109 Z1931 109),Z7227,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2786 u86 86) u102 102),(R (R Z7781 u64 64) u128 128),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,(R (R (R Z4126 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5118 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1247,Z6801,Z1247,Z1247⟩,⟨(R u107 Z2227 107),(R Z7366 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2996⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z5612,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u27 Z1420 27),Z6942,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R (R Z2381 u78 78) u102 102),Z7475,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R (R (R Z3236 u31 31) u47 47) u64 64)⟩,⟨⟨(R u76 Z596 76),(R Z6138 u31 31),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),Z7633,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3722⟩,⟨⟨Z1001,Z6550,Z1001,Z1001⟩,⟨(R Z2021 u47 47),Z7263,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2838 u87 87),Z7819,(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R (R Z4178 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5158 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1311,(R (R Z6855 u64 64) u128 128),Z1311,Z1311⟩,⟨(R u43 Z2245 43),Z7398,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z377 u16 16),Z5775,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1501 93),(R (R Z6970 u64 64) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u49 Z2490 49),Z7508,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3412⟩,⟨⟨Z618,(R (R (R Z6290 u16 16) u64 64) u128 128),Z618,Z618⟩,⟨(R u43 Z1792 43),(R Z7150 u31 31),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2666,Z7667,Z2666,Z2666⟩,Z3829⟩,⟨⟨(R u22 Z1100 22),Z6646,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2056,(R Z7302 u16 16),Z2056,Z2056⟩,Z2867,Z4575⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5181 u14 14) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1327,(R (R Z6900 u64 64) u128 128),Z1327,Z1327⟩,⟨(R u45 Z2301 45),Z7421,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z396,Z5857,Z396,Z396⟩,⟨(R u22 Z1537 22),Z6995,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u113 Z2519 113),Z7568,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6336,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1870,(R Z7186 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2725 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3875⟩,⟨⟨(R u23 Z1149 23),Z6726,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2082,(R Z7323 u16 16),Z2082,Z2082⟩,(R u113 Z2928 113),(R (R Z4758 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4894,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1209 23),(R Z6775 u16 16),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2200,(R Z7349 u16 16),Z2200,Z2200⟩,Z2984⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5378 u84 84),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1356,(R Z6928 u16 16),Z1356,Z1356⟩,⟨(R u109 Z2327 109),Z7451,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3203⟩,⟨⟨(R u76 Z488 76),Z6068,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1659,(R (R Z7033 u64 64) u128 128),Z1659,Z1659⟩,⟨Z2574,Z7612,Z2574,Z2574⟩,Z3682⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z6476,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u38 Z1956 38),Z7236,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u23 Z2797 23),(R (R Z7786 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,(R (R Z4150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5123 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1251 u86 86) u87 87),Z6813,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u107 Z2232 107),(R Z7379 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z5639,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1431,Z6954,Z1431,Z1431⟩,⟨Z2435,Z7484,Z2435,Z2435⟩,(R Z3262 u128 128)⟩,⟨⟨(R u76 Z603 76),(R (R Z6230 u64 64) u128 128),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u38 Z1749 38),Z7082,(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨Z2646,Z7646,Z2646,Z2646⟩,Z3759⟩,⟨⟨Z1005,Z6574,Z1005,Z1005⟩,⟨Z2032,Z7288,Z2032,Z2032⟩,⟨Z2843,(R (R Z7831 u64 64) u128 128),Z2843,Z2843⟩,(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5162 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,Z6869,Z1315,Z1315⟩,⟨(R u107 Z2269 107),(R Z7403 u31 31),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3082⟩,⟨⟨Z382,Z5780,Z382,Z382⟩,⟨(R u93 Z1509 93),(R Z6974 u31 31),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2507 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6300,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1827 107),Z7160,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2676 u84 84),Z7673,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3848⟩,⟨⟨(R u22 Z1104 22),(R (R Z6686 u64 64) u128 128),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u38 Z2060 38),(R Z7308 u16 16),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2873,Z4604⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5185 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1337,Z6905,Z1337,Z1337⟩,⟨(R u45 Z2309 45),Z7425,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z401,Z5869,Z401,Z401⟩,⟨Z1558,Z7002,Z1558,Z1558⟩,⟨(R u49 Z2523 49),Z7573,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6356,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,Z7191,Z1877,Z1877⟩,⟨(R u38 Z2748 38),Z7728,(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3882⟩,⟨⟨(R u23 Z1155 23),(R Z6732 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2092,(R Z7328 u16 16),Z2092,Z2092⟩,Z2946,(R (R Z4763 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1213 22),Z6781,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2204,(R (R Z7354 u16 16) u31 31),Z2204,Z2204⟩,Z2988⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z5385 u84 84),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u31 31),Z6933,(R (R u27 (R Z1383 u11 11) 27) u31 31),(R (R u27 (R Z1383 u11 11) 27) u31 31)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7457,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u76 Z501 76),Z6086,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1668,(R Z7053 u16 16),Z1668,Z1668⟩,⟨(R u113 Z2602 113),Z7618,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3688⟩,⟨⟨Z993,(R (R Z6490 u64 64) u128 128),Z993,Z993⟩,⟨(R u38 Z1966 38),Z7244,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2818,(R (R Z7793 u64 64) u128 128),Z2818,Z2818⟩,(R (R Z4162 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5148 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1279 u29 29),Z6822,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2236 107),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z357,Z5754,Z357,Z357⟩,⟨(R u76 Z1458 76),Z6960,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7489,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3326⟩,⟨⟨(R u76 Z610 76),(R Z6248 u16 16),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1777,Z7109,Z1777,Z1777⟩,⟨Z2651,(R (R Z7651 u64 64) u128 128),Z2651,Z2651⟩,Z3763⟩,⟨⟨Z1009,Z6588,Z1009,Z1009⟩,⟨Z2047,(R Z7294 u16 16),Z2047,Z2047⟩,⟨Z2853,(R (R Z7839 u64 64) u128 128),Z2853,Z2853⟩,(R Z4304 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5173 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1319,(R (R Z6883 u64 64) u128 128),Z1319,Z1319⟩,⟨(R u107 Z2273 107),Z7411,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3100 u128 128)⟩,⟨⟨Z388,Z5797,Z388,Z388⟩,⟨(R u93 Z1515 93),Z6978,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7545 u31 31) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3467⟩,⟨⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),Z6316,(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨Z1849,(R Z7173 u16 16),Z1849,Z1849⟩,⟨(R Z2680 u84 84),(R (R Z7681 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3861⟩,⟨⟨(R u22 Z1108 22),(R (R Z6700 u64 64) u128 128),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u38 Z2064 38),(R Z7315 u16 16),(R u38 Z2064 38),(R u38 Z2064 38)⟩,Z2882,Z4696⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5189 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1343,Z6913,Z1343,Z1343⟩,⟨(R u109 Z2313 109),Z7430,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3158⟩,⟨⟨Z405,Z6010,Z405,Z405⟩,⟨Z1625,Z7007,Z1625,Z1625⟩,⟨(R u49 Z2530 49),Z7584,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3637⟩,⟨⟨(R u22 Z894 22),(R (R Z6398 u64 64) u128 128),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1885,Z7200,Z1885,Z1885⟩,⟨(R u38 (R u22 Z2754 22) 38),(R (R Z7740 u64 64) u128 128),(R u38 (R u22 Z2754 22) 38),(R u38 (R u22 Z2754 22) 38)⟩,Z3886⟩,⟨⟨(R u23 Z1164 23),Z6739,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2099 u102 102),(R Z7333 u16 16),(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z2960,(R (R Z4767 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 (R u22 Z1202 22) 23),(R Z6765 u16 16),(R u23 (R u22 Z1202 22) 23),(R u23 (R u22 Z1202 22) 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7338 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2972⟩,⟨⟨(R u65 Z231 65),(R Z5347 u84 84),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1349,(R Z6919 u16 16),Z1349,Z1349⟩,⟨(R u109 Z2320 109),Z7440,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z446 65),Z6044,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z7021 u64 64) u128 128),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2552 113),Z7599,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3656⟩,⟨⟨(R Z933 u84 84),(R (R Z6448 u64 64) u128 128),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1890,Z7223,Z1890,Z1890⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z7768 u64 64) u128 128),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1218,Z6794,Z1218,Z1218⟩,⟨(R u43 Z2222 43),(R Z7363 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2993⟩,⟨⟨(R u23 Z310 23),(R Z5410 u84 84),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 Z1415 27),(R Z6938 u31 31),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2356 109),(R (R (R Z7467 u31 31) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u76 Z592 76),(R (R Z6100 u64 64) u128 128),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1677 u128 128),(R Z7059 u16 16),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2613 113),Z7628,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩,⟨⟨Z998,(R (R Z6530 u64 64) u128 128),Z998,Z998⟩,⟨(R Z2017 u47 47),Z7255,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2835 u87 87),(R (R (R Z7807 u31 31) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5154 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1308,Z6843,Z1308,Z1308⟩,⟨(R u107 Z2241 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3067⟩,⟨⟨Z366,Z5768,Z366,Z366⟩,⟨(R u93 Z1497 93),Z6965,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2484 u128 128),(R Z7504 u31 31),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3392⟩,⟨⟨(R u76 Z615 76),(R Z6266 u16 16),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1782 u102 102),(R (R Z7144 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2660,(R (R Z7659 u64 64) u128 128),Z2660,Z2660⟩,Z3823⟩,⟨⟨(R u22 Z1097 22),(R Z6616 u31 31),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u38 Z2052 38),(R (R Z7299 u16 16) u31 31),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R Z2864 u64 64),(R (R Z7850 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4561⟩⟩,⟨⟨⟨Z160,(R (R Z5178 u14 14) u78 78),Z160,Z160⟩,⟨Z1324,Z6895,Z1324,Z1324⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7417,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z393,Z5842,Z393,Z393⟩,⟨(R u22 Z1530 22),Z6990,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u113 Z2516 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3572⟩,⟨⟨Z823,Z6330,Z823,Z823⟩,⟨Z1863,(R Z7178 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2718 113),Z7688,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3868⟩,⟨⟨(R u22 Z1113 22),Z6717,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2069,(R Z7320 u16 16),Z2069,Z2069⟩,(R Z2891 u128 128),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1206 23),(R Z6770 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2176,(R Z7343 u16 16),Z2176,Z2176⟩,Z2978⟩,⟨⟨(R u65 Z239 65),(R Z5375 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R (R Z6924 u16 16) u31 31),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R Z7445 u31 31),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3193⟩,⟨⟨(R Z483 u12 12),Z6058,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1654,Z7027,Z1654,Z1654⟩,⟨(R u113 Z2556 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3677⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z6460,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R Z1939 u102 102),Z7228,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2787,Z7782,Z2787,Z2787⟩,(R (R (R Z4128 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5120 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1248 u84 84) u86 86) u87 87),(R (R Z6805 u64 64) u128 128),(R (R (R Z1248 u84 84) u86 86) u87 87),(R (R (R Z1248 u84 84) u86 86) u87 87)⟩,⟨(R u107 Z2228 107),(R Z7368 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2997⟩,⟨⟨(R Z348 u79 79),Z5616,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u27 Z1422 27),Z6944,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7478 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u76 Z597 76),Z6186,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7068,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,Z7639,Z2626,Z2626⟩,Z3735⟩,⟨⟨Z1002,Z6554,Z1002,Z1002⟩,⟨(R Z2022 u47 47),(R (R Z7264 u64 64) u128 128),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2839 u87 87),Z7820,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R Z4180 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5159 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1312,(R Z6858 u31 31),Z1312,Z1312⟩,⟨(R u43 Z2247 43),Z7399,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z378 u16 16),Z5777,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1503 93),Z6971,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u49 Z2496 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3417⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u107 Z1815 107),(R (R (R Z7151 u31 31) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2668,Z7668,Z2668,Z2668⟩,Z3830⟩,⟨⟨(R u22 Z1101 22),(R (R Z6650 u64 64) u128 128),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2057,(R Z7303 u16 16),Z2057,Z2057⟩,Z2869,Z4576⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5182 u14 14) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1334,(R Z6901 u16 16),Z1334,Z1334⟩,⟨(R u45 Z2306 45),(R (R Z7422 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z398,Z5858,Z398,Z398⟩,⟨(R u93 Z1546 93),Z6997,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2520 113),Z7569,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6338,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1873,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1873,Z1873⟩,⟨(R u113 Z2726 113),Z7703,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3878⟩,⟨⟨(R u23 Z1151 23),Z6727,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2083,(R Z7325 u16 16),Z2083,Z2083⟩,(R u113 Z2934 113),(R (R Z4759 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1210 23),(R Z6777 u16 16),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2201,(R Z7351 u16 16),Z2201,Z2201⟩,Z2985⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5379 u84 84),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1357,(R Z6929 u16 16),Z1357,Z1357⟩,⟨(R u109 Z2328 109),(R (R Z7452 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3204⟩,⟨⟨(R u76 Z489 76),(R Z6070 u31 31),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1662,(R (R Z7035 u64 64) u128 128),Z1662,Z1662⟩,⟨(R u49 Z2576 49),Z7613,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3683⟩,⟨⟨Z990,Z6478,Z990,Z990⟩,⟨(R u38 Z1959 38),(R (R Z7237 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u23 Z2807 23),Z7787,(R u23 Z2807 23),(R u23 Z2807 23)⟩,(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5124 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1252 u84 84) u87 87),(R (R Z6817 u64 64) u128 128),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u107 Z2233 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨Z353,Z5641,Z353,Z353⟩,⟨(R u76 Z1451 76),Z6956,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7485 u64 64) u128 128),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3317⟩,⟨⟨(R u76 Z605 76),(R (R Z6232 u64 64) u128 128),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1755,Z7086,Z1755,Z1755⟩,⟨Z2647,Z7647,Z2647,Z2647⟩,Z3760⟩,⟨⟨Z1006,Z6578,Z1006,Z1006⟩,⟨Z2043,(R (R Z7289 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2844,(R (R Z7832 u64 64) u128 128),Z2844,Z2844⟩,(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5163 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R (R Z6873 u64 64) u128 128),Z1316,Z1316⟩,⟨(R u107 Z2270 107),Z7405,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3092⟩,⟨⟨Z384,Z5781,Z384,Z384⟩,⟨(R u93 Z1510 93),Z6975,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2508 113),Z7534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3463⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),Z6302,(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨(R u107 Z1828 107),(R (R Z7162 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2677 u84 84),Z7675,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3858⟩,⟨⟨(R u22 Z1105 22),(R (R Z6688 u64 64) u128 128),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u38 Z2061 38),(R Z7310 u16 16),(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2876,Z4612⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5186 u14 14) u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1338,Z6906,Z1338,Z1338⟩,⟨(R u45 Z2310 45),(R Z7426 u31 31),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z402,Z5970,Z402,Z402⟩,⟨(R (R Z1571 u78 78) u86 86),Z7003,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u49 Z2525 49),Z7574,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6366,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1879,Z7192,Z1879,Z1879⟩,⟨(R u22 Z2749 22),(R (R Z7729 u64 64) u128 128),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3883⟩,⟨⟨(R u23 Z1158 23),Z6733,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2093,(R Z7329 u16 16),Z2093,Z2093⟩,Z2949,(R (R Z4764 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1214 22),Z6784,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2205,(R Z7357 u16 16),Z2205,Z2205⟩,Z2989⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z5388 u84 84),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u27 (R Z1384 u11 11) 27),Z6934,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u45 Z2332 45),Z7459,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3208 u128 128)⟩,⟨⟨Z505,Z6088,Z505,Z505⟩,⟨(R Z1673 u128 128),(R Z7054 u16 16),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2603 113),Z7619,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3707⟩,⟨⟨Z994,(R (R Z6492 u64 64) u128 128),Z994,Z994⟩,⟨(R u38 Z1967 38),Z7246,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2821,(R (R Z7795 u64 64) u128 128),Z2821,Z2821⟩,(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5150 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),Z6823,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2237 107),(R Z7388 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z359,Z5755,Z359,Z359⟩,⟨(R (R Z1461 u84 84) u91 91),Z6961,(R (R Z1461 u84 84) u91 91),(R (R Z1461 u84 84) u91 91)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7492,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3337⟩,⟨⟨(R u76 Z611 76),(R Z6252 u16 16),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1778 u102 102),Z7112,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2652,Z7653,Z2652,Z2652⟩,Z3764⟩,⟨⟨Z1042,Z6594,Z1042,Z1042⟩,⟨Z2048,(R Z7295 u16 16),Z2048,Z2048⟩,⟨Z2856,(R (R Z7841 u64 64) u128 128),Z2856,Z2856⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5174 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1320,(R Z6885 u16 16),Z1320,Z1320⟩,⟨(R u107 Z2274 107),Z7412,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3101 u128 128)⟩,⟨⟨Z389,Z5798,Z389,Z389⟩,⟨(R u93 Z1516 93),Z6980,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2512 113),Z7552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R Z6318 u31 31),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47)⟩,⟨Z1850,(R Z7174 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z7683,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3862⟩,⟨⟨(R u22 Z1109 22),(R (R Z6710 u64 64) u128 128),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u38 Z2065 38),(R Z7316 u16 16),(R u38 Z2065 38),(R u38 Z2065 38)⟩,Z2885,Z4708⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5190 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,Z6915,Z1344,Z1344⟩,⟨(R u109 Z2314 109),Z7432,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3176⟩,⟨⟨Z406,Z6034,Z406,Z406⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R Z7008 u64 64) u128 128),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u49 Z2531 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3639⟩,⟨⟨Z907,Z6404,Z907,Z907⟩,⟨Z1886,(R (R Z7201 u64 64) u128 128),Z1886,Z1886⟩,⟨Z2762,(R (R (R Z7747 u31 31) u64 64) u128 128),Z2762,Z2762⟩,(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R u23 Z1167 23),Z6744,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2101 u102 102),(R Z7334 u16 16),(R Z2101 u102 102),(R Z2101 u102 102)⟩,Z2962,(R Z4789 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4871,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 (R u22 Z1203 22) 23),(R Z6766 u16 16),(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7339 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2973⟩,⟨⟨(R u65 Z232 65),(R Z5348 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R Z6920 u16 16),Z1350,Z1350⟩,⟨(R u109 Z2321 109),Z7442,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z459,Z6046,Z459,Z459⟩,⟨(R (R Z1651 u16 16) u64 64),Z7022,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z7600,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3671⟩,⟨⟨(R Z934 u86 86),Z6452,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7225,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R (R Z2784 u86 86) u102 102),(R (R (R Z7775 u31 31) u64 64) u128 128),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1219,Z6796,Z1219,Z1219⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),(R Z7364 u16 16),(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,Z2994⟩,⟨⟨(R u23 (R u15 Z320 15) 23),(R Z5413 u84 84),(R u23 (R u15 Z320 15) 23),(R u23 (R u15 Z320 15) 23)⟩,⟨(R u27 Z1417 27),Z6940,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2358 109),(R (R Z7473 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u76 Z593 76),Z6110,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7062 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3718⟩,⟨⟨Z999,(R (R Z6532 u64 64) u128 128),Z999,Z999⟩,⟨(R Z2018 u47 47),(R (R Z7256 u64 64) u128 128),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2836 u87 87),(R (R (R Z7814 u31 31) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (R Z4174 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5155 u14 14) u78 78),Z87,Z87⟩,⟨Z1309,(R (R Z6847 u64 64) u128 128),Z1309,Z1309⟩,⟨(R u43 Z2243 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z369,Z5772,Z369,Z369⟩,⟨(R u93 Z1498 93),Z6967,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2485 u128 128),Z7506,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3397⟩,⟨⟨(R u76 Z616 76),(R Z6270 u16 16),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1784,(R Z7148 u31 31),Z1784,Z1784⟩,⟨Z2662,(R Z7663 u31 31),Z2662,Z2662⟩,Z3826⟩,⟨⟨(R u22 Z1098 22),(R (R (R Z6628 u31 31) u64 64) u128 128),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u38 Z2053 38),(R Z7300 u16 16),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R Z2865 u64 64),(R (R Z7851 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4563⟩⟩,⟨⟨⟨Z164,(R (R Z5179 u14 14) u78 78),Z164,Z164⟩,⟨Z1325,Z6897,Z1325,Z1325⟩,⟨(R u45 Z2299 45),Z7418,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z394,Z5843,Z394,Z394⟩,⟨Z1532,(R (R Z6991 u64 64) u128 128),Z1532,Z1532⟩,⟨(R u113 Z2517 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨(R (R Z827 u78 78) u79 79),Z6332,(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1866,(R Z7179 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2719 113),Z7693,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3873⟩,⟨⟨(R u22 Z1114 22),Z6719,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2080,(R Z7321 u16 16),Z2080,Z2080⟩,(R Z2892 u128 128),(R (R (R Z4752 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1207 23),(R Z6773 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2177,(R Z7344 u16 16),Z2177,Z2177⟩,Z2979⟩,⟨⟨Z247,(R Z5376 u84 84),Z247,Z247⟩,⟨Z1354,(R Z6925 u16 16),Z1354,Z1354⟩,⟨(R u109 Z2325 109),Z7448,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3201⟩,⟨⟨(R Z484 u14 14),Z6062,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1656,(R (R Z7030 u64 64) u128 128),Z1656,Z1656⟩,⟨(R u113 Z2557 113),(R Z7608 u31 31),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3679⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z6466,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u38 Z1949 38),Z7229,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2795,Z7783,Z2795,Z2795⟩,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5121 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u87 87),Z6811,(R (R (R Z1249 u84 84) u86 86) u87 87),(R (R (R Z1249 u84 84) u86 86) u87 87)⟩,⟨(R u107 Z2229 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2998⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z5621,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1426,(R (R Z6945 u64 64) u128 128),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7479,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u76 Z599 76),Z6198,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1731,Z7070,Z1731,Z1731⟩,⟨Z2628,Z7641,Z2628,Z2628⟩,Z3756⟩,⟨⟨Z1003,Z6556,Z1003,Z1003⟩,⟨Z2025,(R (R (R Z7271 u31 31) u64 64) u128 128),Z2025,Z2025⟩,⟨Z2840,(R (R Z7822 u64 64) u128 128),Z2840,Z2840⟩,(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5160 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1313,Z6865,Z1313,Z1313⟩,⟨(R u43 Z2248 43),Z7401,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z380,Z5778,Z380,Z380⟩,⟨(R u93 Z1506 93),Z6972,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u49 Z2505 49),Z7525,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3418⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z6296,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u107 Z1818 107),(R (R Z7157 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2671,Z7669,Z2671,Z2671⟩,Z3831⟩,⟨⟨(R u22 Z1102 22),(R (R Z6670 u64 64) u128 128),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2058,(R Z7305 u16 16),Z2058,Z2058⟩,Z2870,Z4582⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5183 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1335,Z6902,Z1335,Z1335⟩,⟨(R u45 Z2307 45),Z7423,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z399,Z5859,Z399,Z399⟩,⟨(R u93 Z1549 93),Z6999,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2521 113),(R Z7570 u31 31),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6346 u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,Z7189,Z1875,Z1875⟩,⟨Z2731,(R (R Z7704 u64 64) u128 128),Z2731,Z2731⟩,Z3880⟩,⟨⟨(R u23 Z1152 23),(R (R Z6730 u64 64) u128 128),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2084,(R Z7326 u16 16),Z2084,Z2084⟩,(R u113 Z2937 113),(R (R Z4761 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1211 23),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2202,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2202,Z2202⟩,Z2986⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5380 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1359,(R Z6930 u16 16),Z1359,Z1359⟩,⟨Z2329,Z7455,Z2329,Z2329⟩,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z499 76),(R Z6072 u31 31),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1663,(R (R Z7036 u64 64) u128 128),Z1663,Z1663⟩,⟨(R u49 Z2578 49),Z7614,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3684⟩,⟨⟨Z991,Z6480,Z991,Z991⟩,⟨(R u38 Z1962 38),Z7238,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2815,(R (R Z7790 u64 64) u128 128),Z2815,Z2815⟩,(R (R Z4154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5125 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1253 u84 84) u86 86),Z6819,(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨(R u107 Z2234 107),(R Z7384 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z354,Z5647,Z354,Z354⟩,⟨Z1452,(R (R Z6958 u64 64) u128 128),Z1452,Z1452⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7487 u64 64) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3323⟩,⟨⟨(R u76 Z608 76),(R Z6236 u16 16),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1771,(R (R Z7094 u64 64) u128 128),Z1771,Z1771⟩,⟨Z2648,Z7648,Z2648,Z2648⟩,Z3761⟩,⟨⟨Z1007,Z6582,Z1007,Z1007⟩,⟨Z2044,(R (R Z7292 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2847,(R (R Z7836 u64 64) u128 128),Z2847,Z2847⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5164 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1317,(R (R Z6877 u64 64) u128 128),Z1317,Z1317⟩,⟨(R u107 Z2271 107),Z7406,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3093⟩,⟨⟨Z385,Z5784,Z385,Z385⟩,⟨(R u93 Z1513 93),Z6976,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2509 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3464⟩,⟨⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),Z6304,(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨Z1833,(R (R Z7169 u64 64) u128 128),Z1833,Z1833⟩,⟨(R Z2678 u84 84),(R (R Z7677 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3859⟩,⟨⟨(R u22 Z1106 22),Z6694,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u38 Z2062 38),(R Z7311 u16 16),(R u38 Z2062 38),(R u38 Z2062 38)⟩,Z2878,Z4684⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5187 u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1341,Z6907,Z1341,Z1341⟩,⟨(R u45 Z2311 45),Z7427,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z403,Z5990,Z403,Z403⟩,⟨(R u93 Z1602 93),Z7004,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2526 49),Z7576,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6384,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1882,Z7193,Z1882,Z1882⟩,⟨(R u38 (R u22 Z2750 22) 38),(R (R Z7732 u64 64) u128 128),(R u38 (R u22 Z2750 22) 38),(R u38 (R u22 Z2750 22) 38)⟩,Z3884⟩,⟨⟨(R u23 Z1160 23),Z6736,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2094,(R Z7330 u16 16),Z2094,Z2094⟩,Z2958,(R (R Z4765 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1215 22),(R Z6785 u31 31),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2206,(R Z7358 u16 16),Z2206,Z2206⟩,Z2990⟩,⟨⟨Z300,(R Z5401 u84 84),Z300,Z300⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u31 31),Z6935,(R (R u27 (R Z1385 u11 11) 27) u31 31),(R (R u27 (R Z1385 u11 11) 27) u31 31)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7460 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3209⟩,⟨⟨(R Z510 u78 78),Z6090,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1674 u128 128),(R Z7055 u16 16),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2604 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩,⟨⟨Z995,(R Z6502 u31 31),Z995,Z995⟩,⟨(R u38 Z1969 38),(R (R Z7247 u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2827,(R (R Z7796 u64 64) u128 128),Z2827,Z2827⟩,(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5151 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),Z6824,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2238 107),(R Z7390 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z360,Z5757,Z360,Z360⟩,⟨(R u93 Z1493 93),Z6962,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2479,(R (R Z7500 u64 64) u128 128),Z2479,Z2479⟩,Z3352⟩,⟨⟨(R u76 Z612 76),(R Z6254 u16 16),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1779 u102 102),(R (R Z7117 u64 64) u128 128),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2653,Z7655,Z2653,Z2653⟩,Z3771⟩,⟨⟨(R u93 Z1088 93),(R (R Z6598 u64 64) u128 128),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2049,(R Z7296 u16 16),Z2049,Z2049⟩,⟨Z2859,(R (R Z7845 u64 64) u128 128),Z2859,Z2859⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5175 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,Z6887,Z1321,Z1321⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7413,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3102⟩,⟨⟨Z390,Z5807,Z390,Z390⟩,⟨(R u93 Z1517 93),(R (R Z6981 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2513 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3536⟩,⟨⟨(R u76 Z820 76),(R Z6320 u31 31),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1853,(R Z7175 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2712 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3863⟩,⟨⟨(R u22 Z1110 22),(R (R Z6712 u64 64) u128 128),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2066,(R Z7317 u16 16),Z2066,Z2066⟩,(R Z2887 u128 128),Z4712⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5191 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1346,(R (R Z6916 u64 64) u128 128),Z1346,Z1346⟩,⟨(R u109 Z2315 109),(R (R Z7433 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z6038 u16 16),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1647 u31 31) u64 64),(R Z7012 u31 31),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u113 Z2549 113),Z7593,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3652⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z6416,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1887,Z7215,Z1887,Z1887⟩,⟨Z2771,(R (R Z7762 u64 64) u128 128),Z2771,Z2771⟩,(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R (R u23 Z1172 23) u31 31),(R Z6748 u16 16),(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7335 u16 16) u31 31),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2965,(R Z4790 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4872,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 (R u22 Z1204 22) 23),(R Z6767 u16 16),(R u23 (R u22 Z1204 22) 23),(R u23 (R u22 Z1204 22) 23)⟩,⟨Z2155,(R Z7341 u16 16),Z2155,Z2155⟩,Z2975⟩,⟨⟨(R u65 Z233 65),(R Z5349 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,(R Z6921 u16 16),Z1351,Z1351⟩,⟨(R u109 Z2322 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3189⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z6054,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1652,Z7023,Z1652,Z1652⟩,⟨(R u113 Z2554 113),Z7601,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩,⟨⟨Z936,Z6456,Z936,Z936⟩,⟨(R u109 Z1930 109),(R (R Z7226 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2785 u86 86) u102 102),Z7778,(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5117 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1221,Z6797,Z1221,Z1221⟩,⟨(R u107 Z2226 107),(R Z7365 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2995⟩,⟨⟨Z330,Z5608,Z330,Z330⟩,⟨(R u27 Z1418 27),Z6941,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2361 109),Z7474,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u76 Z594 76),Z6134,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7065 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3719⟩,⟨⟨Z1000,(R Z6538 u31 31),Z1000,Z1000⟩,⟨(R Z2020 u47 47),Z7261,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2837 u87 87),(R (R (R Z7817 u31 31) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R (R Z4176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5156 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1310,Z6851,Z1310,Z1310⟩,⟨(R u43 Z2244 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z372,Z5773,Z372,Z372⟩,⟨(R u93 Z1500 93),Z6969,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R Z2486 u128 128),Z7507,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3399⟩,⟨⟨(R u76 Z617 76),(R Z6278 u16 16),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u43 Z1789 43),(R Z7149 u31 31),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2665,(R (R (R Z7666 u31 31) u64 64) u128 128),Z2665,Z2665⟩,Z3828⟩,⟨⟨(R u22 Z1099 22),Z6638,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2055,(R Z7301 u16 16),Z2055,Z2055⟩,(R Z2866 u64 64),Z4573⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5180 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1326,Z6898,Z1326,Z1326⟩,⟨(R u45 Z2300 45),Z7419,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z395,Z5846,Z395,Z395⟩,⟨(R u22 Z1534 22),Z6994,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u113 Z2518 113),Z7567,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6334,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1867,(R Z7184 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2720 113),Z7695,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3874⟩,⟨⟨(R u22 Z1115 22),Z6722,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2081,(R Z7322 u16 16),Z2081,Z2081⟩,(R u49 Z2902 49),(R (R Z4755 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4887,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1208 23),(R Z6774 u16 16),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2178,(R (R Z7345 u16 16) u31 31),Z2178,Z2178⟩,Z2983⟩,⟨⟨(R u38 (R u22 Z263 22) 38),(R Z5377 u84 84),(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨Z1355,(R Z6927 u16 16),Z1355,Z1355⟩,⟨(R u109 Z2326 109),Z7449,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3202⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z6066,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1657,Z7032,Z1657,Z1657⟩,⟨(R u113 Z2558 113),(R (R (R Z7611 u31 31) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6470,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u38 Z1955 38),Z7234,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u23 Z2796 23),Z7784,(R u23 Z2796 23),(R u23 Z2796 23)⟩,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5122 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1250 u84 84) u86 86) u87 87),Z6812,(R (R (R Z1250 u84 84) u86 86) u87 87),(R (R (R Z1250 u84 84) u86 86) u87 87)⟩,⟨(R u107 Z2230 107),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2999⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z5622,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1428,Z6947,Z1428,Z1428⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7482 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u76 Z602 76),Z6218,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u38 Z1742 38),(R (R Z7081 u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2645,(R (R Z7642 u64 64) u128 128),Z2645,Z2645⟩,Z3758⟩,⟨⟨Z1004,(R (R Z6568 u64 64) u128 128),Z1004,Z1004⟩,⟨Z2028,Z7279,Z2028,Z2028⟩,⟨Z2841,(R (R Z7829 u64 64) u128 128),Z2841,Z2841⟩,(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5161 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1314,(R (R Z6868 u64 64) u128 128),Z1314,Z1314⟩,⟨(R u43 Z2250 43),Z7402,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3080⟩,⟨⟨Z381,Z5779,Z381,Z381⟩,⟨(R u93 Z1507 93),Z6973,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2506 113),Z7526,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3420⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6298,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1819 107),Z7159,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2675,(R (R Z7672 u64 64) u128 128),Z2675,Z2675⟩,Z3847⟩,⟨⟨(R u22 Z1103 22),Z6674,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2059,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2059,Z2059⟩,Z2872,Z4588⟩⟩,⟨⟨⟨Z174,(R (R Z5184 u14 14) u78 78),Z174,Z174⟩,⟨Z1336,Z6904,Z1336,Z1336⟩,⟨(R u45 Z2308 45),Z7424,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z400,Z5865,Z400,Z400⟩,⟨(R u93 Z1552 93),(R (R Z7000 u64 64) u128 128),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨Z2522,Z7571,Z2522,Z2522⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6348 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,Z7190,Z1876,Z1876⟩,⟨Z2734,(R (R (R Z7711 u31 31) u64 64) u128 128),Z2734,Z2734⟩,Z3881⟩,⟨⟨(R u23 Z1154 23),Z6731,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2085,(R Z7327 u16 16),Z2085,Z2085⟩,Z2942,(R (R Z4762 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1212 22),Z6779,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2203,(R Z7353 u16 16),Z2203,Z2203⟩,Z2987⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z5381 u84 84),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u27 Z1362 27),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2330 45),Z7456,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u76 Z500 76),Z6074,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1665,(R Z7037 u16 16),Z1665,Z1665⟩,⟨(R u49 Z2579 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3686⟩,⟨⟨Z992,Z6486,Z992,Z992⟩,⟨(R u38 Z1964 38),Z7239,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2816,Z7792,Z2816,Z2816⟩,(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5126 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,Z6820,Z1254,Z1254⟩,⟨(R u107 Z2235 107),(R Z7385 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z356,Z5648,Z356,Z356⟩,⟨(R u76 Z1455 76),Z6959,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7488 u64 64) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3324⟩,⟨⟨(R u76 Z609 76),(R Z6246 u16 16),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1772,Z7101,Z1772,Z1772⟩,⟨Z2649,Z7650,Z2649,Z2649⟩,Z3762⟩,⟨⟨Z1008,Z6586,Z1008,Z1008⟩,⟨Z2046,(R Z7293 u16 16),Z2046,Z2046⟩,⟨Z2850,Z7838,Z2850,Z2850⟩,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5172 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1318,(R (R Z6880 u64 64) u128 128),Z1318,Z1318⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7410 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3099 u128 128)⟩,⟨⟨Z387,Z5785,Z387,Z387⟩,⟨(R u93 Z1514 93),Z6977,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2510 113),(R Z7539 u31 31),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z6314,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1837,(R (R Z7171 u64 64) u128 128),Z1837,Z1837⟩,⟨(R Z2679 u84 84),Z7678,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3860⟩,⟨⟨(R u22 Z1107 22),(R (R Z6698 u64 64) u128 128),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u38 Z2063 38),(R Z7314 u16 16),(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2879,Z4688⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5188 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1342,Z6908,Z1342,Z1342⟩,⟨(R (R u45 Z2312 45) u47 47),Z7429,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z404,Z5994,Z404,Z404⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),Z7005,(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨(R u49 Z2528 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩,⟨⟨Z883,Z6386,Z883,Z883⟩,⟨Z1884,Z7198,Z1884,Z1884⟩,⟨(R u38 Z2751 38),Z7739,(R u38 Z2751 38),(R u38 Z2751 38)⟩,Z3885⟩,⟨⟨(R u23 Z1161 23),Z6737,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2095,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2095,Z2095⟩,Z2959,(R (R Z4766 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1216 22),Z6788,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2212 43),(R Z7360 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2991⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R Z5405 u84 84),(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,⟨Z1413,Z6936,Z1413,Z1413⟩,⟨(R u45 Z2335 45),(R Z7463 u31 31),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z6094,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1675 u128 128),(R Z7056 u16 16),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2605 113),Z7623,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3712⟩,⟨⟨Z996,Z6518,Z996,Z996⟩,⟨Z1996,Z7248,Z1996,Z1996⟩,⟨Z2830,(R (R (R Z7802 u31 31) u64 64) u128 128),Z2830,Z2830⟩,(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5152 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1304 u91 91),Z6825,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2239 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z363,Z5759,Z363,Z363⟩,⟨(R u93 Z1494 93),(R Z6963 u31 31),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u128 128),Z7502,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3357⟩,⟨⟨(R u76 Z613 76),(R Z6256 u16 16),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1780 u102 102),(R (R Z7136 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2654,Z7656,Z2654,Z2654⟩,Z3799⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z6600 u64 64) u128 128),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u38 Z2050 38),(R Z7297 u16 16),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R Z2861 u64 64),(R (R Z7847 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4464⟩⟩,⟨⟨⟨Z139,(R (R Z5176 u14 14) u78 78),Z139,Z139⟩,⟨Z1322,Z6889,Z1322,Z1322⟩,⟨(R u107 Z2276 107),Z7414,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3103 u128 128)⟩,⟨⟨Z391,Z5838,Z391,Z391⟩,⟨(R u93 Z1518 93),Z6982,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2514 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3540⟩,⟨⟨(R u76 Z821 76),Z6322,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1856,(R Z7176 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3864⟩,⟨⟨(R u22 Z1111 22),Z6713,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2067,(R Z7318 u16 16),Z2067,Z2067⟩,(R Z2888 u128 128),Z4720⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5192 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,(R Z6917 u16 16),Z1347,Z1347⟩,⟨(R u109 Z2316 109),Z7434,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z6040 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z7015 u31 31) u64 64) u128 128),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3653⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z6434,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1888,Z7217,Z1888,Z1888⟩,⟨(R Z2781 u102 102),Z7764,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3998⟩,⟨⟨(R (R u23 Z1173 23) u31 31),(R (R Z6763 u64 64) u128 128),(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7336 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2970,(R Z4794 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26672 ok26672)
