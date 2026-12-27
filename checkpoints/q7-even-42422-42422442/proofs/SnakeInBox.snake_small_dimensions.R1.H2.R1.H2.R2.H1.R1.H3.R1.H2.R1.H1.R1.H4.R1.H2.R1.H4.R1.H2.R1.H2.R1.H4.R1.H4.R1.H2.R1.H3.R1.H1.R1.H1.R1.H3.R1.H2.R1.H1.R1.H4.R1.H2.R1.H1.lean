import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s37304 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 139105067245757) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 131951059927056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 1098966279136378888) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 936852088397889584) (lf 1925351) (lf 1925351))) (node (node (lf 900799099506311300) (lf 3522847) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055082509) (lf 136351656640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 846773496364531724) (lf 130306960629957) (lf 130306960629957)) (lf 136904835899593)) (node (node (lf 44531361898509) (lf 3539285) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318390276241) (lf 1098994316682887176) (lf 97318390276241) (lf 97318390276241)) (node (lf 132506252353741) (lf 1071960075340202004) (lf 132506252353741) (lf 132506252353741)) (lf 7449927759)) (node (node (lf 10671546515) (lf 10939924496) (lf 10671546515) (lf 10671546515)) (node (lf 12215287976) (lf 936842186552115242) (lf 12215287976) (lf 12215287976)) (node (lf 778333) (lf 846773497975144484) (lf 778333) (lf 778333)) (lf 68727329169461))) (node (node (node (lf 1409359877) (lf 14093884494345342271550) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 123155906297886) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 96766150443016) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 12617924658) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3326257) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 138552156323916) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 104463000387596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7315742763)) (node (node (lf 114908697059469) (lf 3514795) (lf 114908697059469) (lf 114908697059469)) (node (lf 133602945179827) (lf 950367283044712462) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728707) (lf 11141382182) (lf 1728707) (lf 1728707)) (lf 62129856946281)) (node (node (lf 156136825323532) (lf 13691543628) (lf 156136825323532) (lf 156136825323532)) (node (lf 516151) (lf 116012436914256) (lf 516151) (lf 516151)) (node (lf 2056403) (lf 114360215797796) (lf 2056403) (lf 2056403)) (lf 2023543))) (node (node (node (lf 11074183301) (lf 3211529) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289447) (lf 138549740404776) (lf 128104984289447) (lf 128104984289447)) (node (lf 7181262859) (lf 134149546344456) (lf 7181262859) (lf 7181262859)) (node (lf 1892455) (lf 1071984267280367720) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3350935) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228259883) (lf 139653010145376) (lf 4228259883) (lf 4228259883)) (node (lf 62127843434573) (lf 90169483231246) (lf 62127843434573) (lf 62127843434573)) (lf 68727060930605)) (node (node (lf 114910844690577) (lf 3408241) (lf 114910844690577) (lf 114910844690577)) (node (lf 134702859460787) (lf 93469226459178) (lf 134702859460787) (lf 134702859460787)) (node (lf 974919) (lf 11946688562) (lf 974919) (lf 974919)) (lf 132507192107241)) (node (node (lf 105014031999119) (lf 16643981379) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 1098994320709419076) (lf 565315) (lf 565315)) (node (lf 1024093) (lf 107763280150566) (lf 1024093) (lf 1024093)) (lf 2039929))) (node (node (node (lf 7305658333200028598407) (lf 3408153) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 368683) (lf 109963242962996) (lf 368683) (lf 368683)) (node (lf 59928820162573) (lf 1071944681640542220) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500754985) (lf 130855037943876) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 87420906365067) (lf 3440973) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449600039) (lf 1144046255204073556) (lf 7449600039) (lf 7449600039)) (node (lf 62127843385361) (lf 107761669537806) (lf 62127843385361) (lf 62127843385361)) (lf 139104396091565)) (node (node (lf 172037) (lf 3539321) (lf 172037) (lf 172037)) (node (lf 11437512784544503578646) (lf 1044957720103157796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023575) (lf 1062977066146562152) (lf 2023575) (lf 2023575)) (lf 7852679219)) (node (node (lf 1351843) (lf 138549404860500) (lf 1351843) (lf 1351843)) (node (lf 1026930679425286276) (lf 846753704886501384) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585320401457315920) (lf 1071960076816597034) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1007731)))) (node (node (node (node (lf 1335429) (lf 139104664395965) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 7527172381168909221904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 846766899026231304) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 12617908272) (lf 1990891) (lf 1990891))) (node (node (lf 900812294115631236) (lf 3309861) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11068262641749675245580) (lf 113263120072776) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132676) (lf 96766418878476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905372803241)) (node (node (lf 26939175837705) (lf 3490135) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318323159184) (lf 950357387305697292) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085524113) (lf 107762072190996) (lf 123709085524113) (lf 123709085524113)) (lf 140203907735783)) (node (node (lf 12282159239) (lf 10603749406) (lf 12282159239) (lf 12282159239)) (node (lf 16644473000) (lf 1044957720908464176) (lf 16644473000) (lf 16644473000)) (node (lf 1007699) (lf 8707655926492527198244) (lf 1007699) (lf 1007699)) (lf 139104933028083))) (node (node (node (lf 2483134469) (lf 1148555360443678942) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 139648580960286) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 1062952875280138248) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778560549) (lf 1062953978281427006) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3424565) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 131955220676686) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 114358605185036) (lf 131405666967695) (lf 131405666967695)) (lf 15906726059)) (node (node (lf 97317584773263) (lf 3342691) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929043885775664726162) (lf 950356288330924052) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 855777398426681386) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856913457)) (node (node (lf 156136825323532) (lf 688163) (lf 156136825323532) (lf 156136825323532)) (node (lf 1040447) (lf 130856045215854) (lf 1040447) (lf 1040447)) (node (lf 2056347) (lf 134151425392676) (lf 2056347) (lf 2056347)) (lf 8523800679))) (node (node (node (lf 1105927) (lf 3195149) (lf 1105927) (lf 1105927)) (node (lf 11879653541) (lf 100067101294636) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 7674485122781442850828) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 15973449838) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3227973) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288653839) (lf 138555109113976) (lf 3288653839) (lf 3288653839)) (node (lf 44535523123217) (lf 93468018163726) (lf 44535523123217) (lf 44535523123217)) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252850316) (lf 3506545) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058197) (lf 116011631378500) (lf 12685058197) (lf 12685058197)) (node (lf 1777875) (lf 129754989854828) (lf 1777875) (lf 1777875)) (lf 132507192074417)) (node (node (lf 8191210140627843072142) (lf 17047249022) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 1071984262045827155) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 8781695105466144456742) (lf 794719) (lf 794719)) (lf 13872496543863466164312))) (node (node (node (lf 2751602697) (lf 3522841) (lf 2751602697) (lf 2751602697)) (node (lf 94569476931722) (lf 123157382692916) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827885064449117683724) (lf 846766899294666764) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129453998121) (lf 129756331606096) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124972175) (lf 3408207) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142328850567661928462) (lf 950349690455752712) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 123709085573325) (lf 129751902421006) (lf 123709085573325) (lf 123709085573325)) (lf 130307497500845)) (node (node (lf 5704425477) (lf 3391869) (lf 5704425477) (lf 5704425477)) (node (lf 12282388647) (lf 14161313828) (lf 12282388647) (lf 12282388647)) (node (lf 8120901717) (lf 15973220462) (lf 8120901717) (lf 8120901717)) (lf 16577880243)) (node (node (lf 1351717) (lf 92368640737296) (lf 1351717) (lf 1351717)) (node (lf 6912811079) (lf 720654014831771656) (lf 6912811079) (lf 6912811079)) (node (lf 1013431976714764496) (lf 104465013653546) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 16980599019)))) (node (node (node (node (lf 1597575) (lf 1139548161054572732) (lf 1597575) (lf 1597575)) (node (lf 6912663591) (lf 94568603549726) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527527676485877768) (lf 6494001586253917896712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 8781587024572645507120) (lf 1990819) (lf 1990819))) (node (node (lf 5033271307) (lf 3375405) (lf 5033271307) (lf 5033271307)) (node (lf 97318390292621) (lf 136352864600136) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 936852085981970444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9150666052579048063144)) (node (node (lf 10035389073414974177288) (lf 3473755) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131953274978448) (lf 1071933684510777356) (lf 131953274978448) (lf 131953274978448)) (node (lf 8855378520966094717072) (lf 127553281785876) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 140203773452495)) (node (node (lf 153937533648916) (lf 11544059948) (lf 153937533648916) (lf 153937533648916)) (node (lf 172631513251882) (lf 950367285460631602) (lf 172631513251882) (lf 172631513251882)) (node (lf 1810643) (lf 936852087592583204) (lf 1810643) (lf 1810643)) (lf 139104933028021))) (node (node (node (lf 4630814725) (lf 9408965512754617893054) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 100066832859176) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 8560145008904202862600) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 1062957276816310340) (lf 15638241445) (lf 15638241445))) (node (node (lf 3020038157) (lf 3424567) (lf 3020038157) (lf 3020038157)) (node (lf 130304812884109) (lf 15033172052) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297862) (lf 7674512145478718750734) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846250155)) (node (node (lf 97316510998665) (lf 3342697) (lf 97316510998665) (lf 97316510998665)) (node (lf 29140480991253) (lf 936830091924209684) (lf 29140480991253) (lf 29140480991253)) (node (lf 778329) (lf 1098971778305130538) (lf 778329) (lf 778329)) (lf 62129722499121)) (node (node (lf 1288081174635470862) (lf 15033172003) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 69823216672799) (lf 1540191) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 7674638259462424887334) (lf 6510321741) (lf 6510321741)) (lf 17114800375))) (node (node (node (lf 10134560903) (lf 3375377) (lf 10134560903) (lf 10134560903)) (node (lf 15637749925) (lf 11543412780) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 846758103201513484) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 8560226103384309628990) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891648401546) (lf 3375433) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485327) (lf 1135017065582329928) (lf 7449485327) (lf 7449485327)) (node (lf 53331750395977) (lf 96766553096206) (lf 53331750395977) (lf 53331750395977)) (lf 132507057873069)) (node (node (lf 10109185075051545919507) (lf 3342709) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 16443154581) (lf 1004399484933111844) (lf 16443154581) (lf 16443154581)) (node (lf 1777815) (lf 936856485370658884) (lf 1777815) (lf 1777815)) (lf 132507057660081)) (node (node (lf 15033704606) (lf 1135017070347386952) (lf 15033704606) (lf 15033704606)) (node (lf 97926681115941660810297348) (lf 1099008065611399276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 7674638261661448142890) (lf 1843423) (lf 1843423)) (lf 16712114409))) (node (node (node (lf 79791760605864921497911300) (lf 3473693) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128654337392778) (lf 139650057355316) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886871749) (lf 90169349013516) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803303) (lf 134155988795496) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600770206283894702214) (lf 3539279) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288670225) (lf 1004399483054063624) (lf 3288670225) (lf 3288670225)) (node (lf 132505178595529) (lf 10738630676) (lf 132505178595529) (lf 132505178595529)) (lf 8855504637150434525356)) (node (node (lf 12080816274) (lf 3539325) (lf 12080816274) (lf 12080816274)) (node (lf 12282290327) (lf 950367284655325222) (lf 12282290327) (lf 12282290327)) (node (lf 794713) (lf 7674593222366639472676) (lf 794713) (lf 794713)) (lf 68727597867123)) (node (node (lf 88255274378863047984037892) (lf 94567664025616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 846758102933078024) (lf 15503794375) (lf 15503794375)) (node (lf 1013431976446263456) (lf 8781695107665167712298) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 2072701)))) (node (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 109961766567966) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455614601) (lf 7674611221371986198536) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852597349) (lf 129754184122416) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3359023) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 13690896460) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556295) (lf 12617613324) (lf 61028197556295) (lf 61028197556295)) (lf 9150666052578913616040)) (node (node (lf 10035389090457605734408) (lf 3408225) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3691405331) (lf 950350790370050062) (lf 3691405331) (lf 3691405331)) (node (lf 696403) (lf 103365100175396) (lf 696403) (lf 696403)) (lf 1144046262788374734)) (node (node (lf 10671579283) (lf 12215148598) (lf 10671579283) (lf 10671579283)) (node (lf 16912982196) (lf 116011228954686) (lf 16912982196) (lf 16912982196)) (node (lf 1827019) (lf 8707718976887310499876) (lf 1827019) (lf 1827019)) (lf 1135043461982863540))) (node (node (node (lf 13221568645) (lf 3326211) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 11274977320) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 107761266884616) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 1071971073140834384) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167751181) (lf 3391803) (lf 5167751181) (lf 5167751181)) (node (lf 8707709976289488486540) (lf 17046683732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 936836692953399310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727060930667)) (node (node (lf 114910844559501) (lf 3309933) (lf 114910844559501) (lf 114910844559501)) (node (lf 1387172460461703188) (lf 1071972719723921428) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 680007) (lf 1062946279820984368) (lf 680007) (lf 680007)) (lf 111225344864161882050265136)) (node (node (lf 88521357582479) (lf 16107462768) (lf 88521357582479) (lf 88521357582479)) (node (lf 17047216310) (lf 14161526846) (lf 17047216310) (lf 17047216310)) (node (lf 8389369941) (lf 855787294433984550) (lf 8389369941) (lf 8389369941)) (lf 16577880247))) (node (node (node (lf 11208351879) (lf 3490065) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 138550008840236) (lf 128104984289417) (lf 128104984289417)) (node (lf 42336231399437) (lf 792721504743063564) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 8707800059272789360708) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080514063) (lf 3539273) (lf 2080514063) (lf 2080514063)) (node (lf 4228210703) (lf 1144027563506171982) (lf 4228210703) (lf 4228210703)) (node (lf 53331750395921) (lf 1044938477173276686) (lf 53331750395921) (lf 53331750395921)) (lf 139104396091621)) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 950363985986175012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827015) (lf 1062963872007028816) (lf 1827015) (lf 1827015)) (lf 8892402629997261095088)) (node (node (lf 303139) (lf 112163272949836) (lf 303139) (lf 303139)) (node (lf 125907571875973) (lf 16376291444) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843297) (lf 882808892466692138) (lf 1843297) (lf 1843297)) (lf 8523849851))) (node (node (node (lf 110510650499205) (lf 3408159) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416811) (lf 113261912113206) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323589) (lf 846770197829599244) (lf 130306155323589) (lf 130306155323589)) (lf 128108608430249)) (node (node (lf 927828394254614662) (lf 3391829) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62125695672361) (lf 1044951121154342920) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595473) (lf 96766955749396) (lf 132505178595473) (lf 132505178595473)) (lf 1957999)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 12282405033) (lf 1062965521677123622) (lf 12282405033) (lf 12282405033)) (node (lf 15101272265) (lf 846770199440212004) (lf 15101272265) (lf 15101272265)) (lf 68727597867093)) (node (node (lf 125905692598437) (lf 112159850332176) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 765699906710355976) (lf 15503777927) (lf 15503777927)) (node (lf 1925349) (lf 134151828045866) (lf 1925349) (lf 1925349)) (lf 1711436586065690716))))) (node (node (node (node (node (lf 1106053) (lf 139105067180221) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 136349106503696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259986953) (lf 10738532360) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 1044938479454978096) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3178789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416805) (lf 138550679928886) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793800333) (lf 7674638245168773726220) (lf 121509793800333) (lf 121509793800333)) (lf 136904835899561)) (node (node (lf 26939175854089) (lf 3359063) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030833321) (lf 9127485448) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085556881) (lf 1098981673104474132) (lf 123709085556881) (lf 123709085556881)) (lf 8523735119)) (node (node (lf 12282159251) (lf 13087408144) (lf 12282159251) (lf 12282159251)) (node (lf 136351657132200) (lf 14161362986) (lf 136351657132200) (lf 136351657132200)) (node (lf 761931) (lf 7010555471708161441828) (lf 761931) (lf 761931)) (lf 112434676557187077582389300))) (node (node (node (lf 2483101701) (lf 115457101795695841518534718) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 131951999451166) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 882808890184990728) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 134152364916786) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 3162419) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577765) (lf 139651667968076) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 7674728317161321299980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040960235)) (node (node (lf 88520417992841) (lf 3539297) (lf 88520417992841) (lf 88520417992841)) (node (lf 133602945163411) (lf 1071972719321268238) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990867) (lf 792727003643379754) (lf 1990867) (lf 1990867)) (lf 62129856946257)) (node (node (lf 19059671060) (lf 13691805772) (lf 19059671060) (lf 19059671060)) (node (lf 4228309023) (lf 127557510332520) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 127554355527716) (lf 1728667) (lf 1728667)) (lf 8523817079))) (node (node (node (lf 13221666949) (lf 3227913) (lf 13221666949) (lf 13221666949)) (node (lf 11342766217) (lf 139649252048936) (lf 11342766217) (lf 11342766217)) (node (lf 99740291179273090748661770) (lf 720654015100207116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944167) (lf 15570796648) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3547567) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288686607) (lf 136355548954736) (lf 3288686607) (lf 3288686607)) (node (lf 44535523155985) (lf 846767998940528654) (lf 44535523155985) (lf 44535523155985)) (lf 62129722466349)) (node (node (lf 6493974569610265067656) (lf 3441009) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 99517816152213) (lf 96767761342512) (lf 99517816152213) (lf 99517816152213)) (node (lf 581655) (lf 104466222415934) (lf 581655) (lf 581655)) (lf 132507192107217)) (node (node (lf 8191075032088930599054) (lf 16644595832) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 614467) (lf 14161576004) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 8560226090190170095654) (lf 15101305037) (lf 15101305037)) (lf 13872496543863466164312))) (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 352267) (lf 112162266251316) (lf 352267) (lf 352267)) (node (lf 59928551661581) (lf 10738565132) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642341) (lf 8781695128555888640080) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113809185431691) (lf 3457357) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449403407) (lf 950336496316022792) (lf 7449403407) (lf 7449403407)) (node (lf 62128917192721) (lf 8781587005880947834894) (lf 62128917192721) (lf 62128917192721)) (lf 132507057627309)) (node (node (lf 434197) (lf 3187075) (lf 434197) (lf 434197)) (node (lf 11437512780695877238806) (lf 1062965521542905892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002143725928598) (lf 1071984265401319528) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846332147)) (node (node (lf 1368227) (lf 139651063988308) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 7231754255613330292744) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961569) (lf 1098981674580869162) (lf 123709890961569) (lf 123709890961569)) (lf 1007723)))) (node (node (node (node (lf 1597573) (lf 139104127525053) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8855355968876922372112) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 7231862342004387381256) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 104465416306736) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3326245) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292772) (lf 13422461000) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8117504253868195217548) (lf 97865930522636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132506789159081)) (node (node (lf 44531361882121) (lf 3359067) (lf 44531361882121) (lf 44531361882121)) (node (lf 131953275011240) (lf 116011094343692) (lf 131953275011240) (lf 131953275011240)) (node (lf 132505178546321) (lf 8707800032884510294036) (lf 132505178546321) (lf 132505178546321)) (lf 132507192058063)) (node (node (lf 819742003734659206) (lf 13087522846) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228276267) (lf 14161412144) (lf 4228276267) (lf 4228276267)) (node (lf 1007691) (lf 96768029491236) (lf 1007691) (lf 1007691)) (lf 136905641320629))) (node (node (node (lf 4630618117) (lf 1148555360443547838) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 94569274638376) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 12617580552) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906709733) (lf 12752224318) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140957195) (lf 3522869) (lf 1140957195) (lf 1140957195)) (node (lf 103915460010125) (lf 136353267253326) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 127552744914956) (lf 113813078204559) (lf 113813078204559)) (lf 16846282987)) (node (node (lf 114909770817679) (lf 3178857) (lf 114909770817679) (lf 114909770817679)) (node (lf 1089970077883973778) (lf 116011094409236) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762089264516544363790356) (lf 882798996190953514) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129856716849)) (node (node (lf 1302559) (lf 1335380) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 134154580099188) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 846770199574429734) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523800631))) (node (node (node (lf 1006706695) (lf 3244301) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 109962706092076) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 78074720927756) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 16376103028) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 3260741) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485351) (lf 139654620758136) (lf 7449485351) (lf 7449485351)) (node (lf 62128917192783) (lf 846773496498749454) (lf 62128917192783) (lf 62128917192783)) (lf 110016824868412175078228012)) (node (node (lf 7674638256168252850312) (lf 3178869) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16443220149) (lf 114359947386960) (lf 16443220149) (lf 16443220149)) (node (lf 1827033) (lf 130854501482606) (lf 1827033) (lf 1827033)) (lf 132507191877809)) (node (node (lf 8191210140077751713934) (lf 918844288233209928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 1071984268823871592) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 127554489745446) (lf 778319) (lf 778319)) (lf 1693419988264484952))) (node (node (node (lf 4899086345) (lf 3375389) (lf 4899086345) (lf 4899086345)) (node (lf 128654404575394) (lf 131953475846196) (lf 128654404575394) (lf 128654404575394)) (node (lf 100344827939109294114947084) (lf 7010501415318493364236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 130855843250256) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955787) (lf 3440975) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 1004392885984198664) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 130851414065166) (lf 132505178595533) (lf 132505178595533)) (lf 139104127393965)) (node (node (lf 5704687637) (lf 3416479) (lf 5704687637) (lf 5704687637)) (node (lf 12282388631) (lf 14966620196) (lf 12282388631) (lf 12282388631)) (node (lf 729173) (lf 16375873652) (lf 729173) (lf 729173)) (lf 16846315699)) (node (node (lf 29140078370853) (lf 8264898028930557345808) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528711) (lf 6493893499862860808200) (lf 4899528711) (lf 4899528711)) (node (lf 8302034753247350751392) (lf 107763548586026) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 17114816755)))) (node (node (node (node (lf 1204363) (lf 1139548160517701820) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 98966650126366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 8560036922513145774088) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 9002947953457562779696) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3391789) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 138551887888456) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 1044938477039058956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8855486620552901755048)) (node (node (lf 82209907429028706310520840) (lf 3539291) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1080961228892078224) (lf 1098994316951322636) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906966672) (lf 130851816718356) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 9372026984762366017742)) (node (node (lf 1261056275651919880) (lf 13087637548) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1414197357364789290) (lf 1044951123972915250) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1810635) (lf 1044938478649671716) (lf 1810635) (lf 1810635)) (lf 136905641205941))) (node (node (node (lf 9463472261) (lf 3162371) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 109962437656616) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 104462731952136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 13154877508) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167521805) (lf 3506487) (lf 5167521805) (lf 5167521805)) (node (lf 6936768500368374268044) (lf 16107044948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 765699907113009166) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 15772246187)) (node (node (lf 114908697043081) (lf 3178861) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412517) (lf 950373880517230612) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 11409817642) (lf 729159) (lf 729159)) (lf 62129454063665)) (node (node (lf 10551960982613777367054) (lf 15033720928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341855) (lf 1827004) (lf 8523341855) (lf 8523341855)) (node (lf 8389402717) (lf 8560081975002093977638) (lf 8389402717) (lf 8389402717)) (lf 16712130791))) (node (node (node (lf 11208302727) (lf 3408145) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 123156845821996) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921925) (lf 7674512144379207122956) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911047) (lf 130854635290686) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3408201) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228210727) (lf 1008919572671791182) (lf 4228210727) (lf 4228210727)) (node (lf 62127843418185) (lf 855787292823371790) (lf 62127843418185) (lf 62127843418185)) (lf 139104127639757)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 950357388916310052) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728711) (lf 1062957274937262148) (lf 1728711) (lf 1728711)) (lf 132506789224625)) (node (node (lf 123156108132496) (lf 1144024269602144328) (lf 123156108132496) (lf 123156108132496)) (node (lf 97926681115943859833552900) (lf 15839420524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 8707655929791062081578) (lf 1827023) (lf 1827023)) (lf 16712016089))) (node (node (node (lf 92918464454791) (lf 3490077) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 900818887158333492) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 846767998806310924) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 130857722298476) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927820697673220230) (lf 3244369) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703081) (lf 116011094310920) (lf 7583703081) (lf 7583703081)) (node (lf 114912858284177) (lf 90169885884436) (lf 114912858284177) (lf 114912858284177)) (lf 9298240007368015970476)) (node (node (lf 98966046916740) (lf 3359103) (lf 98966046916740) (lf 98966046916740)) (node (lf 16577388711) (lf 936839987528859686) (lf 16577388711) (lf 16577388711)) (node (lf 8120901705) (lf 8560036937906308562980) (lf 8120901705) (lf 8120901705)) (lf 66528306159701)) (node (node (lf 88255274414894044026257412) (lf 98965710602256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 7231790284410349322248) (lf 13490512007) (lf 13490512007)) (node (lf 942115) (lf 127554758180906) (lf 942115) (lf 942115)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1597587) (lf 14093884496544902529118) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 112160789856286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 846773496096096264) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 134152230699056) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3457327) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884139) (lf 123158993305676) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 7231979437793722482700) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1925227)) (node (node (lf 79724190736521) (lf 3440993) (lf 79724190736521) (lf 79724190736521)) (node (lf 7717969971) (lf 116011094360078) (lf 7717969971) (lf 7717969971)) (node (lf 680003) (lf 11007164452) (lf 680003) (lf 680003)) (lf 1144046262788341966)) (node (node (lf 10671579275) (lf 13087719478) (lf 10671579275) (lf 10671579275)) (node (lf 16912982188) (lf 107764756668484) (lf 16912982188) (lf 16912982188)) (node (lf 2056415) (lf 104464611000356) (lf 2056415) (lf 2056415)) (lf 1117027414004498612))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 123156577386536) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 8560226073697495678984) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 1098992670905106512) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 131956428636256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1062937482520002574) (lf 1712209) (lf 1712209)) (lf 62129722712141)) (node (node (lf 97317584773257) (lf 3342701) (lf 97317584773257) (lf 97317584773257)) (node (lf 12685058227) (lf 14161182740) (lf 12685058227) (lf 12685058227)) (node (lf 974931) (lf 1098975076840013872) (lf 974931) (lf 974931)) (lf 13577312605488510795824)) (node (node (lf 105014166282391) (lf 16107724912) (lf 105014166282391) (lf 105014166282391)) (node (lf 139650796011678) (lf 950373883738456132) (lf 139650796011678) (lf 139650796011678)) (node (lf 761941) (lf 1044938478783889446) (lf 761941) (lf 761941)) (lf 17114783975))) (node (node (node (lf 13355835527) (lf 3522833) (lf 13355835527) (lf 13355835527)) (node (lf 15637749897) (lf 139649520484396) (lf 15637749897) (lf 15637749897)) (node (lf 59928551710733) (lf 103364831576076) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266164902) (lf 114362363281476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 3293515) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600043) (lf 1117015860944044116) (lf 7449600043) (lf 7449600043)) (node (lf 62127843418129) (lf 1062952875682791438) (lf 62127843418129) (lf 62127843418129)) (lf 132507057823949)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 950367284521107492) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 1071971071261786192) (lf 2023647) (lf 2023647)) (lf 1085498367919390896)) (node (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 1026932878649893058) (lf 5239505895649074839560) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 12986944728738600517712) (lf 936852087995236394) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8389615723))) (node (node (node (lf 110512261111941) (lf 3440927) (lf 110512261111941) (lf 110512261111941)) (node (lf 24741897609229) (lf 12214501430) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 7010528436916257636364) (lf 114912724033677) (lf 114912724033677)) (lf 136905372803301)) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 1044957718224109576) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556937) (lf 97866467393556) (lf 123709085556937) (lf 123709085556937)) (lf 69826572574799)) (node (node (lf 253975) (lf 3473791) (lf 253975) (lf 253975)) (node (lf 16711606453) (lf 1098994318696153126) (lf 16711606453) (lf 16711606453)) (node (lf 16711950553) (lf 7010528450110397169700) (lf 16711950553) (lf 16711950553)) (lf 68727597867061)) (node (node (lf 99517145063557) (lf 113259361976336) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 792721504474628104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 97868346441776) (lf 1990885) (lf 1990885)) (lf 14020088513050675347548))))) (node (node (node (node (node (lf 1138821) (lf 139104664527069) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 138548129792016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 6125057697579801018376) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 1062952877964492848) (lf 1892547) (lf 1892547))) (node (node (lf 900812293645844612) (lf 3195173) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926672416781) (lf 139650191573046) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 8707655913298387664908) (lf 130305886822541) (lf 130305886822541)) (lf 128108474212521)) (node (node (lf 44531361898505) (lf 3424599) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030833297) (lf 14161084424) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 12617678868) (lf 132505178579089) (lf 132505178579089)) (lf 140203907735787)) (node (node (lf 10671546503) (lf 10603487262) (lf 10671546503) (lf 10671546503)) (node (lf 16644489396) (lf 116011094638640) (lf 16644489396) (lf 16644489396)) (node (lf 1007709) (lf 7674638258362913259556) (lf 1007709) (lf 1007709)) (lf 112434528969722038816768052))) (node (node (node (lf 4630585349) (lf 140204578824383) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 136350046027806) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 936852085713534984) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564549) (lf 936853188714823742) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3309875) (lf 13624500363) (lf 13624500363)) (node (lf 103915728511117) (lf 13825114190) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967755) (lf 107761535320076) (lf 131405666967755) (lf 131405666967755)) (lf 16846266603)) (node (node (lf 97316511015049) (lf 3162467) (lf 97316511015049) (lf 97316511015049)) (node (lf 819754100241744018) (lf 14161133582) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1728659) (lf 801734202898137130) (lf 1728659) (lf 1728659)) (lf 62129856946225)) (node (node (lf 19059671052) (lf 13825761358) (lf 19059671052) (lf 19059671052)) (node (lf 8523341879) (lf 129756533588076) (lf 8523341879) (lf 8523341879)) (node (lf 2056395) (lf 129753378816036) (lf 2056395) (lf 2056395)) (lf 8121147447))) (node (node (node (lf 13221798021) (lf 3293449) (lf 13221798021) (lf 13221798021)) (node (lf 15637749927) (lf 8855446054063609479208) (lf 15637749927) (lf 15637749927)) (node (lf 13893214411) (lf 6493893502061884063756) (lf 13893214411) (lf 13893214411)) (node (lf 7047274535) (lf 1071986466303623276) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787525) (lf 3178821) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485355) (lf 138554572243056) (lf 7449485355) (lf 7449485355)) (node (lf 53331750412361) (lf 91268994875406) (lf 53331750412361) (lf 53331750412361)) (lf 68726792233005)) (node (node (lf 7674566190327676371080) (lf 3457393) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702322573477) (lf 14161510560) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 114361827065936) (lf 974871) (lf 974871)) (lf 132507192107185)) (node (node (lf 8191210140627843104918) (lf 16912769148) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 1062965524495695952) (lf 1614019) (lf 1614019)) (node (lf 16980386013) (lf 8707800042780114944038) (lf 16980386013) (lf 16980386013)) (lf 1693419988264583272))) (node (node (node (lf 1140924423) (lf 3473689) (lf 1140924423) (lf 1140924423)) (node (lf 876587) (lf 113261777895476) (lf 876587) (lf 876587)) (node (lf 100344827939109294114947140) (lf 6272631652368769122316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 127557308317776) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 87420906365063) (lf 3490125) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600015) (lf 950337595827666952) (lf 7449600015) (lf 7449600015)) (node (lf 101553901283135817486237712) (lf 114358739402766) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 139104127590605)) (node (node (lf 696341) (lf 3219847) (lf 696341) (lf 696341)) (node (lf 11437512784544503480342) (lf 1071972720797663268) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288981) (lf 15570567272) (lf 6510288981) (lf 6510288981)) (lf 16443662515)) (node (node (lf 1400995) (lf 1144037463741677664) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 7674476113383164837896) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 12617859114) (lf 123709890896033) (lf 123709890896033)) (lf 17114833147)))) (node (node (node (node (lf 1138823) (lf 1139548161054703836) (lf 1138823) (lf 1138823)) (node (lf 3691323431) (lf 9371873810140984098832) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877828) (lf 8560027915313891016712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 107763951239216) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3162407) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292748) (lf 123158724870216) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 855787292689154060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136904835670185)) (node (node (lf 44533509398541) (lf 3391835) (lf 44533509398541) (lf 44533509398541)) (node (lf 1080961228892078224) (lf 122608164110348) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132506252353681) (lf 8781587009179482718228) (lf 132506252353681) (lf 132506252353681)) (lf 140203907735759)) (node (node (lf 153933104447496) (lf 11275624488) (lf 153933104447496) (lf 153933104447496)) (node (lf 172631513350194) (lf 14966718512) (lf 172631513350194) (lf 172631513350194)) (node (lf 12765696389844770111562) (lf 97867541135396) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 139104664576181))) (node (node (node (lf 2483200005) (lf 1148555359906676926) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 98967321215016) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 7231979435594699227144) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 936856487249707076) (lf 16443580645) (lf 16443580645))) (node (node (lf 3020005387) (lf 3359031) (lf 3020005387) (lf 3020005387)) (node (lf 130304812884133) (lf 138552290541646) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717199) (lf 129751768203276) (lf 131405532717199) (lf 131405532717199)) (lf 16040943819)) (node (node (lf 114910844559503) (lf 3211625) (lf 114910844559503) (lf 114910844559503)) (node (lf 1089971177395601554) (lf 950363984912433172) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 1044928582776586282) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129722695761)) (node (node (lf 1288081172555022350) (lf 688195) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4228309023) (lf 1540179) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 93469628776486) (lf 1810525) (lf 1810525)) (lf 7986798647))) (node (node (node (lf 2617319431) (lf 3293453) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 112161729380396) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893197963) (lf 720657313635139596) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 7674728344649111994430) (lf 15638257863) (lf 15638257863))) (node (node (lf 918813498284261508) (lf 3293509) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259855) (lf 139654889193596) (lf 4228259855) (lf 4228259855)) (node (lf 53331750412305) (lf 7674638246268285353998) (lf 53331750412305) (lf 53331750412305)) (lf 139104396091627)) (node (node (lf 7674638256168252833928) (lf 3277173) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148056213) (lf 130856044986478) (lf 12148056213) (lf 12148056213)) (node (lf 1777863) (lf 1540256) (lf 1777863) (lf 1777863)) (lf 132507057856721)) (node (node (lf 123705863954577) (lf 927851487487967304) (lf 123705863954577) (lf 123705863954577)) (node (lf 46734412161093) (lf 1099005866588143720) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 129753513033766) (lf 1040479) (lf 1040479)) (lf 1693419988130267224))) (node (node (node (lf 40134926016521) (lf 3391773) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 136351522422836) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114897932) (lf 7231862344203410636812) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205487820840) (lf 134154378182736) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113810124955783) (lf 3457359) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288702993) (lf 950350789967396872) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 765699907515662356) (lf 114912858316945) (lf 114912858316945)) (lf 9298240007368016167116)) (node (node (lf 98966046916740) (lf 3441021) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819292327) (lf 116011094556710) (lf 12819292327) (lf 12819292327)) (node (lf 6510288969) (lf 6494001601647080685604) (lf 6510288969) (lf 6510288969)) (lf 9224480056519836713138)) (node (node (lf 88253503491431971867082756) (lf 8855193839290336739344) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912794631) (lf 846754804398145544) (lf 6912794631) (lf 6912794631)) (node (lf 1013431976714764448) (lf 8560226092389193351210) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 17114816747)))) (node (node (node (node (lf 1335435) (lf 9335178535360133824700) (lf 1335435) (lf 1335435)) (node (lf 819747502366670982) (lf 810734799982854174) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 91268592222216) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876069) (lf 114361021104176) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3457325) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 139651399532616) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 1062952875548573708) (lf 1695823) (lf 1695823)) (lf 9150634525732254580904)) (node (node (lf 10035389090457605750796) (lf 3318163) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1466419) (lf 950340894765252622) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 134150351650836) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1144046262788374758)) (node (node (lf 153937533648904) (lf 12080930868) (lf 153937533648904) (lf 153937533648904)) (node (lf 139100905971885) (lf 1062965522482430002) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056413) (lf 1062952877159186468) (lf 2056413) (lf 2056413)) (lf 139104664461493))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 112161460944936) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769480) (lf 7674728314962298044424) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 1044949475376562256) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 3522871) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 16643981396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 792721504877281294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9224444023324234301610)) (node (node (lf 97317584773261) (lf 3195245) (lf 97317584773261) (lf 97317584773261)) (node (lf 64324987412501) (lf 1044951121959649300) (lf 64324987412501) (lf 64324987412501)) (node (lf 974937) (lf 103365905481776) (lf 974937) (lf 974937)) (lf 13577312605488510992464)) (node (node (lf 88521357615247) (lf 15033172035) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551833759) (lf 1071972722542493758) (lf 140200551833759) (lf 140200551833759)) (node (lf 794717) (lf 8707655927592038826022) (lf 794717) (lf 794717)) (lf 16712130743))) (node (node (node (lf 13355786375) (lf 3440913) (lf 13355786375) (lf 13355786375)) (node (lf 11879653513) (lf 131952938975276) (lf 11879653513) (lf 11879653513)) (node (lf 59928820162635) (lf 81373255860236) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911015) (lf 134153170223166) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401540) (lf 3424585) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2886000655) (lf 1080977167783460942) (lf 2886000655) (lf 2886000655)) (node (lf 44535388905489) (lf 882808890587643918) (lf 44535388905489) (lf 44535388905489)) (lf 139104127639725)) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 116011094540324) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023635) (lf 13154648132) (lf 2023635) (lf 2023635)) (lf 1085498367919587536)) (node (node (lf 123156108132496) (lf 927853686511222860) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840344261) (lf 15839518828) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 96768432144426) (lf 2089183) (lf 2089183)) (lf 1121531563521933528))) (node (node (node (lf 110512261111943) (lf 3522845) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131685) (lf 109963377180726) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 91268860657676) (lf 130305886871693) (lf 130305886871693)) (lf 136904835915977)) (node (node (lf 927828394321764490) (lf 3293521) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7583703057) (lf 950363984107126792) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353743) (lf 91269397528596) (lf 132506252353743) (lf 132506252353743)) (lf 9298226494919463764140)) (node (node (lf 98966046916740) (lf 3383707) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015642841255) (lf 950373881725190182) (lf 105015642841255) (lf 105015642841255)) (node (lf 729161) (lf 91270471270436) (lf 729161) (lf 729161)) (lf 68727329415253)) (node (node (lf 99517413531813) (lf 100065222246416) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 7674512142180183867400) (lf 15503843527) (lf 15503843527)) (node (lf 106994141370981130044981282) (lf 129753781469226) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1711436586065756268)))) (node (node (node (node (lf 7158066364012550996100) (lf 14093884496544902398014) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 113260301500446) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 7674638242969750470664) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 936852088532107314) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403045515) (lf 3211569) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125901) (lf 131955086458956) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 7674701295563557027852) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449976939)) (node (node (lf 88520417992845) (lf 3473761) (lf 88520417992845) (lf 88520417992845)) (node (lf 92487031301390908245950482) (lf 855762000096509966) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 942163) (lf 765703206855852070) (lf 942163) (lf 942163)) (lf 1144045712696983758)) (node (node (lf 86871821664394) (lf 13423108168) (lf 86871821664394) (lf 86871821664394)) (node (lf 138551150149804) (lf 116011631607876) (lf 138551150149804) (lf 138551150149804)) (node (lf 1826971) (lf 8560226089090658467876) (lf 1826971) (lf 1826971)) (lf 1135041812513980596))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 11879653543) (lf 131952670539816) (lf 11879653543) (lf 11879653543)) (node (lf 5167996939) (lf 114358336749576) (lf 5167996939) (lf 5167996939)) (node (lf 15369543845) (lf 13960183888) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3506491) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 136354475212896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 10738581518) (lf 44535523156041) (lf 44535523156041)) (lf 68726792478797)) (node (node (lf 114909770817673) (lf 3285391) (lf 114909770817673) (lf 114909770817673)) (node (lf 12148170917) (lf 91270203203622) (lf 12148170917) (lf 12148170917)) (node (lf 679959) (lf 11812470832) (lf 679959) (lf 679959)) (lf 13577312605488242360368)) (node (node (lf 105014166282383) (lf 16643981347) (lf 105014166282383) (lf 105014166282383)) (node (lf 17047216286) (lf 1062965523690389572) (lf 17047216286) (lf 17047216286)) (node (lf 8389369933) (lf 12617826342) (lf 8389369933) (lf 8389369933)) (lf 17114783927))) (node (node (node (lf 11208417415) (lf 3391763) (lf 11208417415) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 918828887621337132) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 936836692819181580) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 127556503011396) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3375437) (lf 5301739535) (lf 5301739535)) (node (lf 7449436175) (lf 1117024657037197396) (lf 7449436175) (lf 7449436175)) (node (lf 62128917192777) (lf 1071960074937548814) (lf 62128917192777) (lf 62128917192777)) (lf 132507057823917)) (node (node (lf 172051) (lf 3473785) (lf 172051) (lf 172051)) (node (lf 11437260579116744491030) (lf 950373881590972452) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023623) (lf 1098992669026058320) (lf 2023623) (lf 2023623)) (lf 1085498367650955440)) (node (node (lf 352291) (lf 123158389325908) (lf 352291) (lf 352291)) (node (lf 918844288368394372) (lf 720652915320127496) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944728738600517712) (lf 1044938479052324906) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1024123))) (node (node (node (lf 110512261177481) (lf 3473695) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403964965) (lf 123157516910646) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960662733) (lf 8707628891700623392780) (lf 130306960662733) (lf 130306960662733)) (lf 132506789388489)) (node (node (lf 9346855575561) (lf 3473749) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695639569) (lf 1062965519663857672) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178579145) (lf 936852086518841364) (lf 132505178579145) (lf 132505178579145)) (lf 8523751535)) (node (node (lf 450583) (lf 3506559) (lf 450583) (lf 450583)) (node (lf 16711606441) (lf 14161330214) (lf 16711606441) (lf 16711606441)) (node (lf 16711885001) (lf 8707628904894762926116) (lf 16711885001) (lf 16711885001)) (lf 66528306045013)) (node (node (lf 99517413499013) (lf 9664364560) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 103364831543304) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 855787295105073200) (lf 1876163) (lf 1876163)) (lf 1711436585663037532))))) (node (node (node (node (node (lf 1204357) (lf 139104664527037) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 139647641436176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 6493992579054663139336) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 1071960077219250224) (lf 1892515) (lf 1892515))) (node (node (lf 900812294115631238) (lf 3227941) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59926403915789) (lf 112163608428616) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 8781442889593360089100) (lf 130306960629901) (lf 130306960629901)) (lf 136905372803273)) (node (node (lf 44533509398543) (lf 3473751) (lf 44533509398543) (lf 44533509398543)) (node (lf 132503030800529) (lf 950340894631034892) (lf 132503030800529) (lf 132503030800529)) (node (lf 132506252353737) (lf 104463537258516) (lf 132506252353737) (lf 132506252353737)) (lf 132507192090831)) (node (node (lf 12282224791) (lf 10940039198) (lf 12282224791) (lf 12282224791)) (node (lf 16644489384) (lf 950373882396278832) (lf 16644489384) (lf 16644489384)) (node (lf 680011) (lf 8560081973902582349860) (lf 680011) (lf 680011)) (lf 112434676543674628493180980))) (node (node (node (lf 1409392645) (lf 140204310388927) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 138549069316126) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013001) (lf 1044938476770623496) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564517) (lf 1044939579771912254) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3326259) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 123159127523406) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967751) (lf 8707800028486463782924) (lf 131405666967751) (lf 131405666967751)) (lf 15906726091)) (node (node (lf 114908697059465) (lf 3309923) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089971177462849698) (lf 950349691261059092) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 64327135043605) (lf 103365502828586) (lf 64327135043605) (lf 64327135043605)) (lf 62129856913489)) (node (node (lf 156136825323532) (lf 13826023502) (lf 156136825323532) (lf 156136825323532)) (node (lf 516127) (lf 129757338894444) (lf 516127) (lf 516127)) (node (lf 1663131) (lf 130852890460196) (lf 1663131) (lf 1663131)) (lf 8523800691))) (node (node (node (lf 7231862348606289805445) (lf 3326217) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 98967589650476) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 846754804666581004) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 15839232108) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 3195205) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259879) (lf 139654083887216) (lf 4228259879) (lf 4228259879)) (node (lf 62127843434569) (lf 846770197963816974) (lf 62127843434569) (lf 62127843434569)) (lf 110016824881924623630630956)) (node (node (lf 7674638247921714299016) (lf 3482023) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12685058213) (lf 14966816928) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038938879508502) (lf 127555966599272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132507192074449)) (node (node (lf 8191210140627843104910) (lf 16913031292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 14161674320) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 114360350015526) (lf 16980353229) (lf 16980353229)) (lf 1693419988264583256))) (node (node (node (lf 2751537159) (lf 3490073) (lf 2751537159) (lf 2751537159)) (node (lf 129204227498123) (lf 12080283700) (lf 129204227498123) (lf 129204227498123)) (node (lf 100344237589254090412032012) (lf 6493992581253686394892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642281) (lf 9003074071839315427408) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113809185431687) (lf 3359055) (lf 113809185431687) (lf 113809185431687)) (node (lf 11142328850567661961254) (lf 950340894362599432) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912858317001) (lf 8781695092272004923406) (lf 114912858317001) (lf 114912858317001)) (lf 139104127590573)) (node (node (lf 5704687637) (lf 3375485) (lf 5704687637) (lf 5704687637)) (node (lf 12819292339) (lf 1098994318561935396) (lf 12819292339) (lf 12819292339)) (node (lf 5973385289) (lf 15839002732) (lf 5973385289) (lf 5973385289)) (lf 16846348531)) (node (node (lf 1466531) (lf 86871082516496) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 76974940848136) (lf 5302198343) (lf 5302198343)) (node (lf 123709622460577) (lf 8707718980185845383210) (lf 123709622460577) (lf 123709622460577)) (lf 16980599027)))) (node (node (node (node (lf 1204359) (lf 1139548161054703804) (lf 1204359) (lf 1204359)) (node (lf 3691307015) (lf 92369580261406) (lf 3691307015) (lf 3691307015)) (node (lf 99135164195684672269221896) (lf 90169080578056) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 8707800048277673082928) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3227943) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292645) (lf 131954818023496) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 882808890453426188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9150666052579048063176)) (node (node (lf 44533509398537) (lf 3440987) (lf 44533509398537) (lf 44533509398537)) (node (lf 131953275011216) (lf 950373879980359692) (lf 131953275011216) (lf 131953275011216)) (node (lf 8855446076609906966728) (lf 114359142055956) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 140203773485263)) (node (node (lf 1261056275651919880) (lf 13087604776) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 172631513350186) (lf 116011094655026) (lf 172631513350186) (lf 172631513350186)) (node (lf 1827037) (lf 882808892064038948) (lf 1827037) (lf 1827037)) (lf 139104933028069))) (node (node (node (lf 4630683653) (lf 1148553160883421374) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 810740297540993064) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 7674701293364533772296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 1044942878306795588) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167489035) (lf 3408183) (lf 5167489035) (lf 5167489035)) (node (lf 130303739076749) (lf 139651802185806) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 134149814779916) (lf 131405532684431) (lf 131405532684431)) (lf 16040943787)) (node (node (lf 88520417976457) (lf 3309929) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 950367283447365652) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 1062942981286101034) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 62129722695729)) (node (node (lf 1288081174635470870) (lf 1597524) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8523341879) (lf 1728700) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 846773498109362214) (lf 6510321749) (lf 6510321749)) (lf 16712130803))) (node (node (node (lf 9597689991) (lf 3326221) (lf 9597689991) (lf 9597689991)) (node (lf 11342749833) (lf 113261241024556) (lf 11342749833) (lf 11342749833)) (node (lf 8634004080183119200394) (lf 6567707499954620760076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 8560172060188781084734) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 3342661) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600049) (lf 1080973869248577608) (lf 7449600049) (lf 7449600049)) (node (lf 62127843434513) (lf 8781442890692871716878) (lf 62127843434513) (lf 62127843434513)) (lf 132507057873101)) (node (node (lf 3422724115) (lf 3309941) (lf 3422724115) (lf 3422724115)) (node (lf 16443154597) (lf 950350791846445092) (lf 16443154597) (lf 16443154597)) (node (lf 2023641) (lf 12751994942) (lf 2023641) (lf 2023641)) (lf 132507057856689)) (node (node (lf 10805821584) (lf 1080973874818842696) (lf 10805821584) (lf 10805821584)) (node (lf 97926681079912863791333380) (lf 15570985064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 846773498377797674) (lf 778271) (lf 778271)) (lf 16712130793))) (node (node (node (lf 4899282953) (lf 3440925) (lf 4899282953) (lf 4899282953)) (node (lf 1053936882281627786) (lf 138550545711156) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323595) (lf 8707601870102859120652) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807456308923179341512744) (lf 129757942218856) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 711647915559436422) (lf 3490127) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7583703085) (lf 950356287525617672) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573321) (lf 103364831641620) (lf 123709085573321) (lf 123709085573321)) (lf 9298240007368016167084)) (node (node (lf 10000416900) (lf 3506557) (lf 10000416900) (lf 10000416900)) (node (lf 12819292311) (lf 950363986120392742) (lf 12819292311) (lf 12819292311)) (node (lf 8120967257) (lf 846768000416923684) (lf 8120967257) (lf 8120967257)) (lf 2007157)) (node (node (lf 88255274414894044227608610) (lf 9150341744470226436112) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893181639) (lf 78074452492296) (lf 13893181639) (lf 13893181639)) (node (lf 1013431976714698912) (lf 114360618450986) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1144052860663513322)))) (node (node (node (node (lf 1597579) (lf 1139544861982818492) (lf 1597579) (lf 1597579)) (node (lf 1035927981128999074) (lf 100066161770526) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035271) (lf 846770197561163784) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315726437) (lf 8781695110963702595632) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403029131) (lf 3506477) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 113263388508236) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 1071960074803331084) (lf 61028331806735) (lf 61028331806735)) (lf 9150666052579047833768)) (node (node (lf 10035389090457605750792) (lf 3375457) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3691421747) (lf 950349690858405902) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609772716176) (lf 765702107344224292) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1080995317913796814)) (node (node (lf 153937533632520) (lf 13087703092) (lf 153937533632520) (lf 153937533632520)) (node (lf 12685050028) (lf 14161428530) (lf 12685050028) (lf 12685050028)) (node (lf 1810587) (lf 12617809956) (lf 1810587) (lf 1810587)) (lf 1135043461982863588))) (node (node (node (lf 11074084997) (lf 3293443) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 113260972589096) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443753096) (lf 8560172030501967134728) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 1062963873886077008) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167489029) (lf 3359035) (lf 5167489029) (lf 5167489029)) (node (lf 8707655931444491223180) (lf 16912449620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 103364831592462) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1941613)) (node (node (lf 114909770817677) (lf 3244397) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987297813) (lf 1062965520469164052) (lf 64324987297813) (lf 64324987297813)) (node (lf 729111) (lf 936845490254381104) (lf 729111) (lf 729111)) (lf 13577312605488510992432)) (node (node (lf 105014166282395) (lf 15033983072) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819284126) (lf 1098994320306765886) (lf 12819284126) (lf 12819284126)) (node (lf 6241820749) (lf 96768163708966) (lf 6241820749) (lf 6241820749)) (lf 17114783987))) (node (node (node (lf 10134610055) (lf 3457297) (lf 10134610055) (lf 10134610055)) (node (lf 15637815465) (lf 136350985551916) (lf 15637815465) (lf 15637815465)) (node (lf 59928551710789) (lf 765699906978791436) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 8560226106682844512324) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 7449436199) (lf 1135020364117213262) (lf 7449436199) (lf 7449436199)) (node (lf 62128917192781) (lf 936852086116188174) (lf 62128917192781) (lf 62128917192781)) (lf 130307900154029)) (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 122608164306980) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 1044949473497514064) (lf 1728663) (lf 1728663)) (lf 1085498367919587504)) (node (node (lf 15033704592) (lf 112161125466188) (lf 15033704592) (lf 15033704592)) (node (lf 112713432342661) (lf 15973638254) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 855787294702420010) (lf 1826975) (lf 1826975)) (lf 2056315))) (node (node (node (lf 92918464454789) (lf 3359007) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131661) (lf 112162400469046) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 6494019602851450667020) (lf 121510062301381) (lf 121510062301381)) (lf 136904835915945)) (node (node (lf 927828394321764486) (lf 3375445) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941055115281) (lf 950367282642059272) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573265) (lf 93468420816916) (lf 123709085573265) (lf 123709085573265)) (lf 9298240007367613317292)) (node (node (lf 12080816260) (lf 3408255) (lf 12080816260) (lf 12080816260)) (node (lf 9076653868811560468630) (lf 1044951123167608870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991321) (lf 6494019616045590200356) (lf 991321) (lf 991321)) (lf 68727597867109)) (node (node (lf 95119098552453) (lf 109960827043856) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 81372987424776) (lf 13893165191) (lf 13893165191)) (node (lf 1892581) (lf 130853293113386) (lf 1892581) (lf 1892581)) (lf 1711436586065756252)))) (node (node (node (node (lf 872488965) (lf 14093884496544365527102) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 10603888670) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 8560081958509419560968) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 1044938479589195826) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3244337) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 136353133035596) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 8707718963693170966540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7315742795)) (node (node (lf 97316511015053) (lf 3490145) (lf 97316511015053) (lf 97316511015053)) (node (lf 100617462112403) (lf 950363984509779982) (lf 100617462112403) (lf 100617462112403)) (node (lf 679955) (lf 103365234393126) (lf 679955) (lf 679955)) (lf 1974385)) (node (node (lf 19059081228) (lf 13423370312) (lf 19059081228) (lf 19059081228)) (node (lf 1564735) (lf 114361826435152) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 8707800041680603316260) (lf 1728715) (lf 1728715)) (lf 1135043461982748852))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 136350717116456) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302214667) (lf 127552476479496) (lf 5302214667) (lf 5302214667)) (node (lf 9003074085041038983332) (lf 1062977068025610344) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787531) (lf 3522875) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288686631) (lf 138553498501216) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412365) (lf 846766899428884494) (lf 53331750412365) (lf 53331750412365)) (lf 68727060930637)) (node (node (lf 114910844559497) (lf 3375473) (lf 114910844559497) (lf 114910844559497)) (node (lf 16443154611) (lf 116009618112550) (lf 16443154611) (lf 16443154611)) (node (lf 778311) (lf 103366039699506) (lf 778311) (lf 778311)) (lf 13577312604388730732592)) (node (node (lf 105014032031887) (lf 16644333688) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796011678) (lf 1071972722945146948) (lf 139650796011678) (lf 139650796011678)) (node (lf 761933) (lf 104464745218086) (lf 761933) (lf 761933)) (lf 16577781943))) (node (node (node (lf 13356032135) (lf 3375385) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1062937482385784844) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 129755526299716) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301854223) (lf 3391821) (lf 5301854223) (lf 5301854223)) (node (lf 4228177935) (lf 1135039055815114836) (lf 4228177935) (lf 4228177935)) (node (lf 53331750363153) (lf 12617629710) (lf 53331750363153) (lf 53331750363153)) (lf 139104396091597)) (node (node (lf 5704425491) (lf 3506553) (lf 5704425491) (lf 5704425491)) (node (lf 11437512784544503578662) (lf 1044951123033391140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1630359) (lf 13959954512) (lf 1630359) (lf 1630359)) (lf 1085497268139327664)) (node (node (lf 417827) (lf 131954482479188) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 6493884492663606050824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 1062952877561839658) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1040507))) (node (node (node (lf 756683911430455428) (lf 3490079) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964941) (lf 131953610063926) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 93467883945996) (lf 130306155323533) (lf 130306155323533)) (lf 132506789388457)) (node (node (lf 26939175854093) (lf 3490133) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124826914660876304) (lf 1071972718918615048) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912724066449) (lf 1062952876085444628) (lf 114912724066449) (lf 114912724066449)) (lf 7584211023)) (node (node (lf 3691241495) (lf 3539327) (lf 3691241495) (lf 3691241495)) (node (lf 16711590057) (lf 122608164356138) (lf 16711590057) (lf 16711590057)) (node (lf 136354476007624) (lf 93469494558756) (lf 136354476007624) (lf 136354476007624)) (lf 66528305913909)) (node (node (lf 125906229502117) (lf 123154966773776) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 936836692550746120) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 882808892869345328) (lf 1876131) (lf 1876131)) (lf 139105067245805))))))
set_option maxRecDepth 524288 in
private def p37304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40262b684df0bb9401e4b9897510d6068a802c5b51f29400e37e873ca0033e540bd8923035e220646188809fff170c28185ea9ffb0ebc40e4ffb8b5220427fcc95b11613fde2da85711f2a06447fac91b1fe7256c4314ff18f661ebc3094f999d1e3e627f7c96b12d21fe27f6c54710be25d44814feb8e1a12c27d3c5c90bba245c4ba817b074e3e9a7d7cfaf10ed3fa625487169fcf1fb43f586129fcb05b400980d29fc7148c3f5876c9fc318ac3494fdf85ba381a7eec0e909653f6e490891e9fb31a8c3a08f3a9faf05942dd81a310da25ac430817b0ad606427eac15306493f4e0b285bb03453f460d18fcf9ec221827e6c17b1ea606ba7e5ce9503213f262d78e7d123225ac4368fc782ca068a044c18507e6158a043c087000602227e2c5c510213da633d8f689e3f19243158f1e9f870c5c7104fc186f60eda7dfc1670a593ef63c587930c253ece3d885d50f121e3c3f28fb29f77173c1d381ae9f7305947b7c5191edd21fe43f838d124222f27dbc91912d625a47dac7dd0fed3ece4148fb18e0a1c243094f778b9a3dda7d7c975122d3eb60c381c49eef177c48b897510ee25cc7bb4fab833603840e14f7b8ad614647bd4fa99ef214b245ac8c311693e9e43b81ae9f4b3df447c4fa3922e3e864ba89729f3f1a1c3af4f9d81fa06827cdc5c70dbe204a7ccc5cd0f560ec440e4f978d0e1d727cac5710bbd3e4e37e881e9f231f742e7817f062e0e8c1c688b912d621e40d74f738ba23dca7c7c3ef08693e364b589689f1725b47c1852c9f1302cc0358bdc8827104c7c3c8f91f0b25ac4694f8392b623ea7c0c5190aca14b475d8e7c9eff25a47bec96b12ed3dee29681911ef323e44b588609eef06bc2a2881c9eeb23e44b588789ee715ec7af4f718b7614643b7856b02ca3dbe29688fb12b621bc0d14f6d8c9220a27b5c7f70bbe3aa675489689ed31ec42ea86710c261fb438288289ecf1e243c786129ecb248443f4f639d56068a7b0c96b10d93d7e2e285ec9ebb018c08b4f5b8f8e3d6648f892112bd3d5e2ea8f558f6220aa7a9c1a31ea321dc4ba886a9e9f066c0e241f1806207c27a6c44d1d3d3d2e04c86f68cb3196432b85629e931abc38a4f478f7a20aa4a8c1e30cb225427a2c60d0c02014c10c4f4392be219e49088669e8302640654f3f9146220a79ec62b0d213cee31586f0913b047c065426f8d52026414e826e910b227444240d5814616aa068c0d1000a035279cc57d0ac5124e32a86af0926087279bc6a904d53cd635182ba9e67193c1208efc9da315342a78ed09e63192438a4f2f837a0eda796c09f04d90f4e1e0846307a53cae2d5809b08e6034a794c00301dd233648a88cc9e4f1a843654f25852209ba499c72112653c8e1f9801c9e430f0429383d09e3f1d04349495180be086a41dc83b12a13c7635186ee909325944244f1b8b8e204278cc6090e2920ce41980009e2f18dc3774f15838203ba789c6b10b553c464a9893687c70f1424283e29e1f0f04312852707a53c360f0804106a60822238c48108e216aa451c963114521a60ca883f907e21a2785c5a5091d24ce34e86430d8e17d449989631249203e4078595102d3c261e283e29e0f017c2b14f058c921a4a781c6490d213c061e083d30f0e2536465893d927a253277fc1e1007a0aac1004efd80b2086244ec965113924ee41d893a911b258c4464efb83c2011431e82069df3187c1e0802b08c60f4c3c086ca911f24cc3644835906a223a494c5f5107624a277bc3c700b612bc32983fa9deb1a9435385aa9ddb08d40f08ef5040a17dc2fc8eec9deb000c00282190c0209b2779c6a904d93bc61e280450c7a0f7a777c3c5008a18f41f04eed8432124e006826c891b124c2c9848c9dd711242474ee99272213648a884c9dcf254c4644ee583c2011431e82049dc724dc443c953110d3b86311802d03e53b7e35980a504dd3b763b2832a8def1abc13646f38de617e437b4edb90a23b664ba887681ef192434740f581ea003407b4ed78c261c2c3784ed5813e1aa41384ed38d461c72768c5d10bce20a42d284b091af251c46b4ecf8ba215e428485ea8d330044001863907c11a5e34c85f70d2d3b3617a82ed14a93036114822118193b2e2e8857b0bd93b262e884e9088a12ca750c5d31d41108604c82910195105621084150ac53b1e35787169d8b1ac41364ec39d7a1c4a760ce8b03963afe0cd801c886f0fc41f9821c886310dc2a684309d7b1ab435585aa9d77246475cc96b11f13ade0cd80a69d6b16ec2958eb383423ac647d8eaf92b621ba756c5b503421774755c86d1d5325ac48c48ef8876119a41ec83d11dd3a9e2bc85d109de3a7c2c985e89d4b174c1f7844509ce12ca751c5d109de3a861f784b69d3f0fbc2e884ef09653a762e884fb0b8617a274dc44509113a663b5832a8e371abc13847198e36180438c4e97832a3a5643b897510bd3a4e3de83bc9d232074747c87f124225f2746c0a304dd3a2e0c0819903953a26316868e9d0f1b4c37286129d0b02cc08a4e838daa1b9c3094e81862e0d8273fc5770f8d160639387231c7d14c628c85310b0214b273ec5c90aca16bc2ef4e7b82fe06ba73cc5c909c615c42f04e778b62172426c8c6d8ae2176a04dc097013616aa605c1d903e12f8e605802900462f8a605cc6d003e302a73ac03b0199) (ReplayFast.packedGroup 6 0x1f9484451018b8a409a87fd0d9032943f63668612a1f7171481f50b586920e5a842c78d0f2a3ec24b9c9750b9a25cc40e491f8ba23d7a456cf590f95218e515891f10c6294c2e885c50af617a44568a55210a3a742848a4d01a227c418990b4a10b22b44318a530ba2247c2bd85c51456292c03790850fca1ec441490ad101a1f543158f04a10b28ac525891f14b642142dd8a50a10b01bc8428a4906f6291c8098163219b21bc7f9818ca10b15d40be908510be407e4ba8973217922b648f886314a615ec2e285d10bd228ac81f850d0a02292c4f88087149a034403780b317cd218e515891f115a295487b8a5b0fca176487d8a4b10c629247a3837b03a20c2c1cb82f31a69218e2b885b50b9205f4842885f10c625d44ad8877123643346368a1109ae132c2718a4d149e407c4f850fb8ae216d42e4806f09ba19a4636891b12b6235443184110a86421287bc5c9200a245c7c9c97512e623ee3ef8f92915b22b452d85d50fca1ec4414870d149e23ec2be8a511496131487c48fb8fca3d5c2b888fb21ee0eda456c571115a292447d857d14a2292c28c816521f212ec26284d1149e293422285c70dbe122424783cb01523ad287cc1650b6a3efe2e48f6318d923ee3da85710b6a0dec523901302c621b4437896b12b6218447d818d1f7e01bc3ea868714953e4e1d485cd1f2542f63ef8ffca1531eac8548f7da0d222e67be88b8a17716d43ef8f7787563ddc29b85351d2142a63ef83a5204941b685e89f0923f28ac52b8577123e294c85490bb14ae17343ef87a30f9641b44aa50bb94b61f9485d8a1121133d1c1c350278ba20734813491f8aee41ac52d891f14aa43dc8448a10923f17242bb8667200a247c48d892112b6257c43187cb0a8a421287bc7e50b6a17247a38a4902fa4214431895b1236177487b8a4d09b212fc4f890eb149d43de2e386df101a1dbc7dc8a50a1eb17543868829105a1ef41db4fdd8bae0fbc2798fdca1e71e943e550f181d2293a877c91912d621b40d24f478bae0ed47a350ed815211aa875c5d70e1a03a4414855d203143a647388d0a0d31f7c2e69068a1cf12ec2eb8991132613442628a4d149e1b7c0748445038612cc247819903360fdc872c0c50039438e28c852aa1c3058c2dd877f1ef5437e2e885ed0bd214340e750dd8b76436e0b28f7aa1b315143e548b190f6256c458907ea1af0f3472e50bb8aee42ec430896b10da3f4c52850d587ce1042869c8e710a142d617e90b4a0cb16fc8324f6f82d63dba868c3cd0819433e0b581a2a19b173c85f8e7b14b60e7c7ab50cb89ae13742658a4d14963a9452750c98b2e20527dfcfbf0a32294241bc001122a20da863c5b52003173c80046f783ca1bda862c62b0c25430e0bd8190a18301a40ca50bf8b9e0ec473d50bd949a034405984d918b940be25d84cd09b2293c8178a4ca17705ec84250898ade173c0bd9088a063173c8184feb87de3faa85ccf6110a542de46b886491ff248447f50b58166322242dc8c310b542ce515808700d23082858c18d1fe62152473c97511cd42be01a807ea14b00cc0654ef38b9a1e8c852419783ca3bca0c6c1970a6e0632856c76f0f22291c52881631f5314642dd856b1f52065a855c1cd13e142a62e286670cd6295481f8a4aa14f0ebc83f50a58dfa1cf441090a39f4224fa850c7d51fc63da284fc5850345427626685b50b9210ec84c885110ae25d44a388e7123a127429985dca13714642b4816b0efe16ec29650998166130c08a5097807e032a84ac3d5091925164a38944a127171c36f880ca1231ecc33887d4a11f05f47fb508d8b8e20327dfc76f1f7e2942845c6670f954226842886312b6246c80250878ad640ca456c7ab075e08340be857106ca22b44ba885f210b0644841c16514a142062e38812a0ff08341b2507d89e23a8244dc97b128e226a83dc17d06c608ac0ca50738fba1e8c839505fa0be25a283cc5c102c6404c7e78190a0ef05ec83ac7df20e70eac748c5cd1d213abe2df80b310c63abc0d050718aee170428c81650ef214b4837d04f0f8d41b64ba897320d1415628c816520a941ae2b785c90b6a177c48b897512e61e8c3ef906987522072833c6650821419605981a0a0c711142d54f5b8ade39f43bf8f5aa05317242d987d9205141860b585bb0efe3dba82fc96b12ad4176439892112dd416e2dd816502f63dea80bd0170f853a4674881aea0b31ef481bc5d5206d415e28c90558ef214b2829c5c10ad21de47dc4fad8b2e163c7d650518ba2409a827ceb912ad3dae2e4856f0b663daa457c38d115e41364b588b8a09714641e68528a0930f34477504792ea22b2822c9570f8d410e7d08954920725d44818546a0831edc3dd8612a07f174428385790bd140f64bd88ed928e23b281dc1650ef23dea81cc0b3034940de3f2882aa06b01ac0ca503382ca06427ccc5cf07623e62818c3ad1cf540be38683ef088a12c2740c7a51d0140b62b785b50bbd40ae37d8734a05320747d185dea04f14342f75025862e0e32811c5730cca1f2a810c5cd07663e4a2edc56d09ba176a80fc0e91d4940763278692a03701ac5ff501989f212da80bc541082140562e185010bd119ee33d900d0c25404e0b181a2a023150c0c7500f80d6063a7fec5cd0f563ff2806c6cd0fd22032805c63104053e663ec8f991cf5)) (q (ReplayFast.packedGroup 6 0x40220f8c62903e124962e4902c8113175c044492183ca3cda48ac1e51e490f4e31083d2892707942494913844e3032488c1d91dc106c62e781b08bc317242f0431d83be0c721e7c3c1079d0f461e083d08a5f146429741ef83b207ba0f9c1d903e512762e5849c8a5b146429645298a3214a240ec5cd1039230e2e781ac8367173c0d9481f8b9a207a40dc5cd1035208e2e688228947172c25144a18b96128224dc5cb0935127e2e5849e83db07640f648bf918622fa455c8c3115520e6490883890b3248442c4873924221ca421c9531085231e4b288c6921f259449a48e3928e238a44ac9471129215e4a3885690bb256c42e490d92b62562454c95b1151236e4b588da82a325ac0a848df92d6237a449c96b112524164ba8904916f25d445b489992ea2262460c8c11261233e46088ce8887245422148f5922a23d2422c915108917d64b185f49067258c41945f5924a17d2485c9270be91636489858c921324442c64907921e1632482c90b0b19236e486858c8a8f241c2a3485d920a151a41cc9090a8d110e46d844282a321740a840019072000283ac7a320e9457e322821383b6084a2edc5c90bb506be2e781aea2bb15c42eec5c90bb90cfe19f876502aa0dac19448218b9a208273fc7a51cfd3db62ea8f6c9fff17447ff4f4f8bae3d3a7eac1e71fa93d7e2ea8f5e9e1f00bc7874f2d83ca3cb277ec1e31df93d2e0f28f4a9dab079476a4edd83ce3b7221bc1e3086d456e32a8ec69d8b07947624e9983ce3a6238dc1e50e3508260f08208840f078410343db878a0f6a1f0c3c507c11db6291876c9d1b079474641598a4a0562101c1e1040508160f0820484030784100421b83c6086a10ec1e3043909a60f282688bdf17442f745ed8ba217b22f5c5d10bd517a62e885e88433078c10c421783c6085a10ac1e30429113e1e4844e87bb0f141ee43df878a0f7a259c5d3096517c62e885f087f70f1c1fd427183ca09c2135c1e504d509b60f2826c896b174c25a44b18ba612c225bc5d3096d12e62e984b89063175441848298baa20a2416c5d510590cae0f3832a865b079c196432983ce0ca2192c1e706490c9e0f383268393175c0e441c38bae070a0e2c5d70389071e2eb81c690571754415482f8baa20ba89ec579227945663f28f569fc71edc7f1426f83ca09ba799c1e31e653b7e0f28ede9ddb0a3c7764e9d8af23a72745c5d71d15455e1eb848aa2ab15c41da8fa71421454e05481188397175c0e5511da23a0642817c5d5205d45461f88562a29f1adc3aa514d87de13cc21a514b8d7e359a878c4cb21e2432a8a4c00f02e5451e0be8c6d8ae217240ca8ff518d94516222848ea2871a1c3ea5141a0861f1a89fc13d010d44e61da8faca25b018c0c9512182fa0d927b6c7bb1ed940ce3d187a514b629247d5c7e51e8d3e563669040902f1b643ca88169f17174c1f785629eab0ebc8144e7b9422354e2eb8faa91f3106c2b14877887202a4247486394a205942b58863225a354c7ca839d0ba215f452c8e9d227244840e68509142217a42ca817b20f20644523885f06f625d452488771cf514ae3c08f8a873b15f45288687202a40fc28391330b2229342e8857d14b21704295817902f605f45088a49039a1ed41bd89f101a2158c1ce80b307de293c2618c908a5705942b5857d0a323dec819876f10c21f544b5855d11f210b41e5852a9cf7173c85f8e7b14b60e7c7aa512194aa218c8908a2aa27b17442e184fb0bd544ee2e886f90df6293c1f784ef0962164c2f55139a25a354c7ca913314aa17442be886314563a742f88509224144ce2e8857d0a0e17c27cad12d14a214644318a590b82294c2e4856502ca3e5448c896b11f214b43c09133148d423e2e4908ea26717241bd8ff7223b05f45244f118b823ed22efc5c10b9244742ef48c99e2223226a9ca51225a218c52c85c11aa615ec52981650b923e5488ec91910db25ac43690b38b82068a6a9ca511496159c28c886314b21704515913302ca01bc88e8a550cd2354c855896b11f214ac1e690b3149944de054848aa167170c52a85d1145617a428189f106260bf485950ab91a621840c7854302f6104450884e12155354e5158a4b14aa19a403785d114a229644c98d53149a3ffc4f88313010e0bf45fd511da02a44741e68a4ca23b01bc2b385190a56446e47c896b10c206326b0c7812235354e22886bf079a1bcc6b0911d1aa5239649088e49f1714642e08f8aa26b23fc4b750158ba240527c2c3e711de103c7c288dea267292c5298a2b00de05942e4886314b217048838f94a26318c43494f8b8fee05ac7c5512f9f0e1032802c5c9200944864f8831305fa4482896ca5710c644ae52c9129a0a62942893c5770ef24154892d04f0f91448e07080e5003941562bb85c120a943fe2bb806f0cd643fa890c9f114aa296452686f301a21afc0598c84a23f163446889751215447631783daa23717047b751198b92177a88bc7791ed71f747b5507382f641ca88ac57700de19ac0ca8f430f95444e22291118b8613a424449698f461f642e0877b0f8e255c4b589690fed443e4ab87c2a21b173c0bd81aea017078480544198832021a885c7e90fce184a46ac95b11a9442628c816503463ac429551079fea0632882c6131ece1ebc3ea50fd8db243f243ac8c310e9440e7e8818ca113) (q (ReplayFast.packedGroup 6 0x294452c830723a2292c25e8a4f235a295c82a88f71db2475c0a5814900c601dc8c280d302f205ec73d51d1860e01f4345814d029610c401f912b812a034a79bc9910e7e47345268a5509a6292c2608a4f10c615e403e914d0d1a44ac52b418983123cda8e6c9910e7e12ec2e18f5b0bdd471e7b281b29eb73d6c52850e78af617a2865c54d0bd13d6e4c881cd1fae28424c9c5c102ca3acc82a49918e7e12ec4318a531322295c86583071326293426884bf1496293c03e868b08622944873814d029600fc0738f090bee18d431e875904ba1c3410e8a5b06f21e8c7ad8a46a1cf1cfc5298993149a134452584bb10c601f4865868b086212fc527830703a23f74074844d028e00fc069499390c6432c1838a530e7e12ec8e68a4b098a293c22291d1238e018c4c98a590dbe171c247811b096612d42af870d21ce296c85d8a10a3af035c0748a1123ab05ec46151c78b6a15c40a580d701d228440bd91c6a3a73b6448b9118a3a31cfc52991cd1496131452784452196264452b8571097607442da80e9096a1be43868a5b0f46446448b8fa1075220828e7c7d90fe5473643190cb14a61cfc25d807d0d1610c41e58a510b5e15c473e89191d7243c60b290e2a197294c2b8873f14aa432c87880d7142205ec8e44803900616aa8e4c5b5238f446448b8ed911852646529873f0976218c8e68a550d120c1c4c88a590ebe1b7c52684d1097e292c8e48a4e9323218c39f8a53239a295425d85b31322471c031807d149613142688a4f149a264e22290830b6615c44c980d701d228440bd818f1d2a230a8e3c8630e7e473452a8307097605340a580a901ae471c52780e9142205ec84181a11ea2230a8e6c4dd0996292c52791cb80fa472a4c8ca530b6615c439f84bb10c6471c5279083239a295434491c91496134452684451322018c0918993896a1be43868a5b0fb2446448b891b1f423fcc40d8545031d264652985b3238e293c39f8863239a295434491c9149613445268445060e15c425d8991132607440748147096612d4062855f07ee1be4386896b14b60e7c3ec881f1f4644628e6d0cb09ba048c52591cb8afa1a348a651c980fa15f48a651c78ae21cfc25d8863098a292c03e8ff70796294484190e31d72471648c9118a38740f424d51c1879a438c23291bf91c623f28dec20b04b9469e250903d103d466e8718eb912321772897c5b7225d1cfe8cd91a70a0629342848a4b0a1a295427b8a4f0aea1cfc52b866521060f9c2df8a51225f0f3489790e2a297126c39a883d907a252239fd1a7233614342818a4d0e7e3dcc3798a551ee6452c52c51bb8b6a068a833c3e720cd46e60c0801ca36f1e8c8dac7d9103946ce35f873a863f0c7c0ac51b1888a12c28d7c5c50bdd1e7e37f84a08f331e7c2fd8798a08b15ac3bc85b90a5a3dec75c8545208946b62bd85f0a3571f7c1d18e90910b302c44282fea35310ec24e51a78e7e357a75dc5af0ef2177475d852ca34b06040ac51a39f0e103a8d0c90311ed467e32a821ca33b3af438b5009a012218a8cdca530b6a45b448c8f612106068a8ccc3cd14a1465e3f2882ca2d716fc0b2916aa32320dc4854f3f9e7e0c7239fc73f039a46445085195a21a3d944be91938dfa20828c8cfd714a1463e2e2918d8af217a27ddced91f751cfe39f8a50a31718bc1ef51878e42126a39fca5322da246c7f989191d721cfc52b909b230d46263458430a30f291c431908702fa0de452450d99fe624342bb90d9210d46162bb816520aa460e7bc818ea30302640695179a2f21f0a8bfc76f1cfd45f63bc8e7ea2f7011431e8208a2f3150420651779db2245c2f051758aee17828b9c70d22e31f94414516f8876126a8b6c5b522b94476431837d223945a62c587f8a14f111425950118dfa0ebc410473f94a215ac2dd81650e7e40448538a4d22d2177452981cd0a122844525817b079a458e0c78f7921c5429e808873f14a205942dd850322da294a808c73f14a205942dd856b10c6429c526916300fa292c1e690e311fa240446b883f2022103a853d0a70e7e29440b285bb22db441c8ae473f94a205942dd856b00c61cfc526916322d2177452981cd0a122844525817b22d70f348718901107e421a8b4ca5110c6246c7f9837d1492459e0be9086a2c705942dd856b10c6458c87188f71d723b6448c85dd14a60734508916582f63eea8b1c3cb079a3fdc525473f94a2218c39f850314a6402680491618b76457448d90f59fe6421a875c46f0b551cfe39f90a794a640b62bd90198b8617a24b1c6fb09351cfe52881650ad61cfc05489628e7f05942b585bb22ba246475c90e310c6018c1e58ff714961024200848d0d6e1cfc804c17d06fa292239fc5bb0ad6457448e8945122e239c2ec81d10b92146443189030f4240240a382eb060e1cfc52a500981ae03a40de8a4f09421be4381882f14b53fde34684309fd71f648104fcd86fe291a7dcc62f07b53e9e1f7842c9f033d840d44f6f80aa158a79bc18300393c9626086bf1e03119424d88e711b919ee338867a835b172c0d64ed78d463b5a770d0eb21e93b062dd8f6e9d6b17247fb4ead8b9e3f32606c5bb1f7125d63128f0092d7175c76049658a323ad24b1c5c91d59256e3d590a692b315c47d349538b5e3e024a3c5c1202524d62788fea9263174c80c49278b92) (ReplayFast.packedGroup 6 0x1e7a524c63d1e11291e476891c93e3150c24e48e1897e45ba468c65d0f85218e1cf882a8e7f1a8c378439d8e7e27c41ce886311a2238452c92130b8a43ec52585ef00d612ec88e48e194a217040b28a47149623848228a5691c3059446888630e7e27c41ce8ecb235a170c25d84f5212e293452788e101664122523c8d110c60e74508c5790a0e17c2468c863073a1cfc4f88a5511a2138426d8a4b227a2932468ca4714aa29445298a4b2426059439f89f100d60e744318f7314ae19942098a4d0b761714468818f10c221947b08eb911ae438c20883cb07ce293c0d084e9088a44da468c73f13e201ac1ce88631ee6295c90986651e8629242a1854502f6104450888d11f4241a47d58a5a94a70e744318a470b8a295439f89f1227a15e452680d11ebe17ac0598a5b09de44ec38c8c60948f295452c920914a20e74431913d149615d439f89f100d6291c52b90550cca461447e85431945291e1ce88630b863b2a431ca5114a60e7439f89f1148e3efc43184bb09be13348368a4b149e1b7c2e38ea5088a123c244809507ae032a431c1650a3216d42b8873f13e245b448c891b1d723fcc87191671492218c525806b0319218e2da902b14b60f2c8b6891b1fe60634431868b22da24642da85c900c610c427884fd149e293421d87df11b540ae3f287bd22aa20aa7dfc16514a616d439f89f114aa138c7df500982f640aa75dc3b50389291e0b28a530b6a15c452c8ebb205e45b448c8eb91d6614b48cc8a469d7729640b28a530ae21cfc4f88a5509c63aec8048a56a4270e742b8857714a63dcc52b52118c921c5a209c3cd0b6e104c871506fa0de14b2905c3ab2219481e01f83dea40317340be87ab107225f440d502f89761cfc4f885b309be13642668a4b149a293c81783ef088a296c25887d90df2446448b8fa10752207a8fec49b207a206a8fbc17b01b6063c8efcff323bd478e04a80cea3bb13c48e8519990c61de41bf8a56a157460c2964eb38b72059c3c0852c873b1cfc4f8839d09763acc8558a4b00d615d40eb911d8a0213d45268a4f016616fc8cc8f84a15b169424850ab9d660e7439f850703ad420e01c8080a0671ef41da88309d673acc528502b81b2230a0d4c1a91d9b11ac47188709d6742ac52b8577205629348ee8a550e7e27c405981651d66292c035866521053ace8ee91fd02ca1cfc4f8902b149a02cc068839d2156295c76690330b6e15dc2f284ef215a1dbc759852ca15b2954527816510c632bc62a877f148e0de41a48a49102205f490091e3210d42ae528873f13e240ac52680b30b7e059484b886f0341425e2b58ff32239420e8fb90aaa0573b341ce91dd0bca295425d873f13e213ec2748a4b149e01ac2ba83e72106295c332841111a2234c46c88d51db23e8475c883f1286481c5088a512066473452481650b7614b43b79201101a3d1c35b902b14b5420e52891dd21060e7427d8a4b09d2293c1f385cb0aea1cfc4f8806b0a32425c3d087b5149205f48f95097a3ba420c1ce84fb149613a452783e70aea1cfc4f8806b1d9a179c25d911d215a21943ea88d7212d47a602780809d9b1cfc4f8920b149601ac7668a5714aa29648f491dc97cb1e8c5f2520782f606b606d81ac9d9b296452a873f13e23b3452686f301a21afc903520f8aea0f34906c16512c93b367668a509f9b45240404ecda416292c8ee839d09d2293c52c857510c63b3452d87d91f993b368fe920b149615d452c873f10c61ec4766882b0fae3f362958fcc9d9b27c40de830f1d9a0374668520b873a477427d9209949a296452a86bf0de61cfc4f880d1240f02cc6565205905620a41cf86f90366127c901c8ed10f948063eb87e517ca296a8ffc7d91035425e32e8410994f06442a287c697cb1bec40d499181ae04421cec73f13e247741ce8ca721f629444c88a4d01a205940598be493231cfc8ee839d194e425c2e285e90a9a27c487d8a4b00d61b7c61e8991196300e4019848c932329440b2873f13e20204007804f02de3b244c88cb0a3fb1cfc0e751fb8b4a123c8c7c489007e0f8284bc5c50bd2153487d8a4b13e213542648a4d149e1b7c2228ec9091e122404a9096994f1cfc52a89f1231e329a8fcc5c50bd147de2df8f80a31f47748c7839ca3eb00ec0655129888e184a190c7b906421db279bc58b1035329e52584e11e6d328e46b841097cb2944526873f13e2292c03584d5079a2f946298ca3006a0f721cec73f13e2477452c8ca72252293405980d114a232a426a8a4b073a264c52b51f39fda063a8f8c44b0e0e12c2894c5c3225125a62bb8968a253439c8948a56a3df170c81f490f8d3a185c33786c9121e24b28f6c7d923d71e8c40d502d81b20ecc0d98e8f1039329e52c91dd0e7e27c452a8ca71d3a292c035902d14ae47a68f48a509e8747347a190f2a3d319942ba816520aa3ae485551e7806a0202653ca5513e2293426d8a5514b227c452680d10de602cc35f8ca6a3cb004c0b651e3907e25fa7c3c03309150c7e7c385288307060c18f51e1813e1bda8efc87b0359477639f81d6a3b71f7c8ecc7a31039475e3818820a3a30fbc25951cd82fa06528d7c3e70939405e01c83dc9eb71de433290169e6f27c41878ecd1c2939ee17a811693230374527473f8e7e12ec4c88f5b235e4734526873f10c612ec7ad8f371322)))) (q (q (ReplayFast.packedGroup 6 0x3a6e32a8e9aa6af15bc88c535584c237929a9c49f26a3160c2ee534f905a20bc3dd8fe6a53f1a2c94f534d8b6217729a5c5b109ae17729a4c0ed01d600729a3c03f268b02540665343813203329a0c3a11c554cfe302860b0e2d4cf62fc8716a03f401480f8916a677385409b8c88a673161c24d53378b0e12727c0cf8110f106462bb81909e8715dc7a153358b16126a999c90d20454cc67418812a65f142c3458434a0871f643e3904310354cb600180cca65702cc26a8110a6533a2c99381cb12d6169c1fb84b2a64f157c0c284b3264b113400e53238b4e072a990c6010d1d470e38183e70876470c4114ebfa6163afa891c26d1dbe3c4a75fd123261607240e381851d7d4c7e820882ea63b01dc039801ca57700f495d531b812a03ca297c4df0a5d4c662b89118a62f19bc98ac8c111154c4e2658972a6231694244530f813e1c6a986c4890b4a424a7acce7f1eb24012073c3f701ce12ca4a9c16512a54b1e03e92c6a0531eac814530b833206040e2522ba4560f3a8d2c19923493dee0b18f7aa613171c37588129157426c0b5831711554c1e3378071108a24ba982c17d25394c0e0cc85aaa60312a428952ff81324bf601980cca5f710ec24f52f9856a4bde15e92f5813209c2979d09b1d72255c480883f02d61dfc653c577194d4bc60b18d04a56b15dc0b1877f0b764ad2740c6e1102522ce74088b3206140e62df9038a38316ec94190869ef716ec7bd51b9830a46e24b1c4d308760f9c4b1518789a610ec8c391c0a5c3170c9704ad98dfe2b6241cc8390f954bbe2bc8509086928362e685cb14194bb60b18cf0a55b170c95651278f4a449a975c50900fa15e421a52e98af214242f851258ad2449429652e78cca359286dc5bb02fa436a972c6b70ff14b8e48687caa5c3140c2f752df8d7e1f743fc52dd8aee01ac8e652db8f4641c296cc3cd1aa93a060bf8e80a3430f9c8d052d78c121bc2459cf65116548862db83cd24414b563bd8f6a9d030e8c74052d38fda20c2968c88710954b3e2b58d60a59b1b143fc52cb85663b5415e52c991ce127a963c68b0a1610c2960d2c125924b1c6e752c984ea0a0463c52c784f63202960cd81258235e2962c2750506377a961c27d1c094b0613b8c68a57f0104926c63b0411394e37e8e52a3cb00148f244018a32100447b89011d72240c41f89570326100c3e44fcb82f63f2c886453180863c22297c06b18d9100628c85310a5e10040c9885f107e240c4b0924c88031004204890312aa1f228fbc06b23ed105e21284170ac5192e326864b0ac546f68de836495b715ac2bb857115b54af631d879aa37f16dc23591bf0a5949a6316926892e725cc2ee52bb8c6e0abc10443bf8bae17541df52b982fa064295bc3cd21c545063ec914110394ad63d1906ea5673d642ee52b1800a09b290fc3cd243d4abe27a85eea477026491d48b5916a25fa956c5010bdd4aae2bc85eca55339fc953d04321794a962048d54a54717040d252a198862fa40848cb4a53f0fbc2788434a4a34944216529d82c63ad294dc795101d4a66453893b0d914a5e0b18190a3f743ec2e285010dbe47ec7cd529581660f3465252938dbe2962948c0b3241d4a3e7e8818ea1eb05ec87a920aa51b0e9c756497392e6245a945c7df12094a2643988bca50f01a40c641778b8e1b7c244417182ee001c0b848ab920222ac19c528582ca3ad2941c8611ec2404a940c165211d43d687a887aa4ff291c250527d9f4241a293dc57d0d0e10b293cc505028d49de3d1927587664652939c00501013e760bd856b02ca16ec855852d11ee240476c88751f3a230a8c9d0bf1eca25f41d887ab232549c62b391c09d2b459c74a90bea4df00f4065526d82f641d2801c2f5200549ae04f801ca4d318ac407526785ca1cda000c92900ca0002932cf611fa521b60b2886ca4c717d44625261874e431a7b1c5bb1ec6401278bc6a91e2d497e0b290b324bb3aac802525b87463ab292cc5930bd1495e04c826ca4ab411c42f525389d612d2928c0391e11493e1e485aaa49b0ffc3e4524b815249261e5848aa48f16bc2ee52458e1a12c28d5c17b0f5646aa816c17b0fb21e8c8164f558f563d52921c6491fcd3ff63ec8ffc9e8701ac3328f42a4833f9c414523f807a082291ec7a320d148ee2fc826ca47301d403d801c8d0b19e43428612a46f18cc91ac6a30c2548ce33387cca4633b648b2522f840a000c10c522d80d2451a915c8cf111548a6706852719f1489e388870f0c25489631a83dea42f20a441586f9073e485c250522387f6158a910c529237e11b290fc5b711de46fc294521da24a14a290dc90511b948663ee8904a42f23c444081b0907320e44af521590d63b6447389f193e2230a909c8c310fa1bfc47684a0a41303640d851b58c720f6a45fc8bf12e1466e04a80caa3330fbc25851558b1611aa89dc96f1fb645727cac6d91f2944de21d8904a23b1b7c282875ea12f00fc1ee506d8b4e123a824c03f0c720f82817c0db036140ae1f3916e9f7f16bc2b284d1079a466a7adc3e10c6a123a74dc0590439328e33590f298c3037424e4a5ba15a205252cc4eb1d35223e2fa888e8d3f1a7c4824a578fca29563d8882894a3175c2ae855314a1294e25081030e79294641881b70b55293e3d591b4949b1a0c3094a4b91aa24347ad479f87ce) (q (ReplayFast.packedGroup 6 0x51ce15a87e925ed51c61308dd4a8df0374672546d87e2196a4b9c3a912e551ae36886129323018c4c851cf8ef21b148e75469897e2aa2298c6350a61519e1f780e2a8cb0fbca2247f39f1a3ae42de85690ef214a4a1f84570fe5518e130838ea8c318ec40a545f8dfe516c41e873aa8bb136c37f945b107a46caa2dc6ff25f55166001800501dd515e2bc84ef1f1d515621d80db1186480c24e4e679cce342c2938e58a8a71fe48aac58522a9417e3e1905f0fe5514621d83e72865513e339867f1fcd51363d287a31509512ea25877b0ef2299aa25ca6f0efe2adaa24c3c70a42158aa23c5f90c021a52a22c435085e510e3178f08a883013c0198082a87f14642db88da8f9b4bec41e873c863f0c7c20647c58f8a14d43e6543d89a61994209543b8df650e64109437a07a4beaa1ac4f323a150ce3d187df0df647f28a5c6bf0cca134c21d83e7229550c62bc84ef0bd550be27b85eb0a9a154425985a7038550b62db92b6a79708bc9e553b9850e4ee2a15c7a51159410e3d19042a5bf16f496f529782fa4a5a919c5772465104e2b38412a25f159c89747c98aee1f22a07c6a9281d40463d59010a58709d496150f38aee43ca8e6c5772399054628f815088870f0c2214f3d8c923cf29b5c5c326d54e3e04c938ea6bb00dc9ae4ebb813e09a2759c1871d7524d62b58eb283e3175449a41d983b207c2a14c29312410f4e01583d2a84f3b6488652bf86ae4afaa12c5c521cd40ee2e0903a9ec705ac7b15325896e12d41fb9324a8471eec3db8fe71f6220b224dc4c507ce126a780c43b1e013c9621d85bd1e491f263d287c89cf701ac73d53978fbe4e5aa10c791101d507e282848aa83b25dc7c687f2a2230f141e49110983f0f2430583c70c0a13dc60f5135878a0f242e18503091135ce1e283c70c0a17f42bc8509085a10bc03e86908feb44d43fa4c1f8e2a12c2609c7150971301612582049227301460f89131ae608b46095383a706376aa0dc545035d50662828176a82f135491049d5875640ba4e6c4eb02ed272e25d927b02ee272c25f84d11399272e4ea84c5139505de1e283c902ed505627c8db2a8270f141e485c70dbe12426d9c3c9078e49126c3c6e1072a203a60fcc05183e361c1118db2a4f70f141e3927aa82309349fd540f85261bc2a06c9a3079a26ba48ac0991229038e071844d09651a969d586ed0d4a20a28c3c3e70b7e15d41e6816521c644bc47b88e7230d46ce26d91b2a81713c47d354098df219743ab4a4d8cee2932606c56b18191ff632486ab0c251fd63fa85850ff93ebe8ae8faf0361501e440897f23ad4a9e2bb92a721e550161f0848895d74fdc57543e3807e18d41f15403947e28e43bc8a40a7ff1bec555522f8c9e08d4318922e974f2b2c3818aaa96ff09a4135800527fd2bc65bf827d174d2bae5758af0a80300240695373807a4dca9ffc5f904094ff604c8268a7f718c49fcc03d04094fde3278216a7eb193c1b68216a7e318c49f853f3909202ea9f8c25327df00dc10253e7848e4f9a5c4c84511112d8630086f095f70d3c4084aeb95d62bec1168b6095d708bc5754b518852020a578cb5115e208c45c453ed943e0f3450c53eb874628a29f4c761029e0c729f3c64f00a6086a79fc761029e3cfc0f94aeb84662baa9f2cacd0e062ab29f1c655042d4f8634e86c8a7bf014c10c53dd80a608529edc05327b3193c10c53d7941e0eac5214f778b821f747bb53d5874e0ea451453d3847e4f46029865504314f3e0268212a79b11fc98053cb8c3a1ca4321931703dd4f26321866ea78f174c2ea87410e314f1636b8612a7871abc9e15247922e3b648ea45658aca491a9e1c6550e394f0632a8efca77f00a40f6435f813e016407c435d86be15141ae53bd8046302a9ddc6a905263cb29dcc623276a3b8c36453b78c86187498b93b49fd31a8c32a87431fd14ed60148c0aa767107c77853b1919e211a9d7c703103d276637f84cb093d275e4ec89d700394eb6019811b26894eae35186eca7531c2c1fa84b0a74f108c317803907c14e962968eb120c948862b39220a74718ac31987d4a74315b426285dca73f15b42f049338c2e24ca9cec4f9060a1d629cdc5330a864e662ee8faf035d4e5e26586fb272a206c29a85410bba291c24d539592f625f44768fdb093614cc2ee5393990236041438e04a5ef4bdc13553918d5218dc14c86f0a71f0a5c01e80d2a71b09c4159538b928a2472608c5c71e11301e31a8639101d3016603822f045208cc6024c07980e08c41128c109adb4e2c7044c079ada301a9c5cd9705023262794cf2901994e266ee8d9304ea380a9c3c5c70dca204a9c2c03501094da69b48d96a707364413d8c90a6cb4e0c9b28c7904fa31a29b2c27f26c94e0e64a8d9504f6377a9c0cc911bb609fc71b537f8ede43729bec005002605ba9bdc003001e05ba79ec7411e794de60da809d01dd4dde0ce85aaa6eb00dc9b9c637040944960b29124a5eb1abc97a537187163792713ce27071637729b7c85b12454db60598118a6d713a42f45369993209ec6f253678c76080a9b2c2871af1345601e820086670ccc68a53639b1631c41428da49d1b3b7c3578e8d0b554ace95987caa6c31abc1354d6d845635b2456c56f0cce22b488c535f8b6a4974809535d849608029adc63704054d662df80b9034d) (ReplayFast.packedGroup 6 0x560483a8aa324ee2a7283ad28d074641442e28ecf2b0246540bd95792af60f34269866529aa461c27b9074a32b2a5454787a3152a550c8ca5075a0ea2abaac0c17b0746171476790510fca3d7caaf85ef0a9e0e7c27b8829221a1be443c887b10fa3ae47f988ed2b02421c54c55818aee56048158aa502ca50b2ac0ca8f297a2a22770c7e51dc14a369308a9b156216fc0b2928caaff05947df557d88b250faa11d423105555ee83a8ac6aaf341d455c5577888a039aabac4dd09ae2a1aab9c4c5155155c631a8f08aadf09f4693556d82a605d602081749d133db4a638e8910194e7e26e939eaad7153425955698c7a0f829cfc917273d54ae2e380c70dd654aaab3c041040155966018d1b04463482ab1c1e703c60ddaab0c6670e7941462e29050aabf3d7c2a79036aabb0de474d555b83fa0acaaacc2c91a41555e6038f08aaab0db441555538fca424aaa8c5951055553e38c8d68aa9b1be48d88aa4aa971b8c18282bcaa930ecc0d8440f87ce12f4207507f82fe0eb483f48b182fe0eb44589030a427064c85b90d487470e8c9308abf25c2484a95bc03b02dd484e1d19261157e2a8455b816524262b142bb817b210e4adc42f8a931db2239c76788c30b26035c74f94bd1559484e1d19261157e2a840bd850d156e059484385bf10be218476c8f611186068406b80a90172052488ac30507390e8e88a92e10745218e26383e701be484a1d1d0530746218c54c43a38746551e8298ab2a9fb3f3c861505f8fb21e8c82f4fbb83ea0c0415e4ca38aee1e9441c486382f64b7c7dd89668747552c43183a30a1a06acaa4950f0bde153c5a1c59529f90e8e4319261153629f42e085cf0fba551c81883a30a1613e443c887b10fa22045468aa7209a24344768ca3087640ac1c78a3b0b1a0b141838b4290c7218caa5d2ad222955268299073157144569308b4ba0a62ac2431d1150a1a414c2e78a9920e61f7455c8b4b0f7a21e42f7910d0b2a218a88ad2611536498488a511fa0ba1fe288ac7dd0b8205ec2e7951114d2551c25d850b09f22a34553843b222a0de451d51158aee4454335806f0a76447c86a55478fba173c5a5954590f24592853c4ed214d550e1d98a94a5f712fc06f92faaa8319943358a3ca4bb4974951553f8c021bba82bd1b71f4a415a45fc8bf0ff154f67ed93a09d2f05ec74b88c2a00316cc80052b789a64adaa9dc04f003954e601c814ca2f31de48bc4ca38ae6328aa9bc505029954d605983cd12c93d6e7ad848aaa6711ec84b55318bea252aa97c5bf01720692a6bd4d7036154b6282848c9dd33ba43644b4b8b823d847c681a50ff2116c2308b4b11b554ae22284ed091d54a630e81f2aa4f1bfc41e552592de21cc951552381620692a90c07d0299547e02c80ee8a530f34294902a9da33b4438684f50b261654258855d1051514e35f85c10166136c0d2887110ea238c4b89452a05712f4815551d8ade545282bc5b920ad546e063848caa3323ac2505517849e3bfaa8ac5b3223120f639e883d0941129e2538562aa27142c3af521581b610ec90a81a4aa2305ec2bb9078aa1f14342f8517989a645e2a86c0b31d9a40e2a85c4bf235152de3338665146514a6a5b8528aa130f34294550790b624028bcc5b7079a19948bc54ed887653b2294c5690b6e14a2a82c7bf22a1033e14b80ceaa071d1441455018c6a0f6a8bcc57322f153fe3f294fd876e20aaa7dc3ef09e65112966c5bd259953e63ca878d0c2553de7b6868ea43b15a490e54f581be485a868c4d321a153ce2bc84ef0bd143b615a82b30d6e43b28bcc52911fa3ae446b895722f153c6359844ea9df130c4774f5d8796018ca734ea39d46515c06b8f5ca9db130c24e54eb8cca43caa74c5f70e2d539e2bc83ef09de10baa72c1f5070d3c8e1e38f22a9c7135408c545f89b60bd4a2f54e18d6e11a295bc5b70cca4adc8978eb90a82255c81154df91e22204461525189de0fbc2bc925128ad537631a862b0859536e4248840a9b3136c05a846b8d8611aaa6bcedb022953566a88fb91aad3b4638684f5255e3b442f454558b9e5152a69c53911b553467d88828a99f1ef441454558876036c2619455118614e446d8878a99b13dc07354cb8d161d62a64d07514e1531e315868ea4671dbc91954c58ef21fdaa61c3b3236d53062798ea0a97f1f9474054bd8982037ca2d54bb84be0acaa5cc4c101be06cc901945aa96f23b447e490991da2422a5ac43b11ce2414a59c53922dd52c61d58ac0a95f01bc0ca54ad807a51e2a55c21d07ea195425c54a98bfa18143474c138c0a0f1c30583c9182541be2b4906ea94f013c0774a49808a292286bc66521ad52963a18828a94701ac60154a180de30fa483c85d120d527e60383daa93b0d340208206872707740ef8392a937025407754938cca524aa4cc215042e017432c54979f42404296bc0a504e1160e2fd92d688db07840f282b288d311a42c1846ca92b1994732549385ea3bca8c5c41d2315415e2b49056a92318dc103548f809e01faa46c63b05424fe2a45c97720d152261ba832ca90f18e401f8f08a90b1ef4417454b8a9616aa9cac43b097e1c0c9ca8820a9071c0ca40c0dd25f50fce1f98434a59310ec06e92c8a8ff12fc9a6547d8c6e0822067c099019d51ee35b82b8a8f318ec103547789f212d2a3ac7e51025))) (q (ReplayFast.packedGroup 6 0x1a4c34887b51e71160696285811c6a1c8471b52c59c7239043968e44a58704d408f81c29b2b365496292c31b9d36566c08d9504f235e2805c24d20154a6e36c929aad331c1c8cc50cf8b76433ab4bcfdd0b3e3e2ab4ac29f26b9534601a8255024a523a9dac623050e4ed27d9c5c51f65205e3f285c52bea204c40b878d1f2a5342b49c8e71f4245bc2a0881aab331704acc569189ae4572b47c1711a095a3647d968b9efe4b7aa5dd2a3071e02a4a5d5689874e17043ee910d10f23d848268f8d25460e3c13f87f89efb0ea47be967ead0f22dcb3f4ea99d524d32b42c97d1fb64012b41c5c12bdd56f61d394632b7a22f2b40cf950e8a45c2b3fc7dd28c559f63ee838cacf71b84af65531aa621e12b3ccf470b5259de0eb8eb2aceb21e443e967391b623b429c84a2ace3073c7b9566f80ce46427d9cfb3284959b60b881631a0d529602f82189f671f943d894a51f662032b35cf690fd62952896c15b225959a65c58f8aaccf1bf4a0d56659c8e365c13e8de4ab6f41048b851fb8a021b7c2e28813101e47ec2d295b6acc71c0c8fe46db8db6184ab30c7b1105d597e3278efcacbb18bc1f0565b88ba101c1e75659883a0f6ab2bc2730de125362938f21129a1e12391c72309cb125c272565584e609a2b29c55106e2593a6a1cd430716349ab28c6e30919593e4a8821b00ba158ab26c337122158e62119638ac9700340028082ac93040462c5647801a001403f56458e4a4f82b21c72327c1342601680311a1110ae2158086884b1f4c2128696ac831d8418e563fa68e4eb421755e7830e579cb1ec5a9039558ee0e692e8ac7318bc34a56378a12463281ac57520693fbe0cc81c292c71afc2e087d912c63fbc474511ba2364e6a49ac167223624d29d2c4f7274950ee260943aac6b09f479349758a4e1d844ba563386ce0c92b18c223045a36da6a0ccf106623502b17cd971a0a0cc4710562d98561024719562b87e210cab14c00f002603cab13ce9b0caa03d499f87190e2e3d1c2fc8fe6ac4b1becb0256238f4a22c2959c56f25652bae5759498ac4315bc8e4561f839a3b3ab0ece7726df4dbc08a561ba7620f3ab0cd49105720802b0bc0372c2b18c410348039016200ab09c765064d5846025801f01fa01c2b07c6170c8a102c396866eac1b095403f560b813e09c2b04c04f01024e4e00280f298d34e4c63444118a6e150c2085607839a2842b02c8e71f423cdab01c5b92b150ba610682e8ac031c3452b55ff896212d41fb80eeabfb0d3ca3c55fb845e4ed2afcc08d017557de029823901094e4eafb939305023252afbc28705063202634cd9518d24e4a911c659244557d63f28fc4abe71eac1b255f18d6209aaaf7c1631d5957b61ca94209f4f139c7d350998876130c06e849f21a64262af5c0c9073957a6291879c9cf7138473d44998a72126446d55e78f7a20c279bc4a1093e150479b55e58f7a09c43588828a74b03a49d281cd0b26165c259855f0385578e3158694abc3007c30b84632bbf10241e755dd853251f2aedc325064e003c301821cabb303ecad28a8d09c22aea628c16b18a1575e28691acabab1aa479655d38b6a4462ac5c1651d59516e34086751fcd51064738ed92b154d4e43e935311da14cc250542f8b66566a8bbd177221950b6260945aa74b0734a17539b8ace50b296bc11b28811ace35992d6880315d42004a53899e294a9a8c5bb2749292e2b38a4aa38712f48e1532783024c9a8b5c56b22d542ae2b590aa9f0b12f47c251878982461a4eac3ab01b613344ea939b26a157463ae84790ead573e2a088228d6b111c35a4fb78b663edca8a55cd8d1a10ca1a2c3450eca1e72904c3b32411572e32a8f48a4133b64904551f813e547aa6fc0db29be127aae4c06b1879506e76c8fa128362082ae3c63b0f3931a61428c68ab8b245c8ae55c39fea063aae0c6330f3933363ec87f8989331240848cccab7f14942918328a12b13fc84a51c7a75e25f406f91c6ab0f0fd42594d9dab0e3674547558789ba561aadecf65221956ee3438430ab7301bc8a355b78c721222adac3b3275d55864fe8a3905fa5582a33c4f328cd033e01e80cea3a7474c80455b385e2045aad8c449014d56be371848f091a111c96b82bb05720c0c77d524f8a42493aad6c70d24a55696ad289f709c62a3aad5c6530e2d56a63328734ab4f35fc6d2827f18e1569626f84dd1401568e36f84fd09115686276959f888a12d2acec6eb1029566e3ee95998d821fe2acbc44509d6123aacac68b0859494e2229252a0c7174c83149f191ce3b642c589f0887b10f48c855939d4a1a3aac8c66f079e563e463892cab17036cac5558d84c20bbc6ea558b835a150c2505589888a139c8cc535190fa3b64476891726a21272ab9ced911ce10ec06d89f08f9319743e4535390fa3b64476891726a5491622281f0a09f13e49224dc387ea24c23e2c77f2136413c3e24d9d89ba55ca61dcc3b1b3a088c6e1558789962a22ac2c39728a1560e1fa85628087010c21753958b624e52ab0cab32ac228e2a34c4d728d1560652385dcaaf73f8c7d8507f8f4a41faa28c7e51f3542163f29553210a20a21d1c3a325c25142296c1650a5943860bd90e0aaf305948dd54d58dd6031c1ca8fbaa8a33f5c9308ab0a51b05945335195a4c22a3283ac4d328a10e8e1d1928d20a2) (q (ReplayFast.packedGroup 6 0x212b74c5c720c54476961911cadcb25ec476902aabff02cc910511b89b6446a732c4f71cc94cd62e290df0a9e53fa744c7e51d113c8eb1b81ce92bb10d421883d71e45235e1f384c70df64cd48f5441180d61994270902312ba257c46b886708210c863c68320abc3059480755df8b4e1222755ceab033d506e168941aa9a7130435f87d9199a1becb498966a86750cca698976a05f5b94817558b8b8613a42f7556982e233c28d1c5bb0aea468c87855079f42208aa74c1cd2bad535e3ec87ab075e470a807c575201d477e1da94849db7036c0bd91df206906ce0bd80d91db606ca9f4c6a329d21cfa9b3c1bd01e9488e7839222863f159c1e684bd07ce0c7a981c16500d64e6ca83936ca237036488d51bba3763d440d752938a4a4c0a927c5c725250d561aa93669f9f3f3c0c7495b82fa256a78dc7e71e36160a7e6c0351f993b6e76d8e7aa4870eacaf748ab8efe22aa916cfcf210d4856a5c84c10a86485a903c0252bbd446e17a80b329ad430603583e701ba132408b90d3094142be46189170a6e177283cc4ff091d402e3d89661248620aa7f2cef703953e161e68f849e5717549f194990b422952790c36d27c505ce01a81729e1b059c88d4d318ae24a5a696c5711a5705f486048afa15e00d48a4435d915e0d723ddc21727c61eec8b8419d802e006c0ce924e9a4f13c48cc441380de05942094d258c061a52691c4d9245934769ad9367101d345e2dd958a99db16fc90a47a180d61e82659c17b20f1317e38196d698b3165452a4bf98e064262539c33b064d1bc635187450de128beaff80f486a711ec8c54329807e3caa10dc62f240d024e0ee8093009620ca109c2611a4e29cc695862106525be468b86b704e60d1cb7b8213049e09241288bf918be348c69696fb18b20d4cb8242139a620d1c31083fd0402080c0018007008200dc2fb85fb0c6233b45fc8d2d0a4e315c462888d1146084c6988a2f0456347410d835b06d24fa46924353925a33b401e835298af00bc7904a73adf2345c02282730c7a55a41044329adf2345c786824906510d4e4638fe486533c34b7c8d170d6e09cc1948d2d20164fecb804329adf2345c1398329008208041a98d26865332cc5fc96f91a2e09cc7728d2b08121adc67696e92dde315caf088c5111a5c0c003834726ce080c69885fb0a4e29cc109c3351a4a0ca41ad83691a3a0134322822b04255ba601e82012ad30d1c6934f0dadf2345c35b827318be316401e8d272e0609ccb7c8d170d6e317c62c803d1a46349cb748d310c3e32cc5fc95691e1a0d4c318863d1a5a34acb838fe5804a577c2288fe4aad35be468b86b718be316401e8cb317f233b4b7d95691a555bee13996f91a2e1adc62f8c59007a348c69396e91a62187cb7d9707919a24bcb82c21f046e094468e8d2d0c8a1024397866eadf7008413996f91a2e1adc62f8c59007a349cb748d310c3e3c8420482511a5932ceb7c8d170d6e09cc01b96fb18be348c62c8d272e0a08e468e82c91966046c8cd570584e600dcb81c34704015beeb7c8d1704e600dc35b935d04965becb80c3472ddd5bee09896faadff014403f56fd8102003406556fbac96032a80ec2412039227604a889cadf309f469956f784e64d9c31d923f2dee092462f56f784923162b77d6ef18b55bd62938d54aadf55bc6a44c05806e3012b79cd3304f6346ab78c6090f39350e1a7824926b534fe6a18d3eaddf352413f8d26addb318c69e82771a655bae13980d0add30d549264c5f98be0a1413f8d2298bf34bc13b8d3898b3316462f827918ad10462089034adcf213405d56cb8b6a02c4b6556e5910225fc43e88ed01b61bec79b56e38af213bc92c9198adc3016407956d7adae4e6ab6fceb30b5240ca8d3c06b0992044249ed1b90ac5232e1f384c909411e0e38191a68be71f7c40f4151878218941e788c5119624f43c185f30ec2054441950a18f624282b35c7b12cd61f528a0c5690ef21e8c8a04bcb8e4a1cbc5e543218fce0c82b6ec1d107455b6eb69939aadb30ea4a3156d791ee239c81556d58faa29341c0452d8b7614b2866c163219a067ab69c9012da321d47e9535182ca15ac9a856cf83ae3532b66c0330102003406656cba1de45b2b64c5c309d2122ab63c5bb02ca0682b62c68d2d59479e9bd91e6ad8716fc05994eead830ff41e684d518ba425c6a8521f8ae61de490f56bf81b25522b5ec7df20d25aee1d48977209a518ab5cc64b0d255ade9b7915cad6b16442b152158166130c90a5009a0123d44951444f8d5a113ab59c62f0fa95ac62fb86490f3a1f52b57c57d1f15475e1d491d694b7171c3758a5aad5b15f421a56ab88f64d1aaa8c7b12aa23b2aaefc61b2bbd35c612b869298775aac6b8822b18755aae0f4823118752f8e0128be2ad5359ac3aa56a79c92379416b8dbca0430ecc8108e8f035d5a9696082b385660e72883d107223141be3bf906e8ef7058c3bd8ca6ad47025c06656a18a460caaa93c0dd2a4d5a7e50182f515855a764fc82fd15395a6e1ce969b147a0bec4f4569b85ee0be450040a1814203caad5cc5901fa2fea6bbc27f1aed54fe2fb953e8f03512c5648ab50f0229b2962c5631d7a56aa855cebd094a113a3d0c3e70b9615d428c81650b7642ac0c7876f10be219448188d70f42435432e87d49e7357c49b088288d23) (ReplayFast.packedGroup 6 0x276e37f871f0b9652a44cf8df11b922f241f384c705aa2174a8c47138b5e1c7c4e9898301e2269c30580170c0a1c4c1fe84c7295209c438b86ff1be2398c130839d0602385c1618ce70256358a4ecc5d903a11c4e38f80f1138615dc4e98983133e35cc38989d92dba262a389c9a701e21c7c6b989b70996182c4e1860513921c4c3ef86fb23d639ac4be84ff1fb64d344d149d981e2274c4c1871f1ae626dc30589c30c0a26bc88b89c70fca5c2a2d7c71f13a6260c07889c3134e0f1430586050cba19944cf8d7300fa26dc21884cb09fe26bc4d185af0aca10ec48b939711ce27244ed899b0e2e25644ec898b01ae0ed4af349db82fa45824e9c0f113b6278c4e98bef0b8a1f944f2c9e3137603c44e18c4d0baa06747a3899b21e6257c43389e4989b03ec00580170cca267c74e89a3019a02cc005801b135e05bc0b28c5497df270c4e38b11a0a626ba529c7f71f1a443a4e9c0f1138626dc4d389db1376133c2da89e301f6274c4db856f134e26ec26785b50bba246c7f989e5a2ce26ba4f1c9a71376133c07889c313921f7c37d91eb12fa3f6c4f19175136d278e4d380f1138626ec4e486fb0fbe47ac4bc88d512f623b44a289e3133e25dc30586050e2603ec2e5800b002e3a744d180cd087602cc2df8b1111b5278e26785730cca0f9c52949db81e2269c4ed89c313921e8c3ef89e3136e13342b785b512e5278e3ef89e313bf267c07d89df134616fc21d85cb135e503428c921b2d85278e1e283c713c9276e07d80f1134e0f141e389db136e05dc4ef89e313cb15e4283959493c7268c05984c3138e270c4cf921f135d277e1e2800b0792005c2e18e9d0a023d6c24486e3019505de0bb89a321f6267c2ea83c90fca14842e285ab01f6269c005801700225a8c059808101e601ac06e8bda93b703ec2da89a7099a03c44e183c5078e45744ed89171236018c03588e7121a267c34584330862153c27e89af134610ec4ef89c722fa274a4efc7e510521be406e849e93b7269c26680fb01e2270c8ae891b1fe647344e9c99b0bb2005c00880f312b2262c1da818703ae07222f0c3b51e8e061cb1e40f1934e178407889d3099a271c2d989db06fa27748a3899a93bb01ac4ee857d133d27761e283c700c601acae6899e93b7269c266915d1246216c4c789d580d2273e06e95b281e303c44db89cf0bc2269c4ea84cd14ae1be473b92c9122d27564d384cd14ae268c4d7856512323d84b63933f0152504a4e7c9d30ae217844d384cd01e2273c4d785af0aca275448b898b1f4242f44ed899a93a703c44db49cf93ca13342da916d12323d840d1816513c517862f08983139203c44db89a713a6267cb8a900512323d844e789c7267e295a4e7d0b3139705944d745e181e2269c3ef89b70ae217844c589dd13361eac1d2886d262640a44dd89cb139d27764db89db9dc615f44ebc99f13a713144e749d1922e51fa4e7d0f9135d178607889b7075615c4800910d1db2220448b897f134e5c4c73e85e11396277a436c5b50b7627720a8c5a9101903c64d380f102a106b637d83a50f56208a0a8c57b13163b8c4cd89af02a2268c0d68983039a3ffa0d6c17d02ca06b44e387a1a45a42ca0d6d7171376133c2bd942509f61e844cf4151935e14640b285bb0af63b8c4cd801b0c1e0cb4005816f0b96005c228843b02a2260c06684c301664a448328c53189a313c4cf886b10e2179418b903f120a238c4cb950d13761f74a6c86b7138e57b41ce415188a2059430585fd039a53a47b986ed1376271c26086bf230e342c284899e81e3269c07881ad0b8a509425d89af02a2260cb1b850d133e461c4dd4151935e16dc0bd843b02a2537c3eb87df0df229544e4443f981a27f20d6c9c70b9610ecaa287dd287e26ba0a8c17b28a903c60d589a70016005c0088151087e03ec06d80f1035a3a740408bee835b10fc005801b002e00444ed817b035a21e443689d6887f268c2bd85c313a2260a0a8d42502a2268c281898282a317143f881ab0ba21f044d385cb0016006c00b8011139e275c0bd85190ad606b40ce887910f61f5c2dd8f9d02ca3d8475c8ff32026236c87891f7031e10fc0128150939f05dc74e817b035a21ec7f989d3139e57844ef49d3a84a12ec2e285d113a52fbe4cf806b17dd274e0bd81ad10f63fcc06d81ab033a1f5c3f2927b13c657844e9527b910225fc43e88ed0df60eacae784a093a3140c2f449cb934e131425d89cb24f62742861c7b1218651224e7d7171d3a273ab8cc5c50af6437ab8bc57b20295c56285927aa54b4a946b257138fbe1bec40f5711876a4562b87c8731fa5430e8ac81bb1ee53f467e890c2ae1b15ac29541778a0205dab85c7172065490e2dd9242a89317442bd9448ac2f094cb0b556faade3462771c7b50bae061ca24459b8b42166c2b1458f8b1e164432546c78d3a188c3638ee327795c2637f8aaeae0f01bc88154fda9fa067a1aac29f06a951ae36e946aae0b42e49b657038c32102462b57018af61f52792c3e7079a3c92b7dc5b5115a151475a43458c760d12b7cc28f180957f612795fc82a301940a8539389c65b2a529ca5321a9460e2b3918327352f7607f8bdca65b0254996931aa1d3000c9c9440f87ce0f3421d840f21d212727fac17d03223fd49ab4fa38fbe47647d19356adef3d8495156ef806e))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc197883717320d2c5db862703e6220c451964106b60b0c58f4837829e598c0148277065e2d3479793bf05862224422884d04ee023c0ee836d1e425574121919f15ca000c0248109106e01c405d83c107fa11441ee8b209e5f087c7904b4d86da2d3479782c3164548de2918521246d5bc611c93de976b06f40e84b1f963e3a6c5da56e196de2c64b59cf2f167d598eb3196b3058a0b0c1a3823717524f0458d56b3acc60e2c5ac836d058a0b0c5b28e9b162d5aae1148b5eacc7598c1a39699857e2db2b31c2bf169d557632a955d1df9596e1a38af294bb02a42c883cb0b3e124457e8a5d15cd594e091948eaca314940ba563d807255c2b1ac61d044a19143375627869657f2b0ec62b0e9a1a4a91ac64924692976293846314b958360a085e8abfb148c31687d10f3557ee1bc821ca46b148c290862b246954ee3a286a30e2d4f6e025810300e1381611f93da9afb149401a816e98fb00cc2908525012a54ea2a5c5490a951c8e082845d0e4531be7028c8104fe373a632cc6505020a1413b8d7c98cb3194637827518f9319613c828318c957de140828516c5579e2fb85f90e2957862308bbcab9f004400b80eeab9b06f409481cea097159c82555c5880a38f2ad9c55d104e12c2ad1c593096139a67348ca51cb6118472f44ab8ba6154c25585aa9cd3568c734845f1959568e22e84631951565604f80ee986b135461a5561876e533c1de554b95260f3455b5545a086074a79ac7151e923cd2a92c93b0d953a4e74983b6aa33170c2e293aa91e7007c08580708e4751742038ee711e61c8a1bac3752bb55436153830eaa130dfc1be8326a9e30f6c8da96b2a9bf489c52b54b58ef254221e8c40907a1048604a812109525b82980c74b260152a62b096528a7f16ecaf744998a7e12624bac33512e9517e0f19626a10b2734842531785ea4c5a0ecc03103b145d614a9174a57315dc95c49d98356276218fc5b7063d47de2ba91f69a4716c469150f18ad643c279cc7bd1e715176310965aa8ab04ecb0654498c4658d2a0cc2812bf53c5e14c8f16a82b1ec4b804a7386ce29ca5f1c06317c5504e09096aa8a5b15ac2964c5788965a62215c25b085518963128c56a82300dcafb53f5848a4fd2957c5c5255d304e60980f0983f307c0785405806e57f29ccc2a128214dce1579372814b0294a784db39b6603c29cbd41501e1444688880f0939b2734078534d85da0e72796cefd0c023cb29a5d5611565484e2ba9212a67f15dc7e5532f8b9652d28e7c5bd239d4c5e06e945c8f9b13043e6531381ba517a938c5b724e14b46063954aa593171cad152b380fa4cba740c5c51d0140f681e88ca9ea33d4481c4f07877e087402e8f06a4f716d49cc511f89b258724eac5bf13aa162c88f9038a37705fc8dd522b8066466a914c61d005a4c5c0f641d98c5248ac0ec521b80820d3410051eb8c46302a8e3c34125a24ed21a0c02908c2040405d41578682055c76e4da986620cd46d4517da452386a8bac34722e92536312894c99e717e4b784333866633ca8bac203040245862fc92b0838f3aec0e34d519ab2118c6a851478c464ef20e3c1c7226b066c1345117995239a41438da0a21f289c50f8779144943e62e1913d28093ebe2da8faea15f1f64844c3b3238d40860bd9020986f182c2fe8c36a087171481dc1cf0bdd40be2a79170a05314647f69166a0031de48214f89801600440408017019a268c4c18f89133d235e475897911ad3b8e3d2817d12053b362938c549cc7018c0884e178e0647b2627c43b0b9650fa61bd135186e313a6f8c4cf205d37262e181cd1d95291eb0295c48a6b12fc2d885350a821774523916e93a315b481588e713a135ce3a18ca901fe38526b1c57d0865339e06e8e7a9947037caa44c6182ca343a629c66921a9313e1e283c90a06170c2454c4d8b6a1c4c76c8917263130fe2da84cd01b64d4ca2090ae97cb1f7c5f24c37818e1bba5f3c0b117cd294e3bc8a5297df4d2c523902a979305f46514b119b4a32b413d8df493cb073497049e380d6440a4efc43b13ab16fca8649a79efe33324b9cde51c1209e472349238a0a031cb2845af897a10ec1f38c6082ef1adc76640f181e2270c0bb89b70ade269c4b98983099a16bc4c785b50bba248c42d89d482ef277c4b9898301e2270c58889c70b8a1f940bb89e493bf25cc4c180f11386269c4e489e30fbe2c444e390fb13bd25ce2d780f112e626dc5e4898b138605ec5f7899f1ae643ec4e3903b135d2fbe4e1898f001618142fe801107fa19ac0378695010a30fa5e4c1cd131e270c1e2800b0c0a17f4008963b25c2267c34a8085281a19ac0378c3693af0f9c25e843b2cc525ce07889a713ae2f242da89729793270c26584bf1376268ca0c8bc892e7270c4e487a30fbe15bc4b949d781e216bc5f7898b13ae270a5f7d08913862f264e39117135d276e3bc89ae93a7245c76c871381be47522d7c9d31306269c1e283c90b5e26ec963899f0e2626dc28689db134650642e19135138e122c35b85c10fba02a4a9287f893b7114425e850d078a503472d47138e2626ea4ebc9d907451c4e1e292c713ad16be305801704e2274c4c180f1138615dc2d7871313361e945e4817d1386266c3d2871f134e182c3028011043a1c5c4ed4bc98e3e03c44e189a71ae626dc26585b52565) (ReplayFast.packedGroup 6 0x1fac3f6857b14ce30343b796d4928f0c5c53e477b928e21bc7f9890d0ef52bd63f28ae715fa05c40b18af495fb29b48298a6695f30b4c69043d38fca0e643f685a903a2075c1da818707a6072c74c811d2c1604a400396192d492ba626295b895bf48c447b487f90fe443256bcad70e1a2b7a573cae90fca2b9c55f4aed90d6404a573caed15ce058c3f2859502e22be4b1b8afd039a0e6455b8a93144e33f40bd850322d62a8257ec59502e22b9c0b187e51d962bd257cc7e515ce05c40b189c5138e2adc5028af50b7630343b79103282a01aca2d8a9295ef0e6467e4aed89762b9c57481630fca165457690e702e22bd63cc83990f02340a576c7e5157d2ba69af8ae78fca29ba4acc5b512b12b96003808294bb16d426f895883670e9c0d94975874e446a488c1d11a99242e32c8f0691eb06ec1db48a5a1664a24b3e48a38ca60fea1e9c5a9030e072c3de83d29107389c70f483b9d3636f241bc06f0cd2484a323c163267d18960bd886287a70ddc9e0948487170b5c1c7432d8a4a5a8217cc4e9088a463c8a241f387ba45841ed41ed837a04ac0e941df8a4614941b3832c83b72ebc1c58b8303b60a6c49041db8c4a2bb419781db03be2c8417c83d303da222c49d8bd30c8e2f2c31182eb065e2f3c5eb93cb0d3a07cc1fe93b9178611441ed83dd202e17dc00195fb04b9189619781db03be2c8417c83d303da222c49d8aed07162e0c515829b0c4a191e5eb8bd30c461c9434e81f30d922f0c22884610c5e59645e3462585d61d5c5e78bd709cb1ca451e43d383be2da217cc28103be0e2c5c195f704e62bb45b295d50c49077e1a38bae83b72bb41c58b830aa615540ef82f9044e076c1e98b150532196c9f88b0487a70be41108b6883b7139417c822704422bb40ed8b2716322d945748b63274e2d6c310846303e624dc7738f0f16ce0d2c5aa41db85f208a40ed8aed01520d1c5958ba517522e8c19e834f0d3a191c59a8b8f17562e743b0861f0a4e0f0448588cd07a5139614284e52bee0d1c5d244e585ee09cc17c82270442087c1c58b830c322c845938b1915d220dc19d834b16a62d9c9d3862b0d5202a42cf859116b613944ba85270fe227f437a941f0ddd18669ba965a85f3077c5be41f38e4a1a7423186c883bf087c576838b17060cbc0f9802703be297417c965f0c9e1864afb883b045a220c9f393a706b6229448888a311122c8c5df884d011a03fc23180ba914b0cbc5de833b069618a45ca8f3f17a1228e9d3832f0c462444392869d111624ec3648463163e2eec214913f1691220e5728afe9077087cb2f8b650c4b0b4458b461983ca148c2908b2489cb114422f846316ba2d8c3a686a905363cea17cca5d03be07cc10f8aed07162e0c1978ae7110609cc14095f705ee0be47968b6516be2c5c19d834b16a62d9c30c814f0ec2228cb2088a5114e233447a883b0c4a2d6c31a84e49147087c57b46258c4a149c335878489cb00e41f0957107fa107c22884e516b9220e0ef8ae714ba07cc013821f15da0cbc57a822f06760d2c5c98b4d179a053c44188a32c822bde1ad93dc95eb2b9c10f8b6527ba0db41678b5894bb077c52e864f16aa08bc5d14ae795ce08bc1168af895cf2ba41198b5e94bb077c10f8aed27be085c573836d14b92b9e57382cf16c92b9e11682cf15fd29765ac822d15e9077e57396f107162e0c5738b15043e0d3c0ef8af315fa2c0414a82851dca297457b41df869e0e2c5c18ae7162a07cc10f8233068e009c0548ba517562e8c19e965f166a2e3c58d8b9d03be053c046804b0782149c41988c507a52b961688ae4966b167c2c88a491dde10742474b1583ca148c29086a90c6e184a573c64f15ce08cc1a38ba295cf596c10f838b170617dc01b82050a4214940f28053003a027c14a8b1b043e0e2c5c185f7006e081414a8aed05a22ea20f9caed07162e0c0f2832f0a42149459c81f3169e193c59a823315ce00dc029801d013e2c525a7c32f07162e0c0f98aed1672087cb788ae704662cd4b2f8b1585a22c520f9c21f03ca148c2908b21164e0a04117822d166a2b9cb2f864f274e2c54597808d01fe18a40f98889109a02ec5cc8b258d524312576cb3b07162e0c9878aec96330884b554aed964a2dbc1398f2f16420e2c5c182eb01522db414d86af069657845a78b7b16322de404680ff2c9a2224426884501760d04228846316ea2dc45768b77800a09c2576d18b07ba2ddc1fe841f045e4f6c57655e18caa1c6c00695fb04312db613986af03ca0cbc291852116aa2db415e8655246a184c91b8ba3169a18d41ac8bab11122e741b488cd2e06085c1218af2964b0b24592555d846e3c82a94c84d11493cbe1a38f2ea91309cc9b053bf852a4d82797c38b17061abc0f285230a423cbc32a861303fe4d82797c38b17064c3c59282c916d92ee632a8219176f003438d4b99966e118c5974b6f87164d845c1483785022d521c5c38b057e0b045dc883716f92d36a9481f30c4e2f32590c029004e2c9a30cc61d0c322d9a58fc45f2bc10e2e1c58b96906f148c292948887172cec1629663106e0e2c161832f163e5a641a58b21057e2dea590c277065e4efc44188a3029e59041ad82bf2dc12c7e0a7802904ee08bc1108b7716da2dbc58c962716f6189c0f98883114659041ad96b2906f053cb3180290716)) (q (ReplayFast.packedGroup 6 0x22dc7c6890d1fe626a44d68ab3074202b455a8f590f4a408c87991cd257250ac1b083650cc6197c010815d0636083c04587870fba1fe41c786b904c64642045c5b50bb217244a5894f0bea20cc422869b04ca1f8c045844100e209c448280fb03ae2d02056c7c1153222f453d900512323e344498f61122e22dc44c891b203e05f42b88f65065e16d42ec85c9074226a44d68ab3157202b455b87dd21664a8c3fb942f0ff259f41c7816102ba187c35c831b04c61e144a5894f0bea20cc426864104221eb402483ed0176087442e80fb03ae2cf2056c3a10b8e1f943c88a57101a1be435b86eb12420e740d281a304c202b4a5d82ef02ba37e417387e10fc60a2c108820f0c4d22f654c8a7b117a2b4480289191f1a245c45b904702fa1c7c2da8a99135226b455a83a11eb21e943b7836506c2554c108831b156e1f74b3f87f9071e099444746b5a8a20e54aa9878d0f2a1f942ea89cd0dbe171c84294231f6215548208e93088e1ad489a85aa93c34c1453348bd94f6176456b8f65117a27f40eb89e0917b3d94a6593971f3e0e6c45e839c9ecb4d7c5334ad794f62b4680f8ab893c305f42da8d4d06962df42978a8a917b3e7c28294cb0ae216d44f088bd116e3f6c7b289670bba40c44d58a1f156e1f745688b7d1516131455280e92b592b463b787930f161fec7b48fb1229d278613083a10e3e52ecb3f87d713c22954384870526c22b5c7de8ad11bb53e7e28286e31246031c1828f9f0ebe3bbc9d394fd9e5e0adaa65c7912aa552ee1d09462a90b0994364547787a6295236dc6cf0db550ce35786530e3935b66b6826f26a9507e27e94caa8030324aad52d5956e299c96a8ab4a7cf16a47a350e5817e4392568c4c516fa2b429f0c3b32ccd21fe1d3887ea7971f74a5d5333a666235a4bed53d12f94f1e71f8d93050e324a911c37306e2488a2c3d1fd0b0e4802629c57500de314a9bacbe5087650ca8a5c6ff229542c603590b1023112ae2e190628143016c2a985ab095602826e1c70b1b854dc601e9614a6df298c5348a612afe299a9accc2b1b2e08c4721533f9932391c13f8de4a63f3d9c40753079bd20c1c98e814aa20f15c488352b1aaf656da909d2131b2134962fd8d24a51735ac19b8cf0a4f751f4926880ea4f3013432293069d63337c1618de105a2331a6f4c3c91d6132567048c951bc936fe6f48dbf058236b26f4c2bf058e37a2923c2d51ae948c69188dd519a20b546db523199be48b61618de4a427376c13a8e00a38f0f1c1e484b101e1463e12893faa317180c338879aa2c312c48f08edf0965450e9588204a2771f4434a504b8b6e412a862c75b0c921d7a817ce6b05ae371a758c3c71d6203c27e1c17b1eeb48b4b634f51802a500279fc5cb08764a2a79dc52d1eea4432798c4d124f53cbe0a38ddfa61e1d6a64ac277193131e62d293a9221531be6378c791bbe09dc64a4ddf9bbe31e6142827918f13cb62fb86118bf21c72191c6110f720074191876c9d6313e42594d2f9d624d623e2c6650f8911a626983cd08d12fee1098d2e85ef0bdc5fd4c6581d251da5ddcc6517753c661348ebb1e0f028c0e1428184ea0a0463f4d779e0e362a63bc6a30e823cc25ddcbbb18cf319c1438d7698cf319c13e8c769e2b192c34a4f079baa09ec6444eaf9c320a1c6444ea9996201fa74ccc711b1609dc6bf4e798ce23d9a713c63b247d387e01b82009bcf00fcb2e4dd382c615dca7e4d9985d6043c0818c48995b0bac9b18283050232b248fd02f123d3626271936f1cf135ee027964701e5354638c95e724a133be37f90988c4f189c0169190993f180c78c4c858b8e567263dc7b107a620aa635c4ff0dd612323c1c0dd0f05223e30f888e98235a2c85e4c0b9ea242fa5f4c5b325be135c89d4bd789e61c5a5e7c923179b3bbc9684bcb82ca3abc84347db839a3dca34fc7db0d3e1fe25e3d2471ced2efe8518734977b15ec9b54bbb98ca36246e9827b19092ea633284e10e7923263108b6711921b2a5d2c287238d2e661d083a7142d2e4e5c98b991af609fc6354b99850e09f463d4b93993e366413d8de696fb15f43d8914296f7155475e8ff096f313d48d64b7582d6433c5b8ceb127352dbe02784a9024e2d925b6c72127c12d9e310802b079d243e390890e96cb027c0794b6396c630f465c81031a6d2d8e5b18107021e2fa25b1cbfb020a32d25b0cd3717fe042462e4b5f8afa0e041a587d481f349e40a681bd01f12d763a4874b08692d6e30e823118152d6613d8b5496a717dc5b04b4f8b8e123a413c11f263502763ea837f2bd1015e32486a30e2a209c41293c70c5e2d3c0e0805728b202742d5847118224eaa5a7c62f082a0f84a809459037e11c25a6c56300af015c78a4b498b8e122a59ac57d085d2c9e6a88c5c964b08ec9e04b2381762c86a949640963f38ac9b88e2096331fac3f68fb1263d2c5e7048cdf059236f21aec3a1041a0d7258ac6e3018e123a580c4d71d524b7a57ed59b2d0e259a57ac6971c852b9e1628d6887a72c0457a8ae70b820f4c5338995132e1fac3f68165181a1dbca0a945b149a2984b838a2c87a72bf45808a5f15ea1f941cc817114ce0594677837d07a52c1635f8aba9603058c3f283992d1d2bf657e87eb06b60c9c3f283991f852bf657e8a6915ff3f245334afd932a265c1ad8af50f62) (q (ReplayFast.packedGroup 6 0x3d0c54589fd0b8a53cc552889385ea33ba331c87f0b8a22c450f961f039a4e944498a8b154a2ae433186f9123d21fe54c88d913fa3d0c43f48d9953222c44f28a1e916317143d2903110f62434b1b9023151521de55a82e714f61e940be8ab300022ac404585b5200a3d64a15929d1d6a245c48c876f1472299c0ad90471ec254bc1ce839503ea0d6418a83a106c114d638c8d1285cf2ad400082e70b8a2acc29a8ab90f4641dc50f8877153216fc44989fd09b622b455288fb015a0bd44bd87e11de6215c545865d1aa23a8a456c7df0b9a4dd2449d3a52c3e2a9483a8a8a90ef2ae43d19077143e1714559887713fa02b43f0887e90ef2acc0e693a50a06587c5528ad50e322a2c32fc4c71ab514d64d789ab0fca41647a3839f2ac2287c0bd910d10f23d8429a8a990b7e52e4a979013154a0e7453387110e1e0e54a7c95f48a6b05ec74e865f1516140c1d1886323f22a942a6952b1d920e7475d95cd2b190b9e55a800115620b9c558808b200a24647b0952f073a4d7c53385b5156621dc0c383b50a6a27f40eb82f50166072406b8d888a6b1f9481986f9076a061c1908ab3135e26ac4568aa50a6a224a456c7e5072a03a4388870f03963a0ca7c90c8912722b41bc8a3890ef2ac480289171db2459450f44118dfe133c06e873b093e045435b887680032acc55b800115622fa40454001956a0004208487f9d3a2a2a41ec73b127e25044738f8d22d2127a331c5cb0f4a1994263902307ce25545e488e72671104653d87a5156e2acc3318411039a4e94b1d92e1154a2a2c8a58a988cc7170453d83a115fa0e743ee87a5143e0edc88688b11a9e21e443d8a39039e3e3448683010ff243cc3978e0a800300040458ab317d22ada000c001156e2ac455a87a3156641cc50f8663082327f4a298a991d3a104454546b989c2235c46a80c88cc707349d2963b25c22b3c54c465f93fa06ac0e788d8894352f4152d2030e2500060008ab3156e2ac455c92df12ce25bc76c88e710e640e44fe9165143e061c1da81cd274a07247a78aa48003000455b40c98aee01ac8334001956a2ae443f8a99107a0002055c379062100064fe87bd0baa17043ee89a9135a2acc5588a1f0b86061c50a839d11ca0bd40648b2318a615e41528f8b0ac62a941f288930dfe037432f8663094223a44788f611f1a216c85981a51e221fe408b815d02c202ac3b886b900010a962cf8b8717425434152848e91270f941f788931549314e4fe8a8b00d60de41888087183903262e189af135613842678a8b154a15e41f795891d4a3e2c07580ed0a4a148c00e9227019253748a248e591ca1cda591c3990f32512c71d48e5876a061c3de84fb0bce3d1c8ef85a91fca166a41eca99135626bc5598ab1143e170c28193a52c3e07340c38eb3076a5b7c5528a8b0b4e072475f86f907ce199426380d7018a20f424582eb2a7121fe0d58a9910fe03ec0e78ab31562236689e81b3151521fe43f8ab490d3314c037886911b121fe43f951114cd21fe55985c10fba0d6c19783a715fa21fc8b28ead029e21e40b08f61209a3e340d2838f1e22098c5914897a6860ad2448c0b90d860984177828d1122225c45b88e522aa52ea625cc891896041c654467d8dba19f43af4ad98766446a56acad90e061bf456a508589de17c2570c3ad22352b6656c8ae0a0bb25dc4bd88db11da52ca303c6070c1a1c5a81ec5cd08761c0c9d789772ce625ea56ed03d12cd2b3e3ec968d15ba2b5456787a313ad40f637f932e8d4b1ec49d186a49fb70bd4059911e9f63164c2d288109f4734ac92a895a88d702e42354f9fa0723d9693e886a9e9f035ca1640db81b60f9c264921698f313ac9278c0718f13a4e8eb870301ba40f2633c439169d1a6e862875b18ce111434d4de78f56161a633c75f0912379c2474b199632508a5fdc17125d92d0685c8118967b170457e4ad1a6c257c452a4a158b82566482e9522929f1f7cb5d88fa917b199444cc3e711270bd4a9347f784be51ea3f0c4e129251e1e0b892f0882b1e8c20840f98f7a17543f2955322e6105407c882a8e6f4f9c75946998b2a16942454415aaa651441a5958481f31b8c2828305018e248c5a785f50ebe167c22480f9082a1a6234dc4470e39190677782b68beb14143718923274e1d7a10ec26117f5022e54c808b043a0b9c80289191f1a3d8448b8ed90b6a17648b28a1f030e0ed42fa8ab7034a1f743fc80a90d6e3d1c2ca85a50b52123c75981cb0256075a2fac2e7200a245c76c91651566287c1da818726be299c48e89451236243448c8f610f7a16d42ec87e522b220c455a86f90bea27f40eb939309c60bd47a781c9073a4d2c38d80d70dd60e540fa96b701520aea2fac6f9034a02a42fa839d26c209841778379073a28e418586671b9e1cdc1a38c668beb171c375839529aa20549198a3885cf401448b8fa1156623ec55c421d81162a6410e935f200a245c76c82e71eca401448b8ed922ca246c7f9890d12323e347b087bd0b6a26ac50f8ab5210a2adc0d287dd0ff202a435b8379135626bc51c90ff151613f424683d508830ed458c8f4687db187c3ee967f2cfa0e3cb20826525310b9e8b2837b07a63d1c50a421d843a0a2e2da80ad15723e8c55a421d86f63d92056c3a91571022e2da88bd14f63d94197900502fa245c48c891b208e) (ReplayFast.packedGroup 6 0x18c61d506f897a487a0b3c16720dd243e321890ea26b1704a914bdda54256ac0818bdca25f337c1648e08a2531bfc815511fa1a6469a46cc70311b143fe2828eea8f7f174c3df9582a11b10ec84650ef92721b226d9d6810ea236ca864c0e9298142e61b796b8a14f1ec42bd93a32a312c562828b14a11b12f48d75077873e57ba83ac575196541ce2ba8fa29d1758a47454e778b6a27f404580b31ced419e3a58e3ca0bb1c3452a4e77a1de39da338c67107f540f638196e5275d408e26895b8a0270b546f24ffb85aa36f27f2c4b301e13f7e35f80da9fab1bacaf64fb58dae4e327becef50ddd3daea3192892a5d3b0e1e58ec29e9f15440e14f238fbe2e7a207c567097a103a5e6c923227a2f32783c6e11d020c0ca394ef789aa4c0a779c6fb2dad3b862e591369d8710e42444eb58b2e3fea751c4f118ae4ea4a7c47af8f661ebca354e9b8172483a709c5a3039537eea3582b696e32dc40cf492982ca15ec2dd85070d0e1f542ae96ad085a018c1e589290319373e3b7930c9b131a1c2be940a9b0b5b9c49c4d839dde1232691c4f901d2567a677d1ab14fd31d626d936c98db031c52d403ba56e00ec00980cc98b3194c7614c53a15229fa5a0cb412a4530be33a8681082e442c2918e8310193066374848d091e0f5489442f98b860be25f4c4e9236119662b1865929492e7e9d78c4f12ed2e1e281951a97030f9c25e88e723512dce345951296630f4c7a3428b90560e7c1454b238e1a41f257ec5672a691ba637493c48f2b1e54372908c95f70f9c25e912e95bb0b4c63a4a15839a1cda4f0ceb9273526b62e189a989d24512057c303015d241e41585a91d66241c0e549698b76421c494cf7921e1241e09481d6919703a49918fdc914f0cec1bb47fb876a061c0e447cba2e21b5482047c999963f7c6e7478f8066592c06647778e364c3c7834771856a52b415c47018e9a1d0462c90e68d7b4e8c2e2878f101914e630185388cc33f9c52a46419eda16843254627827e1232304ccf91faa37ea2f3c37f1eda14f699e86928a7715f43ea45398c121c5a297c6eb2119147e07495a08a3b03a485343ed8cd21cf21c5c50320310c7621d80df242e150c902428b81be4852107c5c514ae1f943c89415101a0dfc78f40db89ae1cea05bc9670ff102be36e867f0ebd02b60008ab5015a287c2bb91651db2245c0578ab9016e036c558808b1cee51fc4fe8ee11549036e3f28a1f1da2171487d9335154a437c54587bd01be15441f380db242e27f425e80f9153102de0578ab9143e459476c891710f63fe443c904d1ec20e9c2e789ad13522adc2e095112a3a1f7495190b32cfe59f41c78ab1015205840ae839d04be09941318ed1154a037c05b835b05162a64956820f039d0a2e43e88ed10f23e34440843b0b1a14e428e849d09460c742308701114e28543fd420f860a47bc49186e30c8102de50f817b135a26a44d789ab076e29ec58c87a50636185410740afa4da287a056c001015a0a2c558808b0b6a2ad40578fab14f605f43d289e1074202dc4fe84d91cee14bc69196cb18da245c5458a39073a018c823868b060607d48de40b787421e940be85b50aee3b8455284bf28fe31b448b89191236018c8238f61121a0d94a97820b041a0e7451c8d87060a07d43b787c904b902be2da85c9156a15dc4d689a9156e4b547b5951d0fba1dc43bb89171232246c8238f611f1a24347f992a321661fe422d80b7015e057435e89050a7a14ec1078a7b06f21f2c0ca8a390cc259ba107c3a106ca083c1089190851702b455a800105163b445528fab21f6440453d8a8b13fa03741a4428b815a00047688aa50bae2ad455b85c10fba0a2c4fe80dd071629ec0c383b50f7a477c7a386f90e0a16542d085a9207e3acc0e58a8b1dee582cb04806b0992232c2b188f10bce216c60c8c2f0582045a1c5ced1154a03740be87a507420d2454591ef1532130c81c886b208e22dc997838b06c90d262e5857725ba13241f3885f11ce4cdc771428b956e1f747688aa50b962ad42bb89ad135214340e690272c764ab4a8785950b2e44e45458a990a9e154453d83e7087612f44148d53038605f43d2890716461c1474d82710a3a147c5cf8b7317020e1c1a583470692083c108826504c60afc1838e131b0a189c59840ad815a0a2c55840ad956a02b400041ef8e06130c56740ad957202b40f7910113fa1e8c87d8a8b00d60fb41ce87df12522a6481c80b309aa21ac43888b71f42215c1c78823058a0462494c6e10b8a1e8c28091fb072a299c0b1818d10be21847d08f6123ae067c55280a922890fb63ef82ed28c62b748268a9912ee140480a91d710461534aa641ef95721f7c05687a30e3e2adc2e08f7d12d246dc1ce897712f23d848268f8d1ff20e3c7da87f904be1dc43bb86b703de0d6c0c3892913fa40e40d1815d07d924a69d28305154a24a454591c31532248c063864092530734b0f913d0b2e2a640e180d7207907be1328a67073a02b455c89ad13520ee453d817d12b64a9caf98a390c8a0afc18181f51252360c44581ee95bb54bc26a9704959f50dc8f64a158eee24a24a0c43b098216fc37e85cd11f61f7c82e48d981ba232a458c5c311ca17aa43fc0e500c121de56e92de8cc73c8c95542e784ba0d1c57d400190ee0b9c53d8ab3156a000443f866313fa)))) (q (q (ReplayFast.packedGroup 6 0x29c615f8cf493af0ecca038ca2935326a436086c3154126a656286c51539265e54783cd153924a605880b913f11c4e13983968a7f1b14910408981120e720c8cf5323a9022604481910e2629a455894b10a7d1c4e38990f514cd1c4e38981711252058c0d587c51ee65094b8c81cf09ee2cca3e2d243156d16162c28eac8e2705ec3e292430159064604481ab158229c40c88acb0e262b342e28f73284a5c6433181cf09ee140c5638ab9152a2abc8c38aa28e274b3c538419182c605ec3bd8dd303222b34054885f10c2171476c8f61034616fc55186eb13521c4c557492987665a0a3e2d4c914d914d69788aae86470b0c66f40898a6a0e740448a69142629c42e283230fb64e94880961f14da29945358a61082f1e8c99943238b8a17445388995132e27cc53385bb02ca0c8c2bd9425181a068c3b7886b1f4242f452f81870f6a1f54617837d1036440a191ca7114ce05942dd8a6d0f463d940d14089873a14d40b1841714422b043e292ed030e2ac495a8abd0f6a022454d8323154e2dd4546857d2d2d0c8e3ef85bb0a323b84576408986fa28ec3da81870bae26dc4d986eb0b8e031c4948a8d0afa41e463590950b3e1694223844907ae54140448f670646184a494cab10b765c1a3e2c535082e058c0eb9568882f058c2e28929082e28a43e28171143e4ad45128f73284a0df4331813d141e28640378bf68f8b073c7b98a25256a287a20cca8f153a2aa43ef89d6882f24a40c385d102c605c459d87c50af61ed4a1287db06fa158c20c8bf718a63a7420b87d50ede10fc0348a3526a228e2629c81b13d201bc4fb481b80d601a451947c58b8a058c056881b274a4404b0f87c516671c645948d12903716ec0b18b3310364ad487d8a0313c62a423e2cacb158e1f1454a481b8b76058c59992b514062b0c3ef81a3220621ac437806300d63e847f98f831522421c87885450796206ca7393fe96674bcc56548ad898222b2596c1b51d3d2ca637e8703155124a696a83850fb617140b18b29215227d453d85bb219e440c435806b14ea43ec74e94f318a629dc4948a7896532a140be91c115711fde05487f695ef4c3c7244ad58e065a4a516c4ef07de3a9cb1f8ca89253239c26d86fb290106b67d081ac8a6b4c0c29a8a69157e2b043ec970d1561240e26385868a6b14d45098a2714521f64b868a1e8a6b15ec1ce853514de29c42e087d9120627cc9d281cd1ffe53a45328a6314d602de26086fb0d7e5a4c05b490394de240c531945314d6299c0b28c0d15fa1dbc4948a60920703ec2bd971714d6240c52f81870f6a05c4533816515aa0df451682fd00d22bdc2678a6516523e2a57bc4fb19fa2ccc67c8bf501120a9c7544ad594ce059407d8fcd14c1240eb8b8a6b0b8629c453787d90b8226544cb857b0ba205c45338165120644f456a8a652b120fbc75295e7037a06d40dc83af16f62cb42b14ad582ca401c0d6490382fa4c8c53045878aea1eac2c345358af6058c982817115aa2adc29a8a05274a07347ff94e9155a2a8456284c10df6461c54985090e32343229acad5156e15ac28c930502c6240c5418535154202cc57e819f152621bc4388f8310ae14b43b7837d1252290456282fd00d231d229acad5260a2adc28c856b12062a0c3da8187138a271c0b881630af6170c29a84e9088a2bdc7c58ea50a4a03ac076801d2bd6455a57bc0fb264914d6b8b8ac5155a1bec29a49038b9a058c0be87ab252e217c4308fa112063d841f2909f033e206c05986f915422fa4b8b8aad0df62b1256ac171260a058c3ec970d15ee27f49d294e907321c6456a8d0095ef4c1499787d92e1a058c57b8a990166067c1be886f14723fcc9434af781f64c1499787b5030e1f64b86817102c615ecb8b8ab3266a13ec57b8f8b05ea0df4594c31116512bde5598aa5099e2bda99ac7d92e1a03ec0b18fcd15154cbe3ec970d215229ea992ca931f9b01ac1cc8fcca647403ca4b885ea61b0ea481e4de78aea1f6437d896307ce379c53b45878df60f9c2c35305959a4b3e9678ab8a60702b43c08c0c9f9b34147e68c2a85d30bcc17453018e06130c06e9438a5e322f454a52ed94fa42a456052d5942e28a48548a12a56f585c61552ab816628d2453c187076a1ef445352a79ec23f4c05652a183ea0c0c12e483b9c9220ec66f529d8a4e00024aec0f101d237a460947e3800a2572132c7e304ca0e3a94cc5050dbe1d6293ec305018e54da92ac5bb0b7e2a6291cc4f520850be6af382f8a4673ae41e590f0a4570594b6d50fda9f243f4406521f8dc617d406394fc94971384525495d88923d6a45ec4cf11791a1634284fb2472257290bc6db091146262839188a42b23b48b7520f8b7a534a4a6c02f129942ae2cf90aaa40b471c99250ff817e43fa5b9c30716e5462e2fb918a96db185c5b64c6b818e31aa391c0250e450f4630d83d0974b02345d24341850e0d028f7c12d260144262dd9108a387155ca5451bd8456583a8d8c4c32ae52d6e0118b5a96cf118c5b351ab823648aa6a1c2a31a8543c62dd90f0a3530094a2e4c578c3a50621a9c03f06a513c62788c56a2d31c24382870d01e2184a8a7ca570e0a1c24b0080f11ecd35ce3a28d72a1f3140c87c5137a38e5aa2855c59321553b8e2bb8ee2868302341a04bef8ada2fba78dcf1b101d44262b591089877) (q (ReplayFast.packedGroup 6 0x38cc7728273051e379404782d50176337c26b812d1c79525ea5d8b7f061a32646de8e471b2e4ed4444884529fa03ec51f8af5292e54e6026939295eb0ff4aa08af4a9fb0c44a5dcb7f061a326472394bb1b2e5b3c182839d1dca02e4a968a34a9770a1c51583052d9d2dfe6de8b7f2976088c1158d971c8618c46a683110252337c1718e4929aa404aa5dcc2b28325b3aa4bd41918554db631894fd292d2dfe1868c991c8e4db4b678305073a09fc5bf8de4a92f5be4b53536d9b7a365c11182251856390c3a48e4905c6337c09296cea15b2ff462d810b1a893c2e2ca8f0aa0db165485650678b2e41b268ecf9b0b4a2d3a391c80f0f223472186c72320ce53246de8e49292e0a441865067a0ce36f46f2811f26d9419e1888723a0ce53246de8e490e46525e08f94ba8e4753247248e4701320a44068926f019611446cb803f0066188c7198c2b0446498c72187531c7a1c8ca4b5067a0ce0a8401e889d03ba36f2833d6a70e921d2c7238dbd1bca365c7218e3d04fa0894016906714560b547198305268e337a02ec05d0d2147462be80869c7f18c47824e2f8c921c6438a95e70d5a47447824db99c7e38bc2058c229b5736ac6dc4e3f880a101c6134ddd9bba38faa9bc131010d36ae6d58cc305a6331a6d5c2df05b236aa6dcccd31b720b546eb5529aa5238da66dccdb188e0a1c65f5535abe220a2416d5f1105937766c9827d1bb954a66ed827d1b21549e2e18a58802f002c00b4b77820a332a3b8d47916ee1dc200bc017139a033229ec4f70a79546e0f08ff11f7a0cf43b65519801a001404251c1814a4702a88c6030ca20dfcb58550d8c065ac2a82c27304d5387670e8d91066233f2a7ec6311e0524f62eb893c89273ce42494f0f8c9218c434a47678ece166a5f6cf0f184a041c5f64be997d215349b554a98faa1ed41c053d18aaa16844145393803e01c29c6ca9d15662a3c7df8aba97572eac5ce8527165544ee32787d3271908be1418e3e845b08b460482331b2508b6117822d184d419e202845c9e1f043c0818cd6963f043c44248278c5a44ea10ccd970d461d14031822326b24e4c6de86491e6652a20eed01319bd012616c8e2a805b185c22894c91bca0774350802d1b2e00f41508049043e52341008ee51c9638cc1e0821918564f4c6de86451e1d08661158dbd2aba0cf458f4049805a365c15094c91bca012461593d31b7a0b549e84049805a365c150803d08a201246de94c91bca0b5444e8cde8093018c32a8235278208647728cdf009238ccb169207004a233c423807101f60414833830c805b53246f286a108a209f4a6e8c2b27a636f411293d31b7a53246f2827d0d42185c16a8cdf009e209c2548e3d0e5a1b2449b888723d600b4a688d04a9bb185c2288b5b1112222c466893b240e1b24719872d08f638f2a6ac28f0d5e450aa69c3fd1dce210c5b388f31c66107471e54cba99237949b694c91bca3534ae682d31c55532635789149e1f486c19e8f0f1a09524e93194bb007e2272931cc2b292638ca787ce211e1e1d84931532fa65e38aaa5ec2e51c5552ee1718cdea967048c6a653d1a356337a991d3231c124f446de82bf1bca50be14b8f4aa64738247249323026600dc029823900fd44c6027942e848f10a489840319b2e00c47238e090506188c1238dbd044247ac445893b2c8a3924a40851396de5172123c053048e144aa58c2cb1c924784a2e54a99d4a1c5aa52c2c9261e337aa4bcebb19bd524eb1692072b1e4f22a40c2bf1bc9470e8e18de4a8f704e415480d0a8e704a46a6545d8592337a898c747226104ae0958d4ca89701645b254398bb25b3a84fd09f1c11470e15f8dbc96a31d0c39f4513806604cc5a8445d88ba0762212c72d1c790dce6cb8c2b175e2ecc10f935904461d4c6de85130a2e193c21291c307de0dcc2b153c98e424f221b9c373293150de31b82a3180950be0938082a85704f46a653d184724f42898c64904a644c29a1c08f011a4d0c6f24a0ba7fe38f2504c5d90a2e38f40858461141613745045423823a3532a0cc13b1a99501e1688e48a7ff05046a653eda13e37929e2c2cf1c55107e23084631c7a107c71953bd85464d629d3c1712c5d4e4e6158d9726b2088c315901d1b794e363e7964ea6eb3794125823f057636f49d6936d85aa337a9a8d54314314d2e53e820d14754d0e9dd8cdea66f12a4763533594760bcc55d532fab9a3532992ca9b15620f345464bb7976e467a991c2cb1b794c161718e48a5e358b472152ed8b8a51d295ac293256942162bc90848d631ac4b0552d5843e095c12a8249047a390c6158d971b7a18749de93152c694b3e96780d901be27ea967c9e701ba287295bce4919be4ad616e8de4a51b08a411082271c864adc6cb5243ab9a337a41dc27b19310b1615f82c3058a20ea8e0c0d504e12c165828abea2af16f466650cfad3a28d2854ca1b0d7e289a789c6b31e25427e1628e48960b2c1454d4a538f461f645295095875649b475685bf153d401e0c38f189f9b16fc2e08aa09ecb2a7c5618a91230e2aaa7a9cac91d870e8c5134ea9a7da286a6e9ca9914f630445594d138a3243c4761858c9a1b288c6088a1a9a03279c0598a1a98eb084c6a44c6b84e60c3a617c0332df92cce599808916eb05c49468d04966702243c34aed844e35d2044c7130111) (ReplayFast.packedGroup 6 0x3794723827d073a0c04b67441f823a107a191c63100bb01749fb41219bca00841918645046a08ec11c8e0912e630ac1ce85130572337c84f81210ebe38f40879423140119161918e471bca365c13e839d056a0c0c180943915750c8e6f280210092382432293c10645191602493ed1c1101266f280210c8a4f0466f8f21009119166f28e491a9a0b6c16e92431c550a5e14b93fc88533ac43e4441f80b206f4a4d422d845a360460d82311c050bfe5f682ff183509b61d48ac0806300c45fe405d8c9e4f6402f805c83bb09cc1364051a3863822016c6171e9603442108e4908a200fc0199262804336f4723802d1c12008464c8285073a014415c4021804200b47048dbd0592337c08d96ce804310a40168e091b7a008412e8645052e52c2016c02104aa00846158249005a32642148e431c8e008410f8d97050e4ed41ce888b06060c0415d893b0856337c9878e490e422db40598a00805b10a47218e4700420774098824b006610846cb8de504fa0e749ba802d2d4d07766de81dd054200f444e841e83bb390c6de8d970cde1c843968e491c7a532401691ef03b919be33787571bca53241488e4905c6337c08f830e8eaf30ac13e86a105aa0e7496a94dd19be0c049a3962c8cdf185c10f830706060344228802d29263922289d22d1c1110a62148e091c8e144c64c828500420e7412882bc8a2710a47048dbd0592337c289864528461072322d4811c11144e7238dbd1c120b2466f8d9705060e7415a930f0cd9117671581ed1a9910ae9da8889108a21341438023174a023471e441f883e337a214c2570041107ea659304883b026414b926e880715b47984353a89e20a2051c5ab01461c6a17fcb771c01023604680fd2c2202ec1fe84510a2d0a3e3f29308848f451c98a91bc84530a84937403198b603f465b4021851e391c6de8e090806008472182290062091c01b82ff14560d4c64c82b9083a0b2466f8b6f226239241fe841f121d107670482291932391c3978e3d021a0b244f694b319bd0d4e7048e43045228ac57a824685ff0a3c6de80211c8600c47048e47048e00dc1398973050a081491d8c98848f38241148e471b2e0a0c51582b500a30b241658af719bd00c670482290c8a00c40288a2b0596392441a822905fd01467048e4704e625cc1428c9924764fe2018cc2b1c8e185c704872f1b2e19bc1418023163e38f2010c28f1b7a100c7048e4700a200846158031147a1cc43928e3d048e3922018c0211856391c7048a0b080601445158d97057a107471e842902660d4c3c78e3308a200c220eca0b0a260ff4211845d1c6500862018e0900a2391c21580211c7a0b2c7248e3f07fa1074719875719320424a9c93b116cd1d5e505805105ff2bd45154021809a01445058731021e291416582ff1c92227c71f884329a60ff403880211d564012215ce471c12282c0288a2b1b2e0ad4215914707fa222446682cb1c921924782862f1c6646a471e933728b919b61658e48885701347048e471b2e0ad4011914711122114165807127b639240878cdf0c924cdc71e40518442089c9468d9718560cbc3189405293a0cf47258d051c421d8421587c100a20ff4211894d1c6510ae6828e4b0d2e108c94e8e3288073824723871f08061f042158e430ebe1d5c322861704520b243368cdf1256230444688a10f9e2dbca4047cf9c1208a43228c2b0cde4f3c1ad82c51bca50bc8f08c9904e6042417f442b9c12391c3438a0b00a228ac2158c2b26da1f3c41ad4a505711f3e7048513a5ae5172215c68700a2282c38f82cb1c921d1c71e810f05fe227c4438ee7228e46a46cb8eef1c6501465d98baf0442089c6cb8c2b006e1f4c3e7808500a23dba201ce091c8e10ac721875f0eae08a42018835264632641428a2b0a260ae241ace090452391c6cb82831456144c15a44039c1210ac72182291c8e185c322875f0e3e30ac337840301f6544c2828ef11c6658b442444038e3e10ac721875f0c8a3824114866f1856013425d8e470c2e2eb45d88b7f1932042400f828513de27ac93c82ff0b6a15bc201889f0bba20d448b8ee322bd2dfe01e8e090592337c57a919a8cdf30ac72386171c12365c141802316b628ac442888b057a040c4608cdf0cde504cb16442b9c12391c2158b7f18564db41648cdf2966391c7048a0b0e8e38f432496391c664fcc01b948ea7e728ac7238d97057a11741fe92d6a6db391c7048a0b14561d6c21482c919be44c496b803705792dfe5058a2b0e3e01341658e490e8e38f408782ff113e221c8a38d971e1e534c64c8af5852e5202505c273050a0a0c64c93fb1b2d10ae7048221044e4a346cb8c2b069a00dc31894051a0a392c21590c52c7238cc29380ac88572ecc5d784290d2a50ac21596ff0c9523e601b94789093009493c48418f1a45a2391c7cf0fa65bfc47c8086819709cc0654425940a01b4549430d8b2e577a147c30d1b7a32645bf8425297653f47238a0b1b2e03ec51e8a3b0e4609cc1478de5011e0b5466f8125025a30ac71e801f109211849f988408e470e7439186c11481282e01493b51112211451e8a3b109230ac092813f19be2e9471e484981f6013403884dd141510965bf830d193236f472394bb292e0c4451e884918564db409f84251c85212600f80fb147a28ec51f8af52a72210442488c716ce))) (q (ReplayFast.packedGroup 6 0x5f485e89791fe6421c6e9483b940e27e460889f48eaf1e9489047298dfe3c92336c6bf22ad144e267962489cb21bc43a8f8312e24b9468944dd8b7605942e6839b0dc61f7c0d1849390de21d47c18d1288bb4b6c87a8a2686e70f9c1d4878286db1dbc95443138b6e3e12187cd5d1a76043c60042db8b7a2a62163c107021a2f6a122c10b1889089e7bf82198b725312095c12b096d07665018a9109aa2a7a095c4b50a9a164c2f5408d943a1c0c514405f8ad2294a010c05f0042015ca3983108043015c02f830b185604ac71e81d91c86102c02f8cdf011a012c02b802104e60a8c6cb935916b62e2447941d980be015c0ec830a83db135c4fc41d9804218ac66f8bb3175e0a4c6f2805d1ff504ae615805f19be023402b80210256076418993bd13d104ae615805f0042337c0468057025639240ec92b5062507669ff805e8257015c02f8c2b0042221418989e9054608641b9405780ae03ecb67408d9412008202bc05f1856008404693bb1bca015c12082351c86365c01181ed140227fc187827305522d6c64c88892686213405d84d71c7a3fa472482db265d015e02f8021011a4eec6de96a7025638f4615804d011a087c02f802100ae390c2059473140227fc18784d704e60aa464c9343003e02eca6d939280af008435193bb1bca087c5d7862b049a192463b8d970e2e12b40f68983140226044ff830f20823f9c26e84d704e620ac0ec80571c6507b6180811f10760e72095c05f004202349dd8de5025a27fc2da812b05ae3922095c12d140212ec06b82eb0d6e1be425491ef061e27ec375883d1409023602f808d047a36f2046ccdf129a017e61580211c12017c04680fb0212040c087969b1932337c71e829d279a4fb2046c05f1c1230ac046812b1b7a4f0472481ed1c8608cc27241ed811a017c095965f1b7904ae046805f1c1230ac1138a3d13d207b47218733025638f20f6c05f18563824113898d147628f44c7808d004218ac0f68e3d0596135c2658e49146a28dc35186491e7a111430988431fe20afc63b8481109237920f6c12b13d1023602f8e091856337c58b808d1c8608cc51e87291c922ee4916408d80be00843158b17175e2ecc02e405f9c1230ac010808d00be03ec084810f193238f46a693cd03da4f14724405f811a087c7048c2b0042091471e805f1c861ccc4f682c7048a38f4704805f1c861ccc10f8c2b046e365c9aa875680bf023401082c704763b547048de52d4a0b0402f8e2a858f02347048dbd058e38ac5da8d4c848b023401082451fd2392470482cf08b909160468e09004236f4122825d11825202122cdbd004202343368e08811b3824615802119be040c1228e43011a38f4399840b14022a3c0a383e3086102367048cdf280e2c5c1228e431c1230ac66f821f175e008428995cb22b609bc24984a5193209cc14c801f1b2e0b3462b8e2b11120db441a884d108a467c23e808d2c22000c27992252c59091689782451b79282608280fd1c7a27ac64c49ef82f615c48e449edabaa230413987571b2d27ae23f947a91e7008447980711932008c9b98d968cdb19b435184a9242125360109429202524ae31586f10c92564ca9d490f9c4a38e416d8dda919b1ef4aaa47cf9b721f3a460c2992ba922862fb86010de9227e35482990c6e450a446ccc704f632fa32bc65717c10dc61b884d1097e2a221e8c02507a1222e2a6855d27452216351864917ae3c7a424c5230fd620d441548438d46192478f8717095e2cd241ac5d5104a028a29dc7b10a7505560aa8324884f109c9c647cf9c6a30942048e2c8edb442c3b68e828cb3021ca47857d007210b232bcc1704f63022215c657085619623e5c0b321991f2601b82068eaf187401188848d3b06047f7466f878e0f247f246578cae311a1a9c62b06a5196666581011c01195e6408107192119160069272892f00d48a493848857043407f8cd6884f058c9b7441f896256cc1fa924086e32a3425e8aa686a741041a9432397062d6458542918f123c6a024cf9522e100b637387ca804300b40108237004201245dc8021005a0124724829119be3bf4300960a85233bb41688e08847f1abc97b402d9b2e391c0168e09050601241ce82bd01321c6c0168d971c8e3824141839d057a008472482cf05a238ac66f805f883e3532016cd9700be391c024802d299232641438021047e30ac1208e43043e0c8c1ce8301261e10ac66f402d804209047218e471c921c8434e823f1856087c0248323157600b464c828727724edc1ce845107fa0c04504402d9c921c84148802d1dbe047c09c8cdf1c7a12d424b8aa88647087c1838303005a04841ce405f804201245dc805e82430a1c64c405f9c9200840248d971c8e048402f87210dfa390c52193d927ee0034af2405f9c8e392434e8a3d00be1d54191839d05220c1464c89e901664ee2191c273050e0c2409c8c9880bf392479993d90ea6337c02f8e3d096e125c51b41218042365c0248e491c8e2ecc5d7812126b24f7c9ee8f450cae0dc448a865919320a1c1ce832328320c42191c755060a109c04341219e664fd4a5e8cde8093391c5d98baf0042048438f80490c8a38243978e4304760c8a322c04902421c7c7238bb3175e008411a83231c861cb471e823527fe0c42024cde51c8e365c13e8049056a0e72024cd970092) (q (ReplayFast.packedGroup 6 0x2b22f6c5cd015a02cc2df851921e2163477083cb08a62aac753899129cd124e77088dd2d85034624985d901a20e5404440d18b0a02b41ce80c9154602d407d80d102ca42d462a45858f465af41ce4493892614be5dc8acc8927124c3d18f9e892703246228aa0880301aca7140f991b2480c65140c981920e2c2bd890301f202b41c5857b0a9e4b840e685bb02ca289459a85ed1d5903e648180c9071615ec28180f9015a0e5c37580c71e163dc429741a38b96100207cc90301920e2c2bd85510a9e152497081cd0a06170c74e85d1072a0e7405685bb02ca124c3f29171206e03e40ce87951d1a0e7c7448d171432261c5118665034621bc7f99167142e0c849138a1d04c2131c6f64493a5c20e541ce81cd0b0a05942dd85030b8628a42e687df0926068c36f886b1f26288a07cc0f929fd240e064838b0af64b840e685030b863a745a08b6f0736240c5948a2496df03241c5857b015a414c5a0c0c9162f4b840e6838b0af6289c530cfd70159240e1cd830512463bbc90f4843869650522f6c39f206d0bee3ec89028193170c064857b0bda073c17d85c30af617a4472936b2e2e3a7442187e5041e0e5c297876f14c227dc4f989fd0aea3b02530ca610aea2c5c6068a0d15492c5e5358ec11565298653a8a61151605f47bd48438b8615ec2f488e5108627f45028a5393ea278e0be87a09087170c2bd85e911ca4dac74e884300d6278c5068aad14f22c5c5524a0d85ea235a4f1d717158a29fc0be8a531821235e37f90c090872a4c4218a8a85f70bec2c3485d8aea1f5432e90d5216e06322c3c5d901110bee2c380c906f6170c2bd85e909764dac74e88d705f627dc4fd8a07141a27d42ba86fb07ce1f7c1d2885c85f73f541ce85c30af617a425d8e9d05f602c44f18a95171242c24f1ce9d0b8615ec2f484bb06f63f541ce89e302fa02c417d936b0f562d04035811917622a9442886fb0fbe0e94a834b418f562a2437d87df074a208c4bb8f611fa62a2a4f1c2fb14ea01ac5a085bb14f5235e2bd936b2e2e3a7450089e3182121760be87ab104625e44bd885d11da4ce22c3c5c3019215ec2f484bb26d65c5c74e88d716de27dc4fd8a0714021f642c38be586f627d25b7c5c11d3a0dec5b78a95150a2e242ba806b17c92dbe74e857b26d6170c2f484bb16de30441bd87d915162a942c38a7a98235c5c5594be582fa4a3a5b7c37b10852c5e0be8a5293c705942b58519158e2a3c55485cd00d60f9c1bd8a7f02fa1eac8f948d79d3a2adc50289e315250be61768b40834b05ec5b740c98b863a742e880c9182206945f484e9088a4dac2f795450a9215342a78ec9037a06d481b880305f106965f280ad1d3a059458b8be5039e02b40648c110b863a7465b81a51d12557c1cf8d1725ce28620d2c5d9034a332c46b89fa834b06944fb4cb79402278c5474be59822032474e8be513ee280c50089fb11ae02b47d589f50f4a05f44fd83e70b9615d481448d78cca15d450387a325c6235a5f2cc1101922f9465b8fab0fca02b469d8a80996f3a745488ac30bb233ba5f2cbe5019232dc3f28fab1d3a29d40568d3b82fa436c7ba876f01623436297839c99df02b4665c4e100d616ec5998395073a0bec5a04cb79d3a032460881a517cb02b44f1c1650b76278a0d2c5d9151e2a545448b33072a0e745f280b112ee3d840d24c11819214042e180ad2da6304262bc3e700d613248d14c118dbe43c429683cb1b9d2db63d18e928193170c06484e9088a02b41cd8b6d06e70f2c88440c99d3a0324056816506e62c5e5018a91155647dc512437386e61fbe8298a0486e705948298aad152647dc51340c986e61fbc1cc84dd1d3a03245648a0315222a04035817d14a602b2064c7ef188a3a745028ac5155a2a4c27080c9254e234a3f7c3730b863a749568501015a0e6c3f78ac915561f742e58b168fdf02b40e79053073628145568a930b96037458b83490fae14d67a38a8289bb477c2f0945f114d12ae32e875486e7170c2e8837317d213a49b585ef0a9215340e78ec901da4de42558ebd09ba327c3f743739d3a13741b98ac7140e14d4565437389ba3a7460887dd188a280c5618a91155613841b94c45a0a602b2608ca0515922b1455686b91525137605684dd159a414c56544dd89ba02b2600c17d17612fb68418f8697c32a8c8ed8a9e97b7015476442db8b720b6a5ebc7df071d137628085c309b92ee63ee87c1015a08644b788ff20a92ec62b581651f9e067a43bc4c10b821f7443b47f58ef21fd25c4c16515712dfe2b58165031d2dde35b8eea96df15ac7e981651f9d2d060588b4096db1224158848a8b7b16f49cd92711f06162c4b687f896b72b3455b8a93155a3bcc550458582ca16125acd0e5091916161d385852b792cd687a8aca9653173c00087dd162d2c7e5148d0d142d2bd651f83a3141d069657a81a4962f14642dd81650926068c158886b10de24147c1843915ef49248784af58b760002529c56b02ca3f3c8594a45956a2a445558729153d28ae3ef930c941717e49904a0996525c224f6c06f230522161d593eb15090ec651383b115050eae1d58884929b3f5c51348f39fae28a2460ccef14451fd63fa9054911305f47ba4885874a285a421c1650b821e84881817d00d629d23d0c1650f41124e2498fc6907b20eca298aa314ee) (ReplayFast.packedGroup 6 0x1dca1a5ca1b28a6289a19dc9e71436073c6069291221e28642bc8f5e83530344064834b072a3eac1ce8929035222244fa41a9869603447d585c5067606a4a79877c83530d2c0688fab06760e541ce80590efa15e48fc84bb2a5e21bc7f9816522ce29fc53c843b03510d2e1a5833b01a2161c7a3859529e64424829954a86970cec02c80d109ba161a19dc0d1019230343bc8aa1072a3eac1ce8a771252222202cc05901a20d2c2df833b08d202b450f8a6720ee31ea234c33b08d201642c6857b21be17141cc458d9fae289219dc0d100b2103419d839d01a201641e980c929d219b41cc44698f8202b47eb80d100b21f0420692f3142510361e98f4707090d2e02c80d11da203c406489a106962a7c7d983988697032454c80590192298c06883d31fae286c7a388ab14ed016619d80d11da203241ce839500b2210c1a5865d0d0e26844e2899d134a26ac1f383cd097a159c3ee8c4f11a6103202cc0c900b22a7c0688ed1155610ec2e5833b073a0e545648fcd015a1f7428c96d10b19016653080588327414c5504059815a146423480c906760e741ca8fcd01a23b4402c8a27143a41542e5843b243223da02cc1650ad20cec1ce839501a23b4402c850d204e073450a950f060a58ec2ca854f10521be43899055120220fc3e5817d224e064c32e80630ebe0ac40a647cb94f25b5c53a4713955a5b5c549405986760e741ca80590b0f30343bc8a83035a2812234c0c906760e741ca8aa120a62a6219dc713067609cc0688469073643ec1078a911d362ad2234c7c1067609cc06880c9073643ec2348fab220202b42c3877da52206b453a433b86761fc436cc27307350d2e0688ed101e20d2c421433b81922a8454c8f710192034476880f113421f942e2880d201a1b6419d92b08ee753cc50e46bb87ca4aca336c5c50dc2203452a9425229e1d2c00a800903c2079406682b688cf32242338e1887d70f342db83ea88d317442e287e5033a3b4486f84690a92153c00a801922e2113c9bb45ed841a36d22f3d361105916f68d684f725d2034442187b11d96165441487470bcd16162318d668a5f348415f8d3c88d31f942e290df0a9e45c4a7f87090e0a0c8487e43ab9086295c3c88fd9101901660688ed101e2229c7a391df0bc2078c32a805928963bf43f5931b03ea0c0c6fd434b9ed20d2c19d8fe2835316fc05c81a8874b2e0446e41f385ea30820d6c17d1795034606880c9035a50940f98aa3074a143428484f7158e2a54557918715710e9629785d9011203240f98aa301a206b43ed8a0701660dec5428889157107ce2ec808901a206b4a128f730b7a04dc23483a501920dec1ca83bb07560e740f985850172326c754952f284e21aa2c2c585153116f61d2852f81a259c40d641a98d8606a2234c3a5035a171433143a581a206b42ec83a501121f6c064837b072a0e7449484690a5e27f42c3ce9b13ed14be3ed89290a5d14fe4488a748a5f1f6c1bd846906fe314c2978a8b14f641cc51c452f82ca2dc42f6446993f22a645438a7700d630021d2c0d1035a161c2e294f321f61f6ca1284bb01920dec1ca839d24aa24a41d28469156627f455286c313bd11a628c8165033e21ac79f888914f10e964fc8a9d152e29dc37d87df074a548c3d5950710d506b61cc81ad157223cc0d68ab9035a11a456380c9154614bc9d2963b155e461c54a452f835a03440648aa3140e02cc1bd8889150911a606481ad15460344a748a071572059457e8a9506f614fa0d6c5d9035a02221f4ca6713fa2a2c03587ca835b14bc0d683e9143e2adc7cc8a7a87d3034429781ad07d203242de83ab1a2e2c7a1f4c0c907d211a43368a1f151629ec0bd90bf0aea0dfc43d8a391fe652ba336c1650b0a19b40be8e9522d62862336d6db14e916f651383b11a2d161653b8e9514350fa606481cf1422161450f89fd1532302c53d41ad8a5e034406486bb0ee64e94b1d81cd235a12ec3be81ad154a2a2c55b8963156506b63be816507d21f6441d86bf0cda16f44b38a75035a2a2241dc56b0a32173453f8997151e2aa43d5817d234243c23beca9d150e2a846f38a968ee703243b98a99156e27f4a298ab28ee714bc06487730efa02cc502883b14011df60b2819f1eea21d40be8971150619b453f47738a5e032454e883d15411aee29780d10a7e53a42c289fd14f62a2c839861186fe28e22c2c0c906fe314c2c245ed93ee29d40598c008b0b05947e691028a7f0344a74857b0192141c343837f06962d7c848855d085a10d401c963d0cb23c243aa8ea70c2114be1bd80d083b72b8c0ed8aee88d315ec28695d701921a1c1bf8b5f0aba10b4977963d0276544a0f9d501149207cc5c943138ace0c4a233c4631c1910f605c853e81a310f455a843d1596032454f80d11406059484a8a25274a58ec5558a91174e5b5a21ec0d101921764599843d0b8a0e541ce8467140e2a8cb1b8ab91d362a52233c5d9166610f41ca858488bb059469790f0887b14bc21e92db015910f655b843d01922a840b2845d274a58ec5568c5f152510f60688a0713fa4b6c50243eb87ce3c021f4cb5b158905a667896f51ad5057e3328573016616fc1e68afd21a2412c234846702d2057c1f483eb0efa1dcc35d843c81a3034456587df01922a7c81c886b10de21c443a8f8310ae17b43caca912522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a40e88ab11fa621bc7f98f4722ce29f2134c26b04d24ff424885f9000a0f820d4c0c9042e01941ca839d04c210345588fd310d63b648b281a9144110360648065042e2aec1ca839d129e2b021f4cf39076e179a0d4c1a91a650f0e3c885c70dbe141487f90930b523c2c3f380c50cf646e488e43aba2ce29fa10bc065072a068e0d1839c80cb03240328217157d0a2e38190c080cb0a2c10b806515990e6e45b83938fbe5b62145c2170516407c541428b86f641ac564821785160194064821715810a2e10b828b0e3e032436c8ab1019226c44da85c10b9a146460687751fa621ac43788751f4248647c1897121e2333434f8457111e1ea4834435d82521d6a10bc065042e497c55c42178ae23edc2d9951512323e34666861f122e3e8445b87dd0b920cbc10b925f075241a413291db07261e9c3d49530867309cc1408921195a3abc9b142819aee0a0474c41c7838e34a218dcc7f050e35fa145c06501920a2c56080c905162aec18d897711f50c6e0648f611fa62ac2145c06502c22b340b090f71589068e80289191ec254bc1a3419583a2353a033c1e524d625aa032c0c900ca019c145837b15790196033828b00ca0dec564406580ce0dec2d98065073617241458ab50a3255e4435886f1ec248647c1891921e245b41e58453153e248c0d18a0280cb01940b0833880cb019c03288a723be4f042f040678192019c55f80c914fa05f43d08ab080cf065403387b100ca0d2c2d98b5f063505862b8900512323d84abc8160832b019c032819506972a0c8478165156d06562d981950d0e0c6e80289191ec255e41a38a7b1472408c5454195a00a24647b081952af205f453d41958ae24a140b0c34716022aca033c065051628fc56487dd01922af4540817d0ae216cc4e089bd211e40140b0815d122e246448d9047116e3d847c68ff3074208341ae838f04ca4a8c78887f9032a0d9418d808f0c3e019c3d6919080cb0de40324347aaf2022a032c065051603241bf8abc80cb0e6c14580650633401448c8f611fa62ada032c37f1f921f742da81f5065e26f44e08a810ae240140be83a1122e246448d88b71ec23e347f9838d071e4a8c8598f110ff20c6418d825f04c602a401386b70c3e065415b87850602252c501806510650a2e14580c906772d2c55f4339a4c2289a145c7c10b6a15bc88c89191ec255e405642238f4a0e848e6817d21e6018c1b2865d041608ac52081f50602097210bc3c30a3648620d1d15d124e13340d141a9a6c23c642b0953483472aac9228a9082bf06acb6e40d181d214742af81c88193016406880c902be06a42e28223284a068c3ed963709ee085c92a8c7b073e1ec414595ef05fb288c50f8a1d230e286210bca1b1fae2a620d1c223035203440af805901923dcc2bd83d30f621af4a128a5518f617142e881cf1e8e430c0db81710676068c27784a529e20fa42d581650a462cbca6f83cd1339068e19d925507a6295437c83470346085c05989f505fa27f210bc163097631ec1cf83d3033e21ac4378871116e239c45488e3042e0c5c81291550d6e20343b78338842f29e410b942c8347068c500434794d627cc53282f521310cee92a8a6314ee2a6417ec56b25064a5a111c1a901a2057c02c82fd04450a2e1e98a6b14c6284c1458a6485fb000417e858d0aee0e1482c839f20c2345c50942fd942a0e12111c1a900b203440648223039e557c000839f1a2e0cea111c15f081a034210bca7901ba27d20d4c39902bf0164064815f035217141ca839d04462a7c10b963715223a6c0004223872a03443f285c501920eaa10bc1a9072a0e7406887e502be01640648ac3153e280c10b84db144a3d1c4488a80842f2b0c54f8975140506a6064805901a217440d4821705fa2adc1a5857b0f62210c3528ab315321afc0bd845d1516134c2ba84a1154a13dc2f48bc50b2a20ac1cf910d10f60dfc1bd834722763fcc0ca8a391b3e088c6e2445d81a226ac4d7884303561a047e0900a8697016400042fd9fae085e0d4805905fa000410b8a1e85fb06a40af805901a203241a5857b0f621a9417e94f1042e288c75490a91cbd0bf606880c900b2057c0d4834b1086146417e8fcd2c761a0433a898b130e289c330900b02ca0e7c3ee90b3114a303443583150ede3b847f1922714390d2e5618a25159258ec9d28a4485fb057c0648a1b153e085e0e685bc83530d2c22e8ab7042e06a44fe8a8b01664a8c438885705ea100210bc1a90696117455b86bf00b2034406485790002210c352868d0cea27f451c831106f60bf453d82170bd9117622e815f08d2280c1bd8a5288d306a41a5945308bb0d2c0af8ac9140a0dec0d68a828697057c0648a9f15420dec54c89e314ed06a60af805901922b0c54e8a0106f6068e55981ad14fd057e02c87c100023f5c3e08059000203240af81a31436016451181a90b8a0e54331839d1d5211720d4ca2721521fd20d1d63b01a228540e693a500b203240d485c50fca0e5448f85ef073a4fa425d880d0ede068c05c834b0d86488429f434b932e11720d1ca77152e068c54341a9832606a41a586bf0fe90d2e5569187152506a65628a7f15522a3c3bc81a382ca1e940be81a282bf16ec02c80c90352288c50d8989130a279c26d834b0b8a0e541ce952310de21c446a8f8311c6057ca6c8a190876) (ReplayFast.packedGroup 6 0x270623f901885770aec9b2839c937b350468d4997879653824c8c56702fa0594035928e9313165481f4985ab6a3a3c0d8496b804e26ca4a9c4cf09922a3a4a5c0bf08922d3a493cc3b1879247604f91228cff45ec282952d0ebe19fc91f490b84fe3752481cc691e823652479c0f519d5088e111843291c3346c6b3828718c5234e2ba94ae9193278443c43ed85e60fb245bceb91ec25b1cabe90f091573e04886441389a619a420948a9a7c24e7a453cfb5057921a6434910c914b49a480e489ba2164cc244cc5772115225e0358c3491233c4c138488f8e5a380a293cbd91786149c59d43f3878e0f14216407580ea0fca444cf79201d1dc63b892f8860b15f418248719db20ecca0d954890d305ec434887a90df1bf480190a323fd21a67f98b7e842f0ebc37e821690873d3497e477d8bf207e43be483d804e2cca41dc16513d920ce00a800903c2079423680cd0dc60ad23fac4b3096a0fd47a4422184421fd4b188aec905b0fc41fa8510904715a480048178af251123fbcc411872149c5fb42218fea303c1108c148feb3084b188d8a8d373a7428086e30b861a6a3f5c06902211f2e9c58fde8f67256c1d788b5149d1eb69ee8aea8f531c0c5674785ab9e304a34fc57102f6570c98c4611891209bc24545c98ae217222efc00f15c917262da91d288b73e9447d44598c0a182c38a91c687ab0194ac485c7249e111436f870b07aa3a8c8858814842f085c8084441adae502457d43918732008208bc2f501ba045a0f6c4e303d90d6ea5b9541151d0d2e2668aa8868f225c15e4319a5120e4a182c7b322a1009e9af8026846700f40664223827a10b2013c02715fd071e2e3851d0aa6418a0d1c3af1ca5036e37080c71a390246a728358804f024406d81a3004e401448d8ff3038e088c0ae87e500ca27d4056900512363fcc48c8f6112a605943b79065190a1ea2111c027038e024406d81a3015a1f94802891b1fe6246475c88df1ec201942da895302ca43c4b6391670ede02a46428a7708be11646c383ab0f0a07d4180816121da1b540b28fbf14ea401448b88e704e2519c53c86ff250a150c47041c78bb2088c0eb81c68447036c048900512363fcc4868917208e068c1198ac904462a0a119d00512323e342da87dd24ba02a43fc86b7070e05860328fba804f009c06d81a300ca058401381a301b60244119900512363fcc1a38a8502bb459c056402781b602440d18065065e0ee49a08026812302447d580910346036c032815d02c302b480289191d723d8448b85b50b9214644a981652d8e43c43b780a90796296c18c81611545057606d809102ba068c119c0ad060a401448c8eb91ec2246c48b86e100ca16d42e4851912a60594b6390f10ede02a41e582bd18da07d418c8acb1546290c22f8fbf08c62a5486c91070a1608cc70743199f421f7c482845907522f820aec0db02ba02420b0d065140d05760d180650f4e02b418c8165158e2b2cb7d8379148502461ad80db034601941978027012205740d185d92cf2271c3de8187076a558c18281ff0881057606d925f0159024619780650346036c1ad80270bb20582013d00512323e3448b8fa10ae209cc2da85d90b92057438f834b0fba49742ef8f11004e1fe45d68d4d0c3e1dd434f81d708b6024436480fb1b090d2e564923d1599057680289191f1a3d8448b8fa1116e15c413985b50bb217241a587dd24ba177c78880270ff22eb46a6802102ba1dd40eb809101f604ec22d80bb16420e421a5cac511f62b320b0c0210e6e178409181d681b7068c0b0837b01b50d1e80289171f42407c47d8a7e81b7401448e89450f2259ec0328319068e1f9452b8c852bda1be435b80db02ca2acc04584d70e760bcc30840db94ae1be4802891d128a0dfc8478a3114fe29dc17980da868f2b5c9408a848633401448b8fa1063223ec55943198fbe401448c8eb91ec2245c7d085b50b921464b6390f111b602a41e5845914b623ec54e416182c20dec0d180650696401448c8f8d1ec2245c45b85b50b921f7492e925f0ff20d1c73b8a7b08a2118c22d83a1060a1dd49e58a49173505860b083188f53459c53b47a78ede254c000478594625bec54041ff80ca17e40ff877d8dba4be21c8d2a30fba1fe43fb83908eeb170490c47738e3e2822389c56721a1137626e8f9a813b155404e46c380ca205a35ec66f264d1ad6337932887d712f41f5467b84e64d32044c065011119b630b93c88c3303245e645f580ca50022ccc599215517b603283848bcf019494d45bd819247ea2d9c0c91d010d660328358872f01941cb439980ca0e622c3c0652d29156e06495f48ab3019477f453f80ca2eca208c2f50821146e2ba8868877f0efc485405980b23c1a26ec9cd18f112961159278813b152404e44698ab62dea22ec61926b5114e22896c0881b032471543c389c222620f7c0dd03dd02862ac80a0872b0c142fa42e988c62322134c0c91c11085e44d82e8838f01946a641a98b8e3b7c490826880cb032410b8065072a0e744d981a9038e1ad454d952f10d621bc76c8ff322ca28847d58a7d04d7459c55841c78352032410b8065072a0e744d989b715821f7c1d496d92b7a3dac8268a21153625dc36f81c703ae0f0c55e87a31046475c37c8d23154d071e13081c7043a401c1dc41a980ca085c064840d0fca)) (q (ReplayFast.packedGroup 6 0x13ec3ef885d250e0de451e485d8b76218441f8f611d72344ca9186eb8dd60e721ffd42509f6217454743ab94fe05f428c8ac30756217c41f89691dc625841e583e521e619741ff8a8f0af213ec216445795662aec5638457158a2a74599887515861e8c2e687df116e522a43ac5cd0f220dec2ed8a7f0fae42f445b897688af2acc16d8419158e2a7405981650ad61f6428c85cd254625944358875120a25c422b915695cb5ad42f4485d82ca15ec42e8aa926d62bf454e485d80d605942b5851909920f9c4608a7f0f6a21743b78fa8918317343d5817d1fda403a005c00b0739106620c8a0115762b1c5998ae5158a0dec3ed88c095cb2acc2bd8aeb039a288c5728a9d0b86140c0bd81650b821f641d99089221a22ac55488790152111475c8af695d71f647ff8a9d15ca288c9d28aa907522e7a572c7d90b9a22dc43c920a883328045728abb08322b0c0e68a2324da2b1a20ccabb0b8a3b3c56183a314462b1c57593a50f461064b5e80c7818e0e72575cac3074617147678a23158e4e943d180010a3216ec2e684190fbe41a4b5e850312ee0e7446d86eb18cd2b965628ac3158e1e8c8388000842308449144ae3841a36ea3c1c4c3260215043c14ad780ca05c2567c0c5131d298671b8d9105063802529cd491a320a0c69a489b8d5e184a005c00b113529360058c18948b002c9a443d580160f52033c00b00cd1db6005876c86a7002c1a9441f8016107a504c00b22090126005804893e7002ca8d49e380164d3a49ec00b12791986005866093c3002c90b468580161a123d7c00b0f5d1ba600586e8805b002c01649df801643924eec00b263d276e0058e788db7002c36d4469801611a24e6c00b1631272e00594de9393002ca3549c780164c724e1c00b201526ee00594f8936f002c8dc49af801659aa4d1c00b21411b0e00586c2933f002ca2d499b8016513a0c4c00b03111ff600587fc932b002c526498f80163afa4c5c00b244d260e005910a92bb002c7de492580163d9a464c00b208122d60058fe6912f002c76b486d80163a1a3e5c00b1d05184e0058612803b002c00e431ba36e22d43ab427d9622569c13e831a8f4f36e46124797892204e424446278262189a117cd93045e380a3c2c00b16b11bb61978b328dc31bdc15d468f9b3a2a3455384c71575183e064860f147519bead295d913fd183e7b1808a8c1b32bc7668ca48c1732ac6d1827b1be518162058617094917f6005953f0dde183435186608243365c0908e4680bb090402e45db81923f12182c00b060a3d9a021c035008514861098d5888db1b841ce416d932a05b42b88163004e16d47e8898688b334cc68d827b18c50f266e682d71ce505b60b689b283c71ef40f181e7076a061c1bb416d932a07840f38009003205b4064962e878f1d4415d43c5819a0aea199cda906650ad60f281e108da4b041ce4201856a36541ce41d58bee4cf20c7c595262103c69ad8201007a0ae200bc1390575002e00589c7002e063c4ed89c2803747b47d294b4802f063c005860f0bfa1e5c1cc8e4a8017063c4e1801b0016005c4db898b1392249448b8ed927c24824aa489bb1306035c6f4401b802e006c60f800b0f09006e00589cd21f61482008c2710575002e00b8027136e075407893a51306002c00d89af02de00420eac0f121f613bc22c401182ca03240058011133e02040358bf0833b0e7c41581698f7a2e6200bc7e501e2002c1e380171346171c0b4911113be13a476486eb03aa466a0b4c0f10ba626dc013819c802f26bc00b818f01e20f14005801b079215944db802702de07443d381688acb1714a7943c99376063c4e183c50c0a17f434790d7133d005e07883c507920f1c4e6904f03e2268c00b8983252a267a290c0f109ea19bc06b89a3135e267c4c591d502ca23220eac5ef026e0474337418f83aa063c078852109da1594a128c368acb063c078852109da19bc06b83c70a3a182a290c5db0a4226dc0ea89bb134626bc26b80270aca262c48b8ed90dda4f844e446ed804e262c8ac839f2219176e290818f01e2176c33780d701d2182e30589b68bb7225c29089b710da07540c780f1097613cc2ed80d701d2182e4f7898a8bb726dc07883c9078e12e437c860b05d626ec4d1899f138e1f2c2ed460b8bfa182c37689bb1346267c4e386bf0aea009c69c8cbb13160b348bb48978a4226dc01381d08a4307540c780f10c1617f406484f7284a19bc8e386ed235a0474094930f057107560c780f1272e37a427c895d01ae0754b8b9425134627244c589c7135e17348ea87d9080722dc43c41d5831e4e5c4ae81d50a4226dc4c583b302f63ddc2014521831e4e5c4e44403938e100c4e689a283ab063cb8a899e831f07544db8983001600440c78521010203c41e2971709ea267c4d1940d112d07564c18027031e14844cf84df00d617640058011010203c40ea8bff09d63e2234fd67b0739148607883c51b110fce2028c30831f260c4e580110016063c03f89bb131e01a434f418f81e2174c0058521078e00444ee8063010215f434683f3097613bc4db886d0ae2177448d8ff3031e05e40be85630f6a266a4eec9bb13ba1a7e4f089b710da009c34f898a93c303c41e2800b0036539c0b7899f17e61384a0684e917e90ae663782b90739277e07883c507925b2214ec29d2301) (q (ReplayFast.packedGroup 6 0x52a11dc0bf033656c2101c0a7047602fc101423b8a0a029c0a38aed0eb907ee01e8037028d0536053814d017e07ec101d6550db210a20fdc14d03f602fc38281dd0db225ca0fdc0c5017e029c28281e10bae18dc243857f08ea07ec3849169139a22d429183f10b56003c0db930683f707842bf89b70a0a07ec101899b0eb9080e053850503c20fc4007807300c2294498341fb8a0a08ec3ae414d814e14140a3814d124207e6a9686f500fa3bba0a6c505014e1b640a38037057215fc11c86d92461029e07081f90dba065c05385c7029a1b6409484871929053607081f90dba065c05384870c6e14140fd8307029a00dc1048065192907ee05381f90902121c36e86370b8614141018bff00ca05343a781fa83f3029c0fc85c70db219cc08e81292a5a0ae437a8eef14d6507a339c1f9014e141433984830dea3bbc18395208ce7141405385c703f21b64246811f0eb629ac63a4643804e2afa0fcc9231dde2dcc07080e503c2248c022801d0db63bea053c0a703f2001c2bf8643222a2c5449180c7088e3bec032960b0571190e05381f9000e15fc28286f5040a1234318811f0ebd15fe31b82050db907e605380e101ca14140f0801d13be011401b8923091a21d403281f90e9e04a481381fb8862009c7198d472b8a2a320fcc505014e078407289df01c200740228923091a21d403280e1032e3252053c0e101ca14140f080a703f20074022878483f3029c183850503f21d6431881fb04a6001c10480c7179e06f43399197107907ee07280e1014e07d40fd81e1003a06642eb85250ee20c1c0fa80650572047463a41f981c203940f081f903f61d9a0fcc505014e0c1c86280a70a0a15fc32181f9060e03a40f0871d0ebe2734b0b81bd179d19ce1cc8afe8c870c1c33f457f81c2039435686ab07e1029e18380a706fe038436e81970dbe15fa053c0e10dba065c36f8307014e15fe95d8642814f029c3398485023a4b1c956857e8ce7038403286dd032e0c1c64a40a781ca029c07086dd0d9e077428283070dbe19cc1f884750c8519ce07086dd0d9e077418386df090e190e36c8c9487e3175c94981e1003a277c60c40a7860e1b3c31b81e10b4a029c7ee92c70d164acc1f888b50e3a5742053c505183e169418386dd03c2029c3a08aed0ce6319432189b7017e03840a340a78dba18dc2828c1f0b5216942ca8307182a02fc070848b014e5224ae84c1f8b4a165401e8c19808a122a60ac1e104121d9e00e86db869a0cf48d246438db60fec3b3461b8c3610143219590958f322c62a8335195d22864508ed282cf2b1c60a8a232176059a60ac02702cd09ce13992568dc309cc3704c1384e63c722fec2730bf903c613980f0923b09cc68a477184e624721cec77107392936526839c8cff09cc33f48a7914e0e72481c27312051df63be839c970f2e1c1ce483390660e72608d2cb07391a6e34d839c962b2c541ce4347868e0e72048c0910739228613988a0981f09cc8f141ff83fe0e720b0c16107390fa613983e895a309cc56841a984e606a206dc0db0739302e1398c2e980b09cca9f492b84e624aa600c27321491db63b6839c852309cc1484bff84e64fba147c28f07392fd61398fd897e709ccab34bf184e647d25a8c27316a12f86950839c979f49f41ce405980b20e723d7c7af07391ba6374839c979b09cc7be46198c320e72016c02d073919f633e839c815f02bc1ce4bc5a6120e725e1c27322552ee61398e1e976709cc93d4bb184e63d422fac5f507392e6e139918e872b0e541ce4b9384e645825a9c27316a52e261398e26970309cc9374b7b84e646aa5b8d52b07392dbe5e7839c96bf09cc9fe445d84e611725adcf350739065e139819696b309cc90d49c993920e725a0c2732ba9248e491839c8e7f09cc39f489d84e62272378c2730de12cd61398c04865309cc1944b2984e645ea52dca5b07392c86139923e963f09cc79c4b1984e657c2588d2d107392c06139924c95ff56bc1ce45b38b660e7257ed4bf07392bee139947c924309cc490458384e6160a57bcd8707392bbe139922e95db09cc9f84aeb84e64fea535c27323c11bde13986f692e34e741ce490584e6466a44bc27326b921d6139935a90c309cc75d485d84e64afa3e5c2731e951bd61398ee48de709cc76f46ef84e6225a373c2731d891b8e3e5839c8daf1b5c1ce46d58daa0e72156c2ad07390abe157839c85470a8c1ce41f783ee0e720fec1fd073908261398208854f0a9c1ce429f853e0e72158c2b107390aae155839c85430a841ce42a985520e7214dc29b07390a6614c839c852b0a541ce429385260e72133c26707390306060839c83eb07d41ce420384e6080a102c27304090c261398308861709cc18546d18da20e72181c30307391b76371839c89cb09cc379445784e61bd2069c27301a50af615e839c856f0adc1ce44198dce0e720fcc1f907390ffe36e839c875709cc377439784e60e5a180c301073902f605e839c8187030c1ce41679576115c559841902ce2ccc5638ac50fb216ec2e185cd02ca0eac27290b2875715ac0b2851909d213ec5548a8f07ce230453f905306f62b0a0b3cab31576115c2e18419158e0ffc5618167151e01ac1d584e916da2aa21d5cac702ca17343ef885d0319059e56385cd07fe0eac56187a30b76059c53581650b86) (ReplayFast.packedGroup 6 0x65c80a85790fc503be02d8ed11079016e27a805b0b8640ea02dd2391da2073c5bc80ad00b62b245658a03144a2a7c16d83b301660594455405b81de073c5bc84f5015a48e402d8ed1084a0c9c122903b0be20b1e2c9956a848b073c0568425013e5164a8f8f29294e515c1ee82450ef20c3c14982c71f3a286a163c2c7164d0c3e5b0830f0e661e641a78912864f0c0c193809f2a3e529c5f087990f020c3a193cb6325fe0c9c2ef8c43021a32d22efc1072c9110965038a0513ce0ecc8a040ef89ea073c3798b930a9a17c202dc4f500b61d2436c903b013e164c517405ba47213d476880c900b603bc212809f28b20d1c63b8776884b13d421287690965109627a854d039e17c2163c1d909aa28648168a94848b2a4c550954b140a29042128c3481df1b6c374405ba47213d476880c9019e016c3798aed17260fdc1f78ef12b2a12d40538c7713f2281419f86c51c61016e02d84f51da217640f280ef058e00dc12285df1d4e3c3a2efcea10bbe4812163c0cf247213d476880a713f2281c50289e70b9a1f641228a03298625dc3f989fc848b073c5bc40ef83ea2cca053c0a7187a0b1c122405b89ea027c077805b0ecd1dde51787698b2640ea3b3d1f12c1509161228bea83ef13d436c410f83ee0af2053c0a7021d1d666148c1b05063022399ca3309aa28d2374c0c918d2240cb75803f2a4d1b6e354862b08ad1b6625b84b50a9a496230dc259024a0c42012c0250c350b1e1638d99187919fe0138abc8ce7318c6b382851a790b1e6cc82c68cb7192444d4641849e2ee22f6c4bd1cb516660138a7c8ac3009c4ff451f8192075a28ecb41028d13b63f28d0c884f087c18843f987f22fb404043f9809e2f6a1caced9122e21f4476947f0a66542a1a9c13b025e0ada19fc9fd13ee0f344fc42c1953227f426c84c315a50ab6032883c838f071c2368398848b041c0808bde814f0414053410f9892043c12242a78e820d4a14dc3a9140d071e0e38ad7055a0e6407288070665071e28f85d715ae0ab415380e500ca032419f81d705360d9c0dd8a73036e2ed4adf85ed0702180c3b487650ed60e64b1983b909da202c3758803002629548ce85992d5e071c12d839505821ccc21342c19b46344419b8e708537147456b829b055a0a9c07284ed07f20b040e2cd7f038a33da19fc51f15ae0ab4072815707e1071619b8df882af0cfc3b2815714e6071228fcad7055a039406481d119e2346c19b8d6b0a3b201c1cc44ed9b1633e419b8e1a894f134c546447d8baa0d9c1b78fe30c821ba2045c08b156111d616b8d748883174c253442988fa43aa1a5c7bd06ed0cce1998d8d0696388a1fcce551b360cdc68343f581ca0fc69458d1a872b368473683371a1d0d2e19b8cfa864f34dc62e80ff197108ee18c823b0cdd0c6618c89ff09b62aea18cc4d909ae280211dc23b056256240f6c1ed15390ac6101834b140108ee55d8a9b2b12080a104c5cb2ce907ee38f81fa8407080c55384cf13fd080e27184cb13f507eea3484cb152d071e15382b1028d07064de80e483371fc41cc41858cd2372a0a1c6cd1411039603280c914d2498407240e7887649c435b844081cb009c0328a12814f366462480fd190501867148dd704f237f202bc9b710fe0072028c02700a20e640fc805100ca0f4c05381e10bae171c0cd85391e8e050c8ac8397064e4efc37580c7053e3434072823b01ce06ec0db8171234a015c0a384ff2aba0e0477781f7092200742cf806107f2467202bc1e100ad03960fc805100ca0f4c1cb80a7033614e47a3832703c203940708171234a00740fb8380828707e4028806507a6029c0cd8539072e4af468640e783c21a740a18057938e23e2028c1f900a21f9405389e5051e4e1c55d82ef00422cd4704405181ce029c02b8f170d46061438b82a30caa014202bc9e5014e015c0fd81c1037a1ddc010812502360ae202bc0a703f2279455d85e1038e4f8c32a96f100ad07ee070871b03f6047409482b883f703940f08acf131e4c2c02282b9025a1e12073c1f9014e13b422280e703364e9455d80e90bc252ac0e3ca7d0c860e840fd419b888a13b407381f90b8e1f940e3819b07e107ee59e8cdf1b7a0b249a583011c1107e60538027011207e40fd84ed01d2111428e80e71fba157c1fa87f50e2a08ec35186ab07e2165c0e18eef091a031c09a897283f707e4053871883f327940538167004e2b040fc80891c9107e637c86fb0a3e2a9a0c2c637182506063108f268297009c55840a78296031c88a80a70a0a0e540a3414d84a61d7a0a5c0a70a0a052c36f814d030207e40a341818296061459485050dbe029c0a681fb03020dfc1e580a90b7a2b6c90680ac830b14140a586df014e05340fd85c7249e12240c78447030a2054aa98065041217dc318871d253106161a78b888303171c37a82050ab2063ca30414d8b8e1b7c28283070dea12340c7948d0ab220520a5c50502960c1c37a814d03024b0c9b9830c8303052c05386d9060e1bd4282952d286e1d3c0a28431039a009c51d8a8d00de1e9a0a6c14b060e1bd428281e10abe15840c28181030e1e1410a86370d9e15fc3a7874510ea307c32d861313e60e1a0a5c0270a0a029c36c8203029a52242149489004e48c432a96f10296051c0e680a915820c649514429957e48c40e686552de2)))) (q (q (ReplayFast.packedGroup 6 0x1ec42bd80c916fa40fc89985910b2a3d5c52a93670e121c140e781bb1e8e0efc174895d040a07943a2923085d3032413fc7870ecd08161a7895d002a00240f283c482eb245c2d84089811203242b0814fa176279a044c8190111024e126830a805f05d4150803d113a05d41508249007a08142fc8559123a0cf41398b8316b252349cc80cf1dde2eac5c78b2b17462c6c0a78b9d005e54dc579402f878200bc1e88093118905d6124834d08ba05d414f835517e603942918525065645d43f1833504fe2e0a0bac249069a1174292848902ea0ba2244c5a10b2218ec24442e984920d34174845d90ea0a8a1a6c249019e3bbc032834d069e0ba41518bab08ba28e40378a8a85d316440678eef0b3e1244174423793fa0bd455940cf819e2ebc0328efb046e1edc5d780cf00ca2ca414a8b830556071c2cf8a490b2241e406481d7057e2cfa3dbcbaf00ca033c594829f1715190650282f5158915560678a4909f613fc0eb8b448a4f073c97581d0819f1fcc06742e98a4e2a645e98b0b08c62e72067c7d30c82033c3e98555052a2e0ca02965107fa0ba22aac7d3280a1f4c01b8555049e52422aac5a10b2220542a487d32c2e15543ea87b68fa72ebc2a4855308660e5c0e387f485d3071c07285230a4a0e6419587f10fa61f8c19a86a105d11fd6afe85a10b2220341cc4335960e2c4c19a8b088fc72cdc5e8833517291f4e5e08b2f066a2e423dbc78117b1033e2a98549019e4e6415088970865033e2a98549019e10cc3188b210fa5122640995e8819f154c2a49617085a04cc24496eb0556033c5c181e118fa2e1415582c31635122624484ff09f61f8c0eb87b68fe701945d7427797062c2c13b8b848fc7167c2c887d30922071c5d747d385562eba244c59f0aa616442a48489091610bc2168aed055d1ede1cb8b4486d700140cb41558fa6158c1b581548e4f1cb43938e448f4f223462340418c6e0104102479f8c661cfa3c2c12116be5992353c4e50d4e3ec431996568ed303242e28768878f0f1cb52477d8c561d722a5c5c50a9647e206ac6f316320354b2a4777813230023b6c47f2dd51dae0cb80052bb91da658c881281e303c4b52465989ea15ec0128ea70d0e0fbc7c78d892c7e196412a8a492c7a0af2196c32d0ac5100e201910c8ecf03945ba4763804a5baa20fd05d0b4a1c3427c904f226e222c20f47238a163e5a2d8c5b12d211ba66a9869d138d1b76181877c822f133c08b40db8a0a036a36dd2f704011a6e0be88d28d0b131c3cf465b83ca196a33dcbbb056d19462fd89f28c3315e434244938b7e124a308c745125517b620c876c8bbf1edc42445bd84b61c8a20fc41f13c5146e263851a881f1944a8643a589860f34207810902060e94477457f879a17b2247c0df1309103e20780ff06250e4e0378c2a857b31a415e42f9887250fa012c0252e2e0be4501848f0725140682989fc87270be401285bd14090be617c839324da5c5c05682f907261e8c2e185bd01921404513961f2d7a2dba280c2f925b60e4e17c97170b7a2b243ec85010afe28949d28aab07260ea445c93ae8aff5c5c17c90f501591406b8b8619039a28940bd86dd018e26b455582f90b7a42bc56442f985f25c5c280848f1595140617c85bd1599123eb8b8c44804b00949564245952a2a4c5489057151508a60358a88804b123c114802501f6032412292b6891f15fc74e80fb0192177a114c5c30a0200942bf86111d3a0be407d80c90e8a123c11485df8606021c2ef4229888e112406495050452360c3704229889203ec1149664891f1d142478489007e3cb41f046119d92153480a457f8afe14040128e9d019203ec2158c0b05fd0d660b783588a6b2a1454092db150500960128535060615fe17c869a8a6b140401286dd0a6a15fa2efc81b185515fe74e881b061d14d66589652804b03ec2e185010192177c48280252ca614d474e80fb120a3d6c3f184471036077432b45358dea15fc246402581f614d42ef8905036a170c28085d10c2217a474e854923d23d6c3b885a50192170c28085e90a92087c228871f0ba219ec15d86570e9e1d1423880248cf73a7410f850108a21c7c064824d1dde12343a28c2b004b03240588c91192e324c0128c8e8c23177c06480fb120a02c433d8c808bbf14d40da85df01f643a22efc53501d6140422293a901f6170cb8b85bd0192177c00486db17022fc401f861113c2148c831876b0ec60d6413087811bc51b6e22285c30a0203248a2848b032e0f5c77792c10e8a2fa22efc4450b8614044828e9d1eb50fe622285c307f106460b281908a6b03ec36d42f985f2177cb8b8a0305f2170c81f97170a6a2a447688aab0992140455a86dd0bbe40542a792ad0192315c81d83cb031e20ac06e81bd19ad14d617c85df0b8640fc76897170a0203245488aab00d613240588c911816309217cc6e90a6a02c4b8b80ad0b76170c81f8ed10b7a264c5498aad00d6132417c45358dd25c5c28080ad0bbe170c81f8ed10b7a1b7481d905315262ab462b80dd07960d240c785348dd35c5c05685df0b7a1fba36dc1cf2559177e2de85c3204e5c5c05685df20a625322efd717015a170c8138ed10b7a2b245558a250b820594212c0df03210c9e09d8086861f032461542458b8614043798611048a026401f80ca848b1bcc2e18501091e) (q (ReplayFast.packedGroup 6 0x10ca04ec0070af61ec49d18155002e005410280c90b22148c9e885e9131602741a795c70aaa0a3c288409da7a215ec00b8015246e05542d08f570f624e8c2c88ecb0caa48d429280070ede081406481df013a1a943c880f106fa09740b98179ac5e056653390db14bd03c600b879102aa164476583812e22073a04ec57b0b2217a43758e9d2bd202741a8913f18a6076a003c57b0f624e8c00b8015040a03242ea85fd0fca3dcc8ac8a57284a1e443c4873f10da2704329892101e25a941be8bb30006001c13b84290ac606dc0c541558af608141c581790d4a055400b80c902b207349d28ecb0b2a295429c81d50f3a08361a7818986561b6a0acc57b040a0e2c0bc86a502aa005c00a80c9041a08dc27b85e90b2616542cb94cd14aa1c44387895d02e20edc36d8345047e0ae401e8b89017a00740c48158847f1b6c14b930f2912051c127839c846f083411b8fc107a508de2bd8205071605e43528155002e1dbc0648a550a7207543ce82371436288c50e8a1f21520bf421d84c102ca15ac8df85091a1602a41ab82bc846f08341cf857b0716005c3b7823f046e3cec54c423f840a0ba211bc20d073e0efa106c57b040a0e2c0bc86a502aa005c0648f5718f61fb41a786da82f315ec1c582050b8a4564a1287db0cc613dc0bc837d076d05e68ac839f061e094454c83bf143d05562bd838b040a05543528f73028250920aac0c925da005c102857b02aa46b42f48129039a164c2ca8f5714aa05e4a1a853903aa3f043ce41798af605542f485951eae0e7c52a91ad039a04ec1c580170ede08140bc8249061e083461e823702f6094450f423784ae43740378a3882f303248d681350fa20e7c2bd81cd02760e2c3b781791e420c3c1068927181a28e2106c2511532134c545417982420c020aac017040a13dc0a08ecb0b2a295429c81d50f3a1644aa88509027212ec3d8857b019217541a782bb1d8e194c2b1817906fe005c102853903aa1e741bd87d11e4208142bd838b02aa2a745598a3d10762a3a0aac57b0716055454c8a35150e2a5c0b2883682ab005c3b780c9041a05940aa8a8913da28da106ca39151629ec3348ae282ab10ec2e585190a5a461c47b87751525005e00a82050af603242ad9415002e0e2c3528155047e165452a8f6d041a17c4974853c841b08fc2ca8a55046e3d5c1cf94151eda164c0648015002e15ec102855b07161a940aa813b028204a409a81cd069a1a04106943505762924a4e830f07822a6468b8a1a87830efc50f8a1d2152130473343bf9a2e1284552439391da128a1a6c30f04a228e41c98a8a84a3345c50d8a190826283a11fc237002e15ecb068eca846f032400a9415002e15ec102855b07161a940aa87b10baa08dc4178a5527a20e7c2ca87d7133e3b2c2f481cd026e13dc15e86310d26192c0bc825104ae08fc187ca2305d3345c559425795261e845454251955a1e84552423f8b96146c51a8a0f080628e211bc0c9002a505400b857b040a156c1c586a502aa08dc10082b91c7e18c41a6963b1f82270a11bd4150c92032400a80170af608142ad838b0d4a055411b820d1c7d08de064857b040a156c00b838b0d4a08fa0aac25104ae19dc34182bd04024bd43304017a82a156c00a82050f6215ec06485d5002e08dc174837f04a219dc341837d0cc20cac4ca85231fc60c940aa800f00260fec38d936b061d0cae35786a304010c3e352820085d308dc00b9415077e08dc00b9415040a03243f682e90af616542f48ecb0fda16a42d08237002e50542ad8015040a03242ea882507820c3c19543c18baa1a943158bcd2c3a11f447a864a877f08140648a551e0a3c7c71f85f90db50cae36d83b70c6242e2187c5d503761b6c32586310cc10ba6b308f1f1c7e1b6a11bd415040a083e12b8310802f5054102868d06220814a0a86810cea00544e18661041a1a34790857b0ab63a7435280c90572005c842932d24610836763871b013e3d3200bc205282a00544cf868d0d02270c18886750cc23c842bd855b1d3a1a9406485d525ea0804524834d007a5274067837b067a16f47f194e70c264d9c35696a30b56179400b82ff1401005e00b8641046e433c35f816519fd005e6d782ff13ea08344f44015840a15ec06481e103ca05b400b8e9d041e1a9415d8201002a04d4974420f8f22156a00bc16d03ca0784102857b0192083c00b82b504022704352401782da083c0f281e1040a15ec06482e9061e07341c585f10d4a005a187c16d041e15ec10289b9019200549b5899d130228344d242e982da083c102857b01920c3c00a936b05d100560f281e10012005435283c4861f03242bd820502da083c4ce89c5137207940f080090bfe0e2c35283df13420aec4d586bf09a60f3409c8e5885d326044d289871db6267213fcb8f16aa0cc4595420585d20cac13f830f0ab60812187c791065609fc102c20506f60c3a13fc27f29d22602195c27f06f60c3c19583558ede10fa195c57b019250544d189af0e021d2419e87050db50c3e3d8850d29d22d0c873427f819209fc19580fb06fe206c043830e840b15ec1028a550b2a437a102c7090e0a0d541028747039e46b2102c02501920814a0a43558e0a1c2401287b10af603243a087452746115ca0a88330f1627221a6d4ad26e2505219ad29115410cae07d80251da2) (ReplayFast.packedGroup 6 0x1fc4a9242d38152161c0329617006e0ccc0e382391df614f409e8d3d05a6355229ec75f091a39a454e42d381f6049c01b80650472081c30a85f71df602a42c38333038e00ac16984631cd204f46b342d3811e02ec427893b057e4f7ca428dcc824f00dc0328239040e17dc77d80a90b0e0cccb0b80a31baa14f416985b10ac2049c66482c92de236b22b0c0a3019215840e98d328b63028c01b82390b0e375407d80ff291e3322169c0a31baa37cc0e38df50e5e02a43af848d153908e62c380a304720b4c6ea8dad0592332469981230a3d14f605180a90b0e00dc19981c71bea114423084631bde4ecc6f542d38b0e08e42d88db705aa33441698e0b0a7a34f2199c06515f60cca2d8c2bf0472028c1618dbf198a348429ec0c9037a048c0e943b1849e1f22199c0a3076238644858c88855b45f43fb81090c190a560138aba81470e6403281d1055a1f9459880a314aa0e12051c3970732074403282ad166216c42eb829501ca1c6c8f2853d01460cca2d8c397052a0194b0985b1070917f612d80848b7b019463d82ac8b63039403282ad07a62954357827102e2004c1928332866303946458c71066231522acc0652951155603288ae8a7b03945cb8b6906622cea156c2ad03a3039403280c903a22fea049c093054514c615182490615129e25389210ed1146e51387c5159914064909368895f170c2f744a781924d521d5c6a90755128e1d88e0889235abc2cf9434891f172ca76843b1211122672f872f1cb905462cb815088fb18b43fe446f8966222c4c5445d8e122722220c3f3187a39342048e5087e70fcc616840b1c9d0fce20383f2887f093c5ff443d887a1cc4447443d9c6a1cbc7004343868655b2219ca49227a3bba1bbc2710e364b4a196c32d06ed0ac607280c9128d080e1588203157505ae0b580008853135c25343fb801e4c6c34e43d184aa0c221e2ca7119ed0f06013934a84ff09fc072434b876a0d2a1dfca2109ae286a1a5c1870695043e061810e87630ec4142c285072e391a1d8c39719310e7695589e8865f33f46c8832f1c3a0cdc76e8e3a8147202440086b301450d5e0038a6f01922adc3cc878102d605c4681435587522b2a1a6c1d704390d161cb8b8905710cfe5ea8b8d05062daa195cbc50dd641b2182ce9d2092444a008c6931fc2004217ec4c71aad0ba623f84e4855f254c55484e1151109fe4fa827f140a08fc7c889e685370f9441c427f847e279c4fa827f1166280a14bc6a3119109fe0a789f5000e45644ff839f13fa08fc0b591bb13cd053e10689ff140e08fc0a742778766123a12bcbbf104108fe11f823713fa158400382518fde280a11fc561041b09441068f73047e280a128ca0704a227d412b90bc84a317645998a0506f61404501420d940e073c106825114050836503820d140e095c85e8be484a327f4932897704a1095e4bb8f611fa627f2128c29b23b508de4fe82370ab61dbc29688f71db2436c4fa8fab22ca279a11fc9fd046e08fc50387a324ca522a11fc3550ab508de4ff856124c2279a106c819107900462fc8010840b141c62941df997a040463141db955e281c2618aa283ab0ec456641bb947228cc5208a35280610f20c5c57d0faa51b44ae41798a0e56ea0b9c3510fa9056639989e882ab1bd424640f1804e28ea044c089140d02d6204892d125e231c4229207016a54e204fc5f1026a5baa00bc50d0ebd005604c80d2801704e4b754007800e055400b876f002a0814188800b02e62954387871112ba0df40ac800b000e05541028311002e0df4124801502e62954387871112ba0324b0993a68017001c0aa80170ede0054102857b01921754635831104aa05cc52a81d50a72027c2e28f73284a1e4404e828f0daa002c0788511132a58ac1be853102b2062c182950904fd05ce1bf83d2813f055400382050622005c1bf83d314aa07540dd4007802e032400381790b2a2954106857b0f62005c0b9940502f2170c5248007013a165452a840f1eae16440aa8205019217540ed82b91d8e027c753823703be281211bc0a70bca2f720efca0113f20cfc35f8e30813f12bc04f8b4c83b705e40b9859514aa3d5c2e18155019200f420e80cd012a55749184173800e05e42ca817314a905e600380c902f2062400380c902f2080415e809914aa1fb41384179802e0d3ca3b80170af61ec41a781790bd23b2c0aa81db031611020edc017069e18ec003809d040a06ee29c879c831706ec63d4179800e005c0648179069e12220bcd3d1000e05ce0648188813b0324976400782e602742bd8205031617a40aa89c10a221a943f280c9000e005400b87890f624e8c0058f6d105a521c2198ecb0baa076c6be85250f220abc3b781cf1f560c940bc41db81364bf20b9c57b0f624e8c00b8015040a4dac3528789139502762bd8205002e062c04e80c9000e05cc15981df1d3a1f440aa81db0af6062c2f48205002e0274064800702e60acc0ef846f1d3a1f441bf8155040a08dcb30915b0e36191412e4237906a51da0efc6a90baa1a943f291c083b7175404381db1226488c3d641db947a28cc4f48a0d146d05ce0c58172837706ec0e7418b840a16548538a5482e715ec2f48017069e001c3d893a302aa005410280c901e21a94ae086d70c061c5c33040f1a80a1f441478a570f121b8c52485110ca6))) (q (ReplayFast.packedGroup 6 0xaec06380ab0401054e0148153001e1bac04e82bb018e0ee474581ce82a700a437582bb018e0fec007809d02a60b72007c029051e003a060c02714d1003e0148153001e1bac15d80c1018e0cc419980f303ae1a72199c0290dd60aec0638201003213741888255004300a401043318052074c16ec3bd1a7d0b4e0148d6c84a300a42804049829e094404e823f00921d0c8214251841a053c0038a02841b1f0412889fc809308344c0804901390afe1d08598856f00a4251942f12e50ac60148e08840b16948194189805236f2090c0290311041e0148d968207040c1818b5f00525994181410380520af4090830281ff3b442ea82b101fe00a45d78025265a326411f8103020e2d940278c2b0212042c7048d4d1c7a0c0c2f281b50ee1041e01482b9267e0c0a081c029004a4cb464c81031af630aa081c0290216081471e40ff80520ac40038cdf0bc20e1c11f8029004a03fc704802906065bac64c812101fa092c61540ff8052009408180ff020e30ac64c8e3d0a0e5b32158c0291da203d49678cde855700fc607429f8ea6186a140c40708be586cb0840f79d3a2fa45de95e701ed09fe0148e4684fb1f947b885da846300a42e294750fca176c118945112525bac15a8c510d861d9a12cc4e508ae14343be424380524b842e285db20a21e7ca3a423983ae0652118c02910ba35b2112c029175d081e0148e3c83a300a49aa41c78052351a0e2c02917f907060148972833700a44074195805235320c0c0290f09055e014966481cb00a452940c9805255ba05dc0291855028e0148120811f00a499f40838052128a032c4470f2d00a6014816301c900a61cb81d100ca20f459880270052028c158817119f6020caed830101130f14304402b82820872014c51f0732055c63180a31a6600a46018397005632f407e82d51a42019404483d3119a09fa015c7f1014634cc0ab8c6300560a7c69e8ae70052300c14f8d3d0212071c6b387f1003e028c699808f08a2118c5248d54811f1a8404780bb109e24ec15f86cb1a42185c5928d648057071c6b380291806028c699815718c600ac68d81811ad203242289449126e221c9da821f27825592064c0291806055c63180c923de357c085846113f1060616b8d211e66359411887210d8d055e05180650192075c56b815705564aec10e4157814634cc072806501920fc44de876502ae29cc0ca85bd038a0e12093c12f0439020e032838080530394014818115ae020c093812f1379049e093876514e600a40c0812f0262046c03285bd197a34f41c482432ab1060609380a300ca147c0c0876514e616f41c48255048636fc69e41818052147c0418ad70381049e093851f01ca2b5c014808307e1049e014808315ae04bc1fa408380ca545a014cad7005203940328083024e0ec4a0285fb158e29cc2de8388824f00a456b833118aa03946388337195e020c3b28a731942028c63f806507020da456e402b814600aa041c0a304aa093c015c281033500a605180a9024e00a404181c7056e09542aa8181014602a404181c7024e0adc12a802b0052039403280c903a634cc4de876514e616f46a78383038b0da457c4181814602a404181c7024e0adc12a802900ca22bc01580c90052075c0ab8127038100ae05180a90106071c09382b7005600a40328255040e0e22041c0a9024e028c140802907a100ae01481270152028c015828104b20c22015c029024e02a405181c7056e09640158749062100ae05180a9038e049c15b825900520604027802b0072108c041402b814602a40e38127056e08943a9871f03023ccc12c80e500ca39a40158df51bee37bc6f586212c8624dc7738b6729a20ff40e2918b104d00ae0e380a91cd2123481781c7019208e41e4808f0d4200aa11cce6105ae3702015c62100561b2449b89391dce21345b380bb07fa137c9924225814602a40e38127056e096401483108303028c05481c7024e0adc0c08e05047208946fb82e31b5908e60518cc919d60b5c6624225814602a40e38127056e096401483110ea61c7c11282dd1cd50896350846105ba369c3118ee9068106060e380a31bea39cc16e8ce88053060409380a9014600a4140827b0276346a014c1810052049c05480a3038e0adc0928ce905ba39cc9e982d51b99066e0e382b6830300a409380a9014637d40e3828102761162014c1270152028c35b867b04fa049409f9115030200a46bf8cc91bde188c5d284610682213c49d96431bee4f4c6d682251be618bc21186491ae100a609380a301521adc33d827d027e0d4c01484611abd00a60478127014602a435b867b024a00a4427893b0472066ca24423999820b7416a8da727a635d2014c127014602a435b827d06a603ec05d80291a35060609380a301521adc33d813f024a09f41a980fb1cd208e401581812bf202ec0478cc88303028c05486b704fa34cc427893b0336060211cc127014602a435b867b1bd6338416e82d51cc24f4c6e04207a3a21562093c1270b0e00dc0328239040e0b4c2fb93df0a5d0b4e28f8127006e019411c82070c2a3beca3c80a90b0e0ccc0e3961701f60b4c1e784671cd2122409e8584879f023c0e380e50a7a122401580bb1096213c773893b079e158473786690c1d158607286a10e5e3be4738453d811e071c70c8e0d0d4200ac05d8399109e) (q (ReplayFast.packedGroup 6 0x196440d808702b230f20ddca39062629048298a3e833f28e40f98025146a0bf44f484c303760c4c520839d0fb22b540b2886b033d07ce0f98579062606ec51e8a4105fa27a474e8a35073a136c9078a2d146d07ce18f8a3703e60e2218fc2fd146616140dd431385fa27a40dd831f1466206c0438575082e28dc1f38313147a1ae451f8b03147205945fb88c110da05c2189c417146e0c7c51982fd13d2206c0128a35073a0c4c51c458593d2283446c80dd147a23c4012885b073a469a20bc2fd063e28cc4f481f30712009451a929114710e2617e8159010e27a440d8a3d06220bd460e41f385fa021c4f4881b09ea28f418881f282b328cc4f484e102b2009451e431f8aca43ec51e82fd13d228dc26781bb0df6206418f8a3509f60d6e18882f50e32384218fc451037628dc37d82fd073a1c7c4f4881906220bd438c80dd190e4cb466742fd863e17140dd835b141e0bf451e850d21ce49b451f42fd85fa28d418f85c5071228fca12963709ee28e45199187146d0e260dd835b24ee283a1adc31f0b8a06ec3ed9101274a587c51f8a3d146e105c51942fd863e17140128503147a509451f8389141e4e940e6961f146e28cc34b835b05f90e260dd831f0a06509451f87a3004a49d451e431f837629043ec831f004a170c2818a3d0bde07348108a0e863f29040dd8a35063e0e248d68a3914821f64a018af5274a28dc28c85c11dc223dc2964389947229040dd87d9103217340e68a0f27ae100a18fc1bb0a1213dc2868a33146e258c51e41bb90ea06ec1c48a4310fe28f40038a3f06b61a5c5198a3509a6001c51f8a3922f20f34520855b0f021dbc72b831f09ee28da1c4c9e91486001c43f81bb0d2e28fc1ad881b010e16120ddc87f146621d451a8a43000e28fc4c68ed1146e0e243618a4103760e7444141bb931a290c1c486c310fe28cc43a8a351da228dc25e8007147206ec0b2911501cd0e2652180070711220e8378a3890ff21d451a8a4310fe29042e2809d21f653ccb1b86b7147a28dc98989e890ff290c0038a3f20a628e243ace9d1486001c51f802506b61a5c1fa486d86f628c242ec3cd0f021a0a050cf0b0141213e3a68848909b156425184070ced212e03680ba82130ac408483fa90931a0c05d8407040d21163a28921066117863b3817102c61782382cb7d0e121c144ae483b804e2a6a2c3c1350b0d20e609a8194906f082c5f048358f3a2484041435983c2079419b41e78baa4f444148ef5119100260f38009003207840b689bf0f220d62419c7111375104e558841306fe28ea416c6e10601209e16983ce904b2c6413787fd2dd50f3e15883cf020d2056b7580a290275bac1fd47cf92421e72014c0290f9d10f6014843c865f00a419743c780520f1a087c029021d204601489108f4f00a43d3480f80525082406c0292701202e0149556901300a4441401180520042195c0290655201e0148cda8e4f00a439342ff80520bfa32bc0290cad1d660148758900700a46ee4801805254a2353c0290d4d196601486588ffb00a484047f780522eca3fac02925e11fce0148a6080c300a403047ef8052296a3f6c02915f91f8e0148b108dc300a4370422f805208ba15ac02905691f4e01488a68fa300a448146dd80521b723e4c02918210d1e014834681b700a406d47c58052243a3dbc0291f6110ae014842a852300a4148422d805208b23d6c0291b551e8601490ac806300a4018428f80520a3a162c02905891e7e0148eb48f3b00a464a479980524f1a3cbc02913b91e2e01494748f1300a45ad42b980520ae23c3c029242516060148580857b00a415e4785805251423c0c029293d1df60148af08ed300a4603476580524e223a9c02927051b6e01486da8e8f00a4934474380525a9239fc02918e51cce0148d6e8e0300a45ab46d780522c32365c02916151b260148c928d8f00a45d146ad80522042352c02919191a860148c8e8d2700a466a4683805238ca340c029184519ee0148dd88cef00a46ff465380522e72325c029102918ee01488128c5b00a471c46238052381a30bc0291c8118560148c968c1f00a466e460d8052352a304c02916a9180e0148d788bff00a46c742bb80520aea2fdc0291811080601482008bcb00a45d045e1805234122edc02919f916f60148af28b6300a45d6458780522d1a159c029056516160148c268ac300a47014559805238022aac029192114f60148c5a8a5f00a4612451f8052330a280c0291a3d13760148d34894700a460d44898052336223ac029197d119e0148cd288c700a4623445f8052378222cc0291bad111e0148dda884f00a466344238052305a1fdc02919310fd60148e4287e300a466f43cf850609fa1e4c921066d0f16014898310da42021ccc67f0cca0e5e0138a8c8707009c553400f8052003c36f966486a71114ac3434180523512191c02906450cde0e8800e866700a49b442438486247a182c0291c55003e01486eb051e0ccc01282bb101e0c1474e800f2092059c06384510052080438c87f102a60b7419b8d0904fe512449b8887084e47aa19bc0291b4a1c846d188a508e90cce01486eb0576031cb67433180525a9a16ec0291c91054e0148de4801f00a437582bb001e57ac0b7400f80521bac15d800f02a60c14407415382a6003c375809d0bb22ccc01486eb004a) (ReplayFast.packedGroup 6 0x1ce3ee87f92b361adc0638161070d019e0058007008e000402b8ac30b821f740c383b52e1e25bc96f87f92b362a7c35b88e506e602dc5c39113091a0c3411f82af2bd6072c03591e90a5d015e0038053a0a60002023c00b000e002405b80251da23f3402380ad00a6414c55540538fba0094056805320a62a7a029c5b1097a3b841e6820711ee124c28694b51405011e0058ed1004a002405b8aa1155a0f9c25e8ab72a96059494891a301ce08fc03781ba80632854005c00b02b200c405b83c103e5002e0058009008e0e7c029830304c20c1c321823f0fba0c0c175838f016222ec44a828d05121adc0f4810280a7014c02383f1037a0652029c03105620b1416882c902a60b745db8188808f00c415f830480632cc41bc87bd076a061c48381590f7a0ed40c3804700620884043951906ee1d0c08d812f039100c602381a10062511c32795e30db500c6023815900621ef41da8187045a014c9c28369234a019c4044047966200c40f181a1008e015ca238d250c9e18c4309405782b202dca0894a0808f0cf41a54031816e068433f866b02b20de4598400b852a002c02b804700e5002e00580310622008409d87fb07824f740c440318012190c14a80b7008e095401886c1060208fc0eb94a280e700c435b83d3052a015c039802114aa093c090407380ee0a52018c0c10012190c14a803100ae01cc03bc3990042096c1fa407386fa166415f83170fba170445f838c80af056417982b0806309fc005853100ae0aa40188311004204fc09d869d01820a5424b832f070210a434783b501a220ea018c30104aa08fc0eb803080af09844908152808f08e414a837f073200841fa807700e617f2009c6b70d7e0584063883a80170a5400580e9047e035c00486430fba02dc00986b70b821fe44b788591cf5004e13f8295001603a411f82f50cde02dc00981d700d6183426e8341038a1c8414f81c68027002c25480e9002319bc103400b81ae002432187dd052a02dc34783830dfe1a1447488e7209a3e3449f83ed01e2170443b95990ff220ec35b819f01c20c0406387d30572014412f86b120660afc1c74009882e011c0058009052a08fc17a801110760a3c0d48c6b28e1004633784510f02145c0088e5a8017105c3e0800b008e1f9405b82950cca004c3fe86eb035209846f940138f023974008c0272649002e3f2874729ed00263f28f47082e011c33f8009052a1ec452a8f570df2064402b80e90e1e1c444928797001617b418a801105460a641a1801306fe03041ba81630111004e3f28f4702b21eec1e082f31b6d00463f280470cfe295420b86f90322015c38780090e221e5c14a80e900161ec449285ed0f3e20ec2148f4700221c6ca148bb700260c941bf81592a320882008c0e9017a004405480c3136e070c9618137267633941618dee8023011c20b82950fca3d1c05b82b3060205643dd83c100220612005c7e514aa1c3c38889250f6e1e5c56882912cae0bbc130846f0c6e3754005833283230644147405787060a5405b87811076143c5f7857f1561011e2ad809d0c66105c00385c51f561f942ea81b7039a4e9412189e52abe3d7c48f86d5236a15242a685510c0e14e438b8d530f36195422785ab033206fc02386e9070d011e6a98057018607f41a88046836f001c056855b013a18cc20b85c51d121f9405b823f0a2a079c0db828f0da606a419b8c6b1192160c8b8879b078a19543ce937318160b9a0dbc2af0b8a1f942ea80b70a2247e42f785490a9e40dc8b881b70b5601ac2278645187914561ac92911341079e2ad809d0c6617147d587e50a2a31ac49085831316247c8cb81b703cd160e3c68583066e4aec3ce4515800e156c04e8633005a262c3c68384882f02dc20b9101013a1adc2ad876f0fca16cc02480070f0a24a40569417134208c220bc027082d109688a875a882f1e143c093250d050e7603584e10cca0bd439e8943149602b21cbc06b265639ec54f802515850c4e270949480db01b40ac424586020af20f9c06f03124f7405d40bd81d202f42268eb680cf019c002837683430dec2f041918352014419b40b795160c4c54381f3032227dc1cb8a19274a2a240e681a1152617040b2839d152a1f641d482452bae02dc547439d8a320c4c54381f3032227dc1cb8a19274a2a2421d85cb03422a4c0038a9120aa1dd447b43979fae2a2a1c4c1650b82496a189c1a1152606444fb81f30b86140c1898a1915160e241e5839709165a24063439782ca1704222842515110e261898a19063f2b7c8784313832227dc4f281f283432a2c0c889f703e6068454880070fb64d4468b8a18834306847eb8a18834316ec0c889f703e644049d289e5151e2a2454388ad152a2854189855a8323068418f819114320e2453a837b10790e265458191143215ac0d0831f152a3e8c51982fd86fe20f20d0ca9103422a2c8298a9283432a2c2b4831f152a1e8c2dd85cd02ca1f7cb5e906912ee3d8475c88b703420bf4871432b8e320b7218fc191143207cc18f8a931f56156c53a876f02fa4374545431f83e6001c5489053151508c62e2878b0fda36cc1184191951603642dd819086271dbc86d8a7485fb2a1c05483cb065507ce1cb9195143106ee1838158833f1454103415982b203c45079261147505660f982fd13d2067c51b84f50376))))) (q (q (q (ReplayFast.packedGroup 6 0x7d43cd40bd83ea056203cc5c32c6d01ce0398a0300f22aac05e813d144a19fc284850d0a06002c5618a9f12822b2a09ec0791556037c05e84bb00e6280c09e86ff158614342858505157a02dc54f85b50ada5604846413d80f22aac06f80bd097601cc5018111157a14342818ac309422a7a088c5b526a6230c29b854324fe177205ec079155604445658ba7017a19fc0908a24817b01e40888ba7017a2aac0398a030b8a04f451281cd2202587c56187190cbe02da09ec07902222e9c5658aab0243037c13b8ca313ae162c43e85410725044605e8079155601cc50187e5022217148fc85ef2c6e153c0e680b700ce28941f38ac3098e53d208bc14706be1d0a05ec0bd02222b2403c8aab00e6280c55a812115961f6413b8a25039a27942f78117153d04860888073140628542c6411780f22aac89c87dd15960d545cf40bd80e6280c0888117144a0734257807314062b245408111022e28940e68ab5153e4ba405e411795922a041c48ab4822301e45558abd0cfe313451240bd80f22aac05b87291586019ca6b8aca80f301cc50180bd09ee01e410340c789ee170c222958b2032153425980d7023a4754245923310f102f655e8079018e256451240a180fa0e1a03cc0c7144a01e405b8ab5074e44344348879080e048203cc0c7144a02845618079157a135c54f80bd1d490116022812329f501e62bc80c7144a01cc5018ab500f253cc2e194fb00c6069203cc4bb156a15e40638a2501422b0c1f78073140601e48a6842f0cba0f2c1eb8a9f02f605942b590f112ca23dc47e84611db225148ea81af059a499a022c57907de01e42178045007e0f5c1ec914d28ce164c2e291991e064eac41682bc818f01cc50193a50cfd02860508abd1da22b2c1d990fb15921f640128a9f0b9e100c55a40a181422c8c05ec0d713dd028685d8aca80e701cc55e867f144a02f405084e309b2137c5618a9f016e491456596bf1db2245c73e8ab4814301cc33f8a25157a028405e80730cfe03ec0e980c7153e139c6af40c780e619fc5128abd01b22f1a05ec0730cfe289406c80fb03a62af455580f5099a30fc65c86ff158602f427e8a9f213a0e5416781b0817b01cc33f8a25157a028652e80b680e703ec0398ac32d3e031c05e8aab01ba1bfc4498a9f02222b2c38c851310a224fc08b811520061cec03180a90cba1adc0508a0d016d02862e1857909f610d46719067014104460398ac3017a2aac4498a9f0222289474e800a82433ae4878411180e62b0c05e8aab11262a7c74e80d18c4a02da05ec0fb01a2073c06380bd1d3a038627480fb016e0fe4ae440bd80e62b0c0708acb01f65a7c54f80b3017a02dc2008f9310a102f654f80b3018e03ec27780bc81e313bc74f8ea108961c543248d5081c3031c07d80d100163a7454f80b31d4e002c74e83ef09de15e4b1f81bd03722c3c64e8f8b0f7a0e8454040c780e62b0c26d84e1153e022674e80b680e7034407d8025153e02cc0398a25018e55148048ac880e7009454f80b30b7e03ec0908089155610ec070800b21f601cc56440e1811203845554089822203c45408ed1159604840128a9f0166176407d857921f62b243768ffd0f660224536897702b20c0c46f868b253e07d403d8347132e502a090c0f1150203440128a9f016603ec25d84c303b22aac7688acb075e0fbc2bc80251d4e06f4b1f86a4822300943ca8a9e8207037488f85ae81e3039c0128a9f016603ec0708aab09ea03c40ec80bc81e3034407380e11556009454f80b301f6039c1f7857909ea009475381bd2c7e0d5465040e7801640fc2ca8f4681c3009454f84c301ba12540598acb174e2fe4b0282f110a223740ac839702225b0c05b806307964622068c0e101a22aaa070c0fb01c22a7c012913d09d22b0c05b83f909c2406a070c0b301c213d455a8453142202da070c0b308a203ec56184db01c215e4a1884ef07de164c62e963f0965038605980b708a2318c55a909725b1034607d80d1153e009489e8ac32d3e235c05b40d1956a16ec4498ac3142202dc03383a517f22b2a063c025153e16fc27a8507155602dc0188ab4817b32a455a803b18c1022656486c513a901de0108195027a081a039d2a302ee03fa033c00b00ce073c7688025000e002c05b80ad00e6286c03b8a1c80e70094003807300ee2a7c4d090e10ece1b0c0c9407782ca0f3425e856712ca039c05c911480e73b44012922b152d019e7688025000e002c05b806720a2543c28680ad0a9e17bc2ca882910561be41cf807300ee580c5564077804a001c03b83a3153d01dea87854f0a1a17bc2ca88290df20594b6b4073944a286c50e910f0a51019e7688025000e002c05b8067130e289450d8d01143a287c118906f144d019e0248ed1004a02dc0338a97154a02cc1e684531aaa54cc6314067816e3b6c0244031816646c41e688dd29dd002e0048057016e019c550800b150600c411f9291156d002e05b80470012015c56280671542002c0038ac929d625544af88e710ce4b7411f93a522522ab2033c00b00ae2794005800700122b2405b8047158a0d5c11f806b09c23d0c54188e5187a0de40434057808e002c00380b70b82000428c85671ac2015c5618a6d02ca019c5408991047e4e945558f650b96170c281807312ce25bc3ba887311fe10e40d3924b21e1) (q (ReplayFast.packedGroup 6 0x943aa8fb91091021606784f5010a164c25a835d010a164c69380b70b8a16b49d280cf1da200945bc807307463d4c50d8a29143e3aa488794b50f463e0c90e896d0cba473c4b84085819e13d4030801b010a1bcc2124085896212d42a685eb0252047415e40618036033c15d84f5004a018484b803f07de205a036c81b00910186a7380b70036033c10080bb00b64454181806d0091016e00d80cf0301006e00d84f5004a292403080b7010a016c04f83030092212c0ac409f86120934014401b80b60124042801b09ea033c0538ddf0571016e27a80850036033c02d8f2f0571016e02d8593010a018405b8025149213d405e8129013e12d205ec08500c202dc0128a4909ea05dc04fc7490051021602d859309ea027c25983f70109027e0278085806e018406784f5010a094c125875e80c3006c012805b1492164c06784f507de15e48ee8d27085a1d240f3401b804a016c5248593003647749d694e68037009427a805b0b26171476880b700c24eb425a86f9013e4e940978b7900e60e8c00d409f89ea009403080cf2dd61e3c150814c80c302dc02d8025007a17142d68ed10bb203349d28061178604745bc80730746286c5148a27143e0f343d18779243a2ccc33580bc80c3033402d8025271e164c27a84b30a9a018404f911480c313d402d8593096a12cc2af854d0e0e4e949d485950b22033c76885d10ebe0ef49ea806103d659b43b341eb83c218c40f58612819b009401e84f500925bac06682a1012a0bfa0f5c65103ea3c520f4d3a528620e8c05b801b943628a4513801b143d03be7d291ec81ab00a405b405b80b613d401280ef207e02dc77880d505421d8c098802881ab0094077903f1de202dc017805b09ea033c76885d103d2035440685ef03d60c24125802883d74e9409d83bd27aa0fca0f4c02501de40fc778805b09ea445418180b7010e00a2077c05b09ea033c3af405b89ea439c012903f00b603bc22681e9009207ac129824d0466029a0f5c6310d2a3c3c32684b683d3016c012903f1de202dc31884f521ce3b449d28dc30d2a0c1c1298147271e0ef49ea884d08b20b0c23340ef89ea432c259405b89ea033c02d87490bde03bc08e81e7a61e0ae2077c4f500b617bc0128749019e073c075930f04660ae202dc4f50bde07a40f3903f09ea439c2e8805b01de06d43598631275212c434a85530ee207d20f4c1e903ce40fc27a80cf057209342f7832718a602ea0f4c1e7004a00f49a241e789ea033c3ad81290bdd076625185fb04ea108a067c0cf03ce1d0427a81d883cf033c12d84f5019e1d0436c817702465b8c04341d9adc602dc01295011091033e27a8025019e515c05b9501005105de2f885ef0a9a568a095c91304ba0562071c11b025e04aa067c177019e00cc27a802507fe1d8c09785f101a61534071417789ea00940bb81d907fe49440f38645010e0c0c3ae871b0e85079e0ec83ff004a13d49288177286e00dc02491e90855076627a802503ce07640f09437006e1d74351870b0dde07a422b41d983ce00940f587450d4607643a141eb89ea07aa0f3c4f50c6e079c0f5c6d90eba4eec19941e78c6e079a0dbc1b7145105de27a81770c6e0ffc0f386d9024a1d720f3c74505a505de27a86b702ee0784a1b80370eba1a8c385861303d213d43ae870b0df24e940f341e983c211b43fb87e70b8a26ec35641e783c2184c27a80631da2072487385950ca20ec20ecc1d308ad05de0129251016e4e94b1e80630d6e3b440bb8123027607dc6e182b50e861be435181d308ae07243d7857b0faa25743b3851b20ea286c7868a1e83a7248423641c9815a01cc0e48a290376289a0e4c1b7038f0ecc43441bb8f461de42dc87d9283a47fa0bbc4f502ed06de56681af82f646120bbc177016d033e27a80cf023604bc2f882c70bdd033e01292512d99032627a80250ebe1d54064863f24a2033c15d81312dd60c0c3c740cf8196060418180868197445418395190ded0326012901700724214753804f28a9025e04b86cf090a007ca82879c812f007c041801f012e080423d87cb0eb5025e23d801f056e1d6a00fc01f019e00fc04b80cb01921bd2065c0cf007e032c41c81b6819f032c00f859d0b46165c0e340cb890a1b3c3a2950501961bd411a83308197541419940c9860e032a00fc01f0192094400f8479035e0324777868b019e08d442240cf8eba52243ce401f83762ca400f80c908ee033c29f81c781aa023a00fc0c9037618f40d7871f010608d41268b3507f6062405d83f504fe081c00f810b0c0906ee06480a2835f032437a81af0a0a11e418482bc835f06bc37a80c902b206ec29f81bf8146089423841bb8ece07ac08341af8dea032419980c912423c2a064c483090a06bc0dd90ff037e1bd40e381350dce03220e3c6e7040106fe24281bb090643fc0d783070dce07020ddc485004a06ec20e834c8377121401f87d1090a00fc0dbc42102ad06be24281af0302033e0678eee835f121423984830b5614fc594833f0b0e14fc594833f007e1c04210877c835315f434394a8834f1a7c2f041a5878e1d4a0a1c6870afa1e4440785e72122050a0cfc97d275d06660138ac08327210457b4191886202da0c2c5930b4a18ea0bbcd651abe10146aa41618f7a061c7c541539d3a038605b84e101c101160228ea6827b) (ReplayFast.packedGroup 6 0x26604a80970212064c05b850b0436209a04ac0970212053c04c82ff012a2e041694099812e1db40844097812e053c17682b0812f09fc0848099012e07f4052843d03920314b2e809903fa212405b41c9812e02940fe80b7013209fc08481c904423bc4398884c83fb025c04c81fd04fd088613f85590fe609e49c7844683fb008474e857923f226a204bc099021207f404b8849104e02dc10dc0d5258e2baa0e4c0b702121d643f981c90816086c1174099813214140fec109031b209c9c781c08133026413f80a5031a042409b87cb043902660848137044207f4069809917360802110c109007a03920e4c75904fe072442642038cf6101c22341098212020a0a3c5c5004104263ce8109028e14720e2c5bd0ca610243634147828e0424010850327220ce20a3c2030212051c28581c5016e209c7788192828f051c535875c841b58dc01042038c561aa40848b41028e1d34b2b81fd8a0600820fbc2070e560b72084c14f02122f9a0f6c5c70dce192a0e2c4790e9a06be27e87f5016d06360c686230e5e185a0c0d2a50389008e0838023016e0fd405d840b040d041e1fa80bb04560622011c3fd01aa1c7c0c080fb222a0c1c37a83f5020e02ec01181888303000c184814f07ea02ec0c4820702160fec15081af020e091c13f400381aa0c0c00f814f03da0aac3d0818100060014079801b03ad06065249571030107ce1b5957083db053c05d8207020a0fc20f5c3fd0fea007c77840238c3a008c25241e98912102434941e7add60fec058814e83bb07740c441e5825206520eec74905ba0b8c1f881952b9a0b8418241cb8746286a0e4c7f30506101c2ff41b7a152288a0d7c3090551064e42787f4831b1c94390856081ab10c406a4045ac6e142474e8579003601120c5c0fb039d015608d8203148a01520bbc86106ee099cb05414f8472053c0038073041a08dc0a7414d83ea097208dc31903da2a6a077c06b13f1033e05280cf020203bc3218a27157e276476140ef814a033c08087bd1f561e148b980ef154a2a9c08d885d016d040600d806721f62ab2067c0a5029a033c87d8066819f1ef4052814d22e21be47d5878502ee04045108987143e15bca3f89d11232033c05b4101814a05343c28fab0fca05dc3de80df031604044d98ab123aa033c43c418b892a0dc418e41779436040454d414d829a2854321414d944e0e9c51387c11a2e02b2077c7bd014a03bc54b9173154103be05280250f0a03bc55f411b8b6a02942b789a5155a2a948e280cf8a163d8475c952f2136445433e80cf0ecd043647384bf01be4beca8589f1093103be07781018bb2057a077c0a50f0a289ca8e89191d72415450f40e38d0e2df43d8857d1e561c143c9818b0c021982067c46d03261d6a066d0c702be0e7c8ac8072819702742ad8633206e0a5c8cb40c9800e2b0c057c0af156502960b380a5000e2b0c559827d015f414c56240a595763f245594051a3be01449f38187076a3acc0e5930f025204743a1409f9402135454e405584063a94337404998960124080810d19a101266b98ce4801b006c286800d0a9a01542f8813b014a012404f88a30836005a052c50d0036001ca19875d0e4619c204fc50d001a15342f485950be201542ae806303ca006c02488a3286601f4415838706ce2c7c22e8fe30ede02b42968901107e05940c6400d8a1a003404f826f02621d6a04fc00d013e14348d692e9014a1d6c3aa8307222a5464a2381dc814b4ba482880250d5202940cb8259060e5462052c6a90a1a0a4cb058148813f0034286813b013e1c8c3ad875d0d521a24a8c8270813f0034024405b8242289a024c1cd0276143403181e50eb61d7435b86a90cba18ac024846d00b60a9c4e682712a322624ab0405b80e6006c05681c900b61de49f2405b804a006c039809f015a07242b481b70b6e417c9f240498a1a1d6c354802503a60962006c049039a016c1f4850d00b601240e6813b25ea003204fca99143606bc550400d8e121abc00d8025014a0794138800d013e273430988c9076e177c2f1836f00c1027e1ff80af0cfa5bbc15e405b80921abc00d871d04e2541400286490bee073409d86f90a1a018c01290c51e121adc236805b0bc6088ca8c9511039101862e88ae480b7439c0e440498a1a4bd497480cb261e052200dc02509ea3b44067801b00c2027c024805b222a0af408d80e3025e1be45bc92af00e60324259859303d1032603993a507de02dc7a983a3143628a450f910f01de412a05ec57907de58fc421409f813e02dc07d80610036033c01280bd2c8e4bf415e80c90e925b8a064c0cf00360094030809f016e15e41f784f5085a494431c80c8817b027c05b80fb00c2006c067802500f6060405e409f87fa03ec03080870036033c012809f2d9a0c0c15e40bd86060d1a04fc01b019e1d8c0514085815a01cc053833500bf0b6c02f4061813e0214030801b019e13d401280bd29921d240669115060601b405d40cd816e1b843cc9117000a102c20283dd0d0102f604280cf00361c1c36d409f810a006c06784f5004a0fbc2bc94e7288a2d7401f82bc810b018404280b709e2582c83e408580c2027c05e84f521ce021405680730092033c7688025014e1e8c19a82db0ef212ac89240bd819e18ec35881f6814f4a44551409f8b26349c05b84f5019e))) (q (ReplayFast.packedGroup 6 0xecc9f096bf10e2059c0a7803d1c1501e67d08ed9003a2b340138a27073e20840d886f927ca0b4406b80d927c2053c0b3803d2982494c27c80b71542134470a401d803a190c5139261157d01160678072803b011400e8aa10016289caa5831f156d0076022800b144e00740a7817b00ce2b1405b8ab7018e218c5564045803a053c03c80b9003a053c2848579000e01cc5508045274a28545568a83156e172c26086ff0f4a05f42bb85190142034c07e83cb07ca43c49778eb90cba255c87940459542001c00e814f144e011405c40eba21a21e475c88691eba43c2022d2e9008a128455640b9803a053c28489c5014a00f401296071542289c55b8fc31a2e02e41cf867d1399007600e8a2701d604140838ac503162842083c893099e1bfc55094410b8613ec428893f054a1042082c0eb003a289c0808ac512ea3a7455040eb803a289c05b806703662b1200ec1051506039c562800b020e2a84472801d1d4a2ab4267946e803b002c0838aa1020a2a0c2bc88b111ca170c4e2835701ce2b140c387bd076a03ec2ea8177036a007455684cf0bca4b143e2401d8f7a0ed40bb857902c2562407580ed0a4a148c5c1870f0c32007413083110be9041e0828a8301ce2b14005857909b6224c556816109de1792082c17d00163a745508bcb156d03f62e592150a8d034e218842f0cba0f945e440bb91b202da023c0470e1a08140f840818aea2224871404f809e00dc74e808080bb158c7c58c5880473bc41ef922500b900562b591628007069c00180230f2202ec01e80d30146225c00a40d3971220940ab40bb904e2e24041400380461e4423680030176209c3b5879c817700f411c400380461e440b686cd13b611b406982d30ea200f418483d10005008e0cd846d0dbe03f4b7580fd033611b405d83090ea21d3c12a823d004502ee07e819b08da209c3ce82b50ed60dfc0a180ba81fb066c236803d104e034c3ce81d30335034e95d837f26e502ee0438309029e05640eb8c5305ed02d61788bf88133093c9b94097807a1784382872281271784071800a811f2ba405b40718d121d7202ec5f90db5013605283a3077d012e2208190807b4454002813b0329001601e804b000a013406a813918d606bcb75404d807a0134184824103ba31aa026c04b107200f2025c01500e2025c23a80990c06491c00a8005012e013402580d50c561824380808f00ba00f2026c097002a026402680bb00e211d407e814f012600f204bc097013324840254097811e00f4083804d017601c400a87a701fa053c13d80050cf618a45f1803d05021d4c049c1412de501c6025803d27760134047801518d604a4b79404d807a0134231808f18d604a429e404d811e00f402680fb18d5013601e814f012e02ec00286a10096023c01e80d50aaa101c05b862b01ae1b2c36b830b00ba1a3439f861105c61852025c08f0176001400a8be3007a09fc049809901aa445c8d48407119e211c05a804d020a201c025810700e10136799830b18d61cfc10f80fb009a01c205ac27f2352233c4238407050e042c05a88071e660c2c399821f2a7102d631081070501026600a808f007a02646354097828214f2049c6a1050e17fa047c01501460014049803c802b001401e808f002a024e3a8874f01a900561fd803d0176005404780970126001401e80d5016a034c09681e8816b18dc05b8c6b025a13fc28f940f16a2109c16b860e812f02ec0478637002a001401e80fd029e025c08480d5028202d405b84ff16a2140417182d508bd02d601e814f000a02d406a4109811e024c01e40979242023e04b808f0041041e10f830a811f025c002808f01aa00f408380b70a1231aa083c097011e00f4635800501aa00f405ac1410301025e002808f01aa00f43a5827f002a02ec08381eb0d060fd41fd818905ba02d4336408f811e005401e8631049a0c24a6a818905ba0b8c0f283f0802b00f411a8eed06120054015803d000a2bbc06a4015807a08d4002830b15de1d4406a4005812e00f400a8309000a09240514105820a042c2314097802a00f404b801f18d5025eb758015800a00f404b801f060e1bd4084803f002a055a084c03d012e0c1c37a80050145025e002803d014a025c01f8139026a008421981090c5e510c23990f8821309fc2c094c910021cb44014097800a028c002827f012e26a404dc0211d3a3bba04cc14111c1025e2538020800b025c1f1863501323bbc1f083db000a11e40cb80b7007a1d4c19b8657081630146b8860a8133025c04c847909ca051c10680d28133025c04d84810131034e635803c8137025c272814701334634010409787c600f400f81f314920cca01ec109012e0f8c04c803d004102560fd8a9b09822a9a01ec099012a025c084803d0136035431580d309ca0eac2438193026f58dc05b40d3807a026404b810901a62d4c137833681a7026ca1280970132051c06a80952c6e531a04dc03d012a02640528097021204dc23f850905d23dcc5a980b700e6531c332826f0ec900f62e88099012a025c08481e1007a18dc0e4813708fe14241748f7316a6595c06980b7028e260c50581c501350726084809726e6026405280d5039219e432480b703ee21320e4c0d50132025c0e485790af6531a0e4c097012a02641c591f909c9064e42681d90f0e080c20382750bfd) (q (ReplayFast.packedGroup 6 0x3e015803d061200c4015803d003e01040078b190051003e00796eb034900ae6358049005e007c015805d101900ae024802f00550126024943700090126017801f066627ac103403b8aae384a017cb19008200a6490863a803f00a4017801f004a31aa00fc02f009202dc014814f0992138426f804115761b7c00f8a59154d00be02480b70052053c0678049016e00a40a784c909aa138404f801b152d00a6014803d009202dc25d80a509a6131c0508a97284a00149d280730276072a014c03d097600bc4a5805b00521bdc032803b0f321c9c0524065897600bc014804900823bbc2468065122900a602d84bb005e012419b809b04960cdc05b8eef0051026e19b86f50c4e035202dc4bb005e252c02d8337049a4e640aa405b80820136373863a805f1b941ac803d009212ec020802f1306013409a811f0bde0d4c347404d805e12ec34c803d079250dc04d402f805e169c01d804909762d2477783c8805f028c1ac84bb00b6174cb749577088a149401789df009a2d2202dc03d0092028c25d868f0a9611246a1805a81470104356405b832e0cda024c049007a0c2c03e80048093012425d8c6b06121b7c00f868b259212342188449180101363ff81be8093079c0209637007a02940208095009204a4a1a86a70309012601e80490616029404a94350b4e16942cf83ef0ba612ec03e91cb028a01cc194804d1e9e10ba024c03d014a0254074830b009a472c03940418b26171c2e2805b09760124020803d014a025405094351fba0fbc0948125009a0c2cb628072808301042e380a31492016c05c80f301fa02dc08284050d420a1433b41058ac20a1436440fd8b8e016c02080b9000a01242c985c501e619cc09184bb286a02543af80a481e701042e380a3000a01249c781268173028c5768004809301042e380a31492016c25d85c5029e5bac06780b701060c2412580488083171c0518a4900b612ec2e28593100a02e40a796eb019e02dc0208309286e012612684308083053c52484bb0f3a4e44024875d1a4e2bb43458041055a0b02024c79d14d60122067c4df09aa2a6a05cc0a30b8e016c2e28593017203cc1278637019e1e7425d851c81e717142e380a30172164c02d8637019e227c3ce40cf897600f437880a5012a466405040b981464dcc12780048147016c2e285c70b2602e405180cf01e604d416940f386660ce49dd803d014a0254075d4350141033eb7582508147016c2e285c70b26028c1e740b9904e016c25d85c50b8e164c05c80cf007a029404a80a1233250d43788bf5024a1da421840cf829e5bac19993bb03bd02e602d85c50b8e164c051c815097600f4052809501424664a1a9467023e1b82050c0b72aea134c54d405b80b602a405080a3040e02e4002813f04960c2205cc05b014202a404140a1840e016c0548005014218dc21f40a186721d4409f8c6a80f304cc002405d826a148202dc3fb0b8e5bac0028133040d00ee09880048063092c002401d803a2b340188abf0c8642ec513403180622b1402d8aa100ba2ab401d80759126053a01dc031003a01745628aad0e32016c55084c1159a1bec01d85091ab604840e68a2680bb00ecb71803b00b600c403c801d00ba3a7c22587150cea354202ec01d0062327caf3803b00b6354406b803100b64eac01d83ef158a174403c801d159a1a3433a865b02b24f0410b8a8300ba50c42c88ab70d22061c51383b301d5017602d8aa100622b1403c801d159a01745138ad9029e04a408e82b880bb1ed42bd85d1037a06e41bd832c80b700ec01880790af6174400e89c50b8613ec257805b144e01d4ac48ea52bce06d40dc846900ba149452283d71f4e31dc8894075962e053c01d84fb0b8600c456280790af600745668aad0df6133c17a80dd0e320d6cb128ce30d1a01d449f80f326362ddc39d405b835600ec27d84af162e073a01dc03b155a016c9d28a27003a2b343ef803120422b1202dc05b003a2b340188f931589016e0188ac5029e0bd400e8acd0dfa02dc270803b155a214449f873b0d6e016c035811880b702a405989ad154100ee05b8031158a007456684c70076053c06e962510a2339a01dc031158a0074566803b12822a8201dc031158a007456686fb00f2372402d403180f20074566801b004a2ab47e68aa1007602dc05c814f0062028451340b9804a2a8405b84bd0a1a081a018c031156d00ee00d8aad00f2007455b803b144e345c82d81d50ede0df41bd81a88077141c55b8025154253a40a780b309860594654803b1a1d02860128aa129d2053c26180b301ba520c47488f111be216cb618089879602248d380b68113398c0bc4079803a2b3403987a300f22afc044816700362ab405089d7144d028600e8acd00f22afc044816700362ab405080251542073455b816518be02dcb0f80b9073e0ebc7d68a82817300745668079157e02240b3802515422adc00d8f23155902860a78079157e00740448167004a2a8400d8aad1f9a2b3455b851902ca419479f886a81130074566871f014219040a78079157e01cc0448aad01722a8426d80b3019e02dc069c5791459033e37e8ba91292031e42c84008173054c0a7408997f222f40448aa08143007438f8079157e01cc56686fd24ee289c0e693a52a9d01e600e8acd00e61e8c01385b5144e4d5c48b80791db2) (ReplayFast.packedGroup 6 0x5640ae94250d1a13ec6a883b9034501ae0a7804d00823a7455188930aca2aba026c17d0ab6001c3b790dd0159010605b800b09c20bd40be8a0d206a217c7d09011157216ec0358ab9155e059477b8b7f01022a8c43283cb0b8613a4222885722a6122a018c015006200241dc83a1081900c600a871f000e014c039402d87721ad2010c0152c7600544f293a5039a002405b800b0ee600840398f73003a00b4334815900620bec5518f25157100c600a85d90dda0dfc532402d803a1dcc0168aaf152e1eac1d784d30d7e095a016c02d127e239c7d0902b20222a8a016c01d098e1cd435f82fb1545008600a93a513ca02dc0058009004219944aa90f280431dcc4738fa120222a8c8158aae802b00840168041002a01cc013800902fa2ac402690dc804300844a48867005a00c40044021805a010400580210df21bfc1c190c9005a20ec0138009156206b40a74065830a12e202dc76f0a5a2ac2010c021005a00244af88670061008601680410016002400a80730f4a1c7c010811b012a03a4a1a8e7f11321dbc0ac807d0f6e0e42010c02d002a01cc01380090042016c02ed17f0335016e38f8b0504fd008600a807300b6199c0ac802d0082002c38f86b70e760bd4010814e80b7005403990f30011015e3b7819a804301f4010404386020532020c009005a066480889791fe600c60be9087029500560168027001200540cc901112f23fe4018895b147500c601682fd002b08e4016802700622a9c37f800b1562005425d84ff1076010403e868d0086358c1f2916f11d23ae4296876f0a75010e21d85bb0796292487888fd11c623bc232846b01521adc1224041805a009c5588165154e1bfc005857d0bae01049f1821529324dec59c4041805a009c1e0805715620594005857d0f6233d40b98380802b00b40138ab102ca16ec004817d001601041e08043002a015e9fb8188802b15f4b56842d00c60f2c00a4043878225440c44041801200b40138ab102fa002c03e8ff7079625a2018c00b0afa1ec4013896b01d213cc1f791cb298212441e093e30d7a010c558816519e900b60048041075a431c02b800900820eb40bf802d0e3e26cc54d8ae12972053c553805b14764cd49a5962300e600c452b87bb1b6e1c3c38889250f6e3484094814101d6371a02dc009008205fc1d68057153652e45538ae1029e057c818807310f6472c7f980b70aea4a5c2098a688063015c54d8041001240c4018887880af002402083ad08a2345c045404d8ede1de400e800f09d90126007828e80832884004817d250a287a019c37f00e500c67c692df003900b6004802d14522884b429010805b00248c983ad218e2b02004c031150a002453e8599005a285c53b93e102e90026018800900821714019804d2c3e285a019c0091d3a053c004804114ee224c2b28a7880630024020800f006217141478a772c6e15940a7889314f100c60208a7d0b32285c0168a77006203340a7403181b23f6a016ca7d0b32285c0198a79001201040078b711d4a053c06b84e30061002602080b70012285c016814f01b21384024803114f90126016814f0092002450b8041001e266414780cb14ee0e7c88d402d8092002450b8041001e266402b828f0ab60274065800714ee00b436a839f00e6191c2508a5f106629e202bc0490012285c02080cd14f901260048a17016e2a14024804d115229f2026ca850766013428184f714ee29e4a5c80df0a8a50ea026c041150a5094039944d24e901260048a17150a0ecc05b8041029e2b643f08df1115229dc0398a7914fa13a4a124009808200242cc8a850dfa01240a782f5009a053c05b805700e603845d48a77129202cc0634057a84a13a453d929114ed013617a8a85016e0a2c53c4049808200245428599016e1f6c9d2807314f251349994041803a01242cc8041039a4e9453c8057009a4b8453b40578092166402093a514f2073400e913d10ee29da026c0b700ae258c5424041809200740a7804d00e6010402d8a7709b6017405b80570cca2a14a26886e80bb16640a78a770166034a02dc01d009a01cc0a7804900b602dc02b839d0dfa2a1202dce9d0b31010600e804d00e6053c024859914f222f498b8041016d01360248599000e2a141d4814f003a01242cc8007150a1bf43ec82f5103e25ec4768857128a46cc53b804d177a29e2026c5c305ea430420884fb016d01260268b99142e0074886888112fe3fac54280070091013600e80731732285c88688791d72415453d4049a18e29f2020ce9d14ed00e675c9055015900c67d783b3150a06ac018403389961bfc06f811080630e7c0b49036805f1dcc0b3402b8072202a014c8910575007e0eb8d5e801f003c00f8041005600ba00fc01f04de00140148099066d00be0078834805718ec3f48273038100a6b758029005604bc002402b803e003c041802b001e0702015c041005602fc026402b801e0632014c02b043a00ac014802f001e4e3c072402f8062003c0158029005e0f3c05f834f03d900c6015821c805f00a400780c5005602fc018802f03d900c6014802b001e010410083451652192c03c818e805f2c04072402b805200bc05f8197005e00a405f800516f600ac19b9373138e1a749708810805f00a40028033053a0742015c359176100a60078673001e2484b76401f8f9e)))) (q (q (ReplayFast.packedGroup 6 0x1adc37c805900ce2a8c0dd80730af60dec45086d100bb103c38e4059804a00c40a78a990ad62684019801d001258ec50d80df23aa358443c87671d720dec02c404b804a00c40a78a99134200cc00e865d009658ec50d80df23aa21e43438eb900b34154039404b804a2a644d08033003a002405b80671546017c039837d29d2056450d806f038d00e6286803d0eb643142ca86ab2c6e019c38e4033807a1434007846d0b66005c0cd875b0fce11f2018c025092a002407d80331546012c01c801d21f600c405b88f101de2db4264885b139e01cc026c37d02b100e6012849500662a8c004804d00e6385c01c8976809b00941be815906f601a454c89350ecd012e012849500662a8c07d8a1b01f202dc0e78a10806703ec012800900ce40fc3de80e721f6141c2ca80f51436007480480ff0152540c215402d80160662011c0b3020500363eb87d9003a003c2d94009801200b4006816714fe008c026801c8047059c003954700e50036006802d0046002c00390fb00660072021c0dd098602cc654932d19c9008e016801b004a002400680230096053c0218027150a2a8c0ed8aaf0b7e02cc06e843b00ba0564181807100e60d2405b90fb003a01645994071887601c447488f111be216c04488ee80e3127c8d786f9016e141c038405d8fd6214442a88e71fe612742998d2a80b32ae41bf905300e5012e052910100960072021c02d001a0024007801d0086012c0524043801e010c06481668087053c0588025102500b6011800d004e00242cc829512d606640be802d003a010c5a580728087024c1bf85e0805b003c236819b26fe2ac2011c00d0012173440c8167004601642cc896b070605f43d583af00ba053c0748043003a003c001846d00e615dc01689791042207437c858912e224c432e829a805b002440c8167001e11b427c80e9007a3fe44ad8159021e00b2021c00d00b201740a780091032059c01e8599075e1eac0be80270dda1f6452787b30ece25dc4bc81591f1a24347f98ff900d60dfc039831b0aee39fc879836104161dbc32e8315008644b4048406b8b824b343fc883b0d6e07e41e7405d801a01642cc83af004e03ec0eb805d0b821f6452789771f1a01ac05880050ff214f43bb821280d71ecc0ac800910321bb43b3837f0ece1ecc0ac81f5075e293c4bc8ff3121a01cc18d92dd257243cc1088d1a80bb016407d81d7001a16641d787ab02fa009c4da89b1001220640b3801d001e000c236807304d615dc42f883f1f46411c7d0896102b21d5c1b088210f8e43cc1818761059624cc69c40598046002440c8167001a009400d8a79152e0ebc02c801d220243ec0a783b9045202cc61996cd1941016601180091032059c00d8a79075e003401386ed149e1ecc3b3897902b23fcc1bf815c809753a4019cc4500e5008e004881902ce0034013802314fa009453b804b003a1bb43ec87670066053ca748073015a015e1138e16806702d40f7803302b1012e0128a77001e44042d9814f0fae0ea43c140238e06002440c8167001a1eac1d7882112f225ec48688ed00460074007846d0062000c02e80728063440487d80bb029d008e0068819004e1bb43b383af0e061eac41089791ff2256c0ac837f00e6208c056400d8012003401180070af6059c012801b21be171400e8031142e28a40468a1b143a287c1d087ab0fb21ecc81e93010a3215ac9008159016e1aec0a7403180622a1453c80418e060482018c3ad1f32580c55c4023801a0024011801d001200c455d89b314fa28847cc8f9120622b043b3887b06fe3fcc51d80e30d3602da018c01d0012401448d8ff30062053c05280411732431a020c5710b82285c4c38f551a6228a43b3841f06fe025c50e808f02b100c6802891b1fe6172450b8d311a5a1d9c1bf81588047000c052400d80e6008c006815f029e0364018807302be053c06c817f2062588443d8ff304d50036011800d001e01cc0048a171446288423680571eb1008e006800f00e600242e28023142e288c23687ed03360db45144023801a171400780730012008c53f85b30fda05ec3eb8885289a3a445424023801a003c039800920620eb443d8ff920fe0564187802188da16cc02c819b0fce1b7409e400d80e6002400e9547001a073c010801b01ea4b3c65e4021801a053c01080d9004600c64f78a7c804700340a7802101b2007403987a502fe0eb4818962310f221ec0ac8f61121a3fe42bb8cb31d2e44d487983650ece018c18181f50cba082c095402180e6285c510910f1eb1003600e85c100e60024052800d02be1dec50b8a210ae205f47fa87670f4a40147ac815b122e246c3b79047121a3fcc87991cd0cba018c0028091062a41ec1b1883702b1003600e8073001a00568298a1e801b0074039800d02b2588c8298a7a801b01cc1d18009014a176400e8015016e019c2b9944d0dda1d9c006865d004225543e18779015900860398ed91f4240c4a618a84801b0024052801500ce0eec00d850d007a0034010800503ea00c408b8025007a030c0114031809602b41d68534804300f4a088020801b00c40028123001a1eb2018c03d03ea2f84010c12f001a1d0a00ac68b00fa149c002843717c20e12004c009076e00245cc840d0029002600a8031003a00840a780090e3e0104026806b202225e47f98ff912b6) (q (ReplayFast.packedGroup 6 0x3a413681990df217cc4bd894512ee00440078b711536061c00980730f6a124405b84290099004e75c8199004e1f7c0078b711536173400986b7002a3f7417c8ab0802b02dc21495a88027009c02d819a802300240068027154e005c0088013033201cc00e82950dfa47b43ec801512ed004e0c3800b076a1cdc46581d6802300340138aa7001200441bd87b5030e20f400583b507a620c42be8f8b095200ea008c009001a009c553818700260304376800b076a232c0084013802e009c010801100264cd41584013804e005c14a801d0b82003455391cb005a253c47d8013134d0046010802700121ed400b8295001a2a9c0c3814f00220bd42be96688043009c00487b5002e0a544b5800d154e061c010802300220fbc2be8f8b2d8a14942f2807b00a9008e0068027154e472c180894f0059008600487b5002e0a540068027154e061c0ac831101d2124405b800b005a19a437e83f51c5e0b7200bc00d004e2a9c00480470dda1d9c1bd801d001a009c5538009008e06643ec8073002e12ec27c84eb029e2a6c059802110a625dc8ec91ed05ca0b3c08a4021adee007200bc00d004e2a9c004804700e600740cc87d90b9a1c7c2e0801712ee41347c6826d28c63c446668bd704ca081c2d888db0c3e098c22a844321dd005e3ec804704da476200acf8d004e005c558400d801a005411c401780e6086400e4015802a029400b84cb001a01da00bc015014a1bfc24a832b002e008c00e8fab0011005e0068017004201ca011c01700e6003400a80a50dfe1254004887706562a6c028802182be288200bc015014a1bfc24a832b002a005c00485d7092a002c2be8038802f00344084015801a00540108009034201cc00b833a804300340138810802f1c7c3f880030089005600b8027002a49845144015802e16d400a80b7001a4e8448b8fa111ce13141f3803d092a1c0c79b849b22de037c2c58021033e14140184017801a2b04011800d158200f400b8a9b006607e400e87e30fb201ac1cd8966802f00345608015145602da00ac00d002a007400b802f00662a6c006826d0fbe2e7c5584033801e1f8c0fc8022805f003400a801d000601cc00b87a30a1600f401785b50e06125425f9395148e00c616682d905be38446e893c31b6100be013804b001e036a00bc00d000601cc0078199158228a42da856f2ba6245c48c810d01b62a8a00ac00d002a005a011c0411441005e5588ab9004e3ddc50f4015802a005c2b587d9001214ac1bd8766804320ec50d40178e0600f403985690ef21e8c70b81bb12f21adc48688d12a2500560068199158228a44e98e7c801b005c01980b7001a008c0a7400d802e00cc05b84bd07ce00c40108015005e0074039843b0a1a00f402180d701be00340e68149015241bc056400d892a28a4046800d0f4647f2021c017097a00c40108015003a01cc84687a911d23ae4a5a8ab88067005c0188021002a00bc2838451092a00cc021814e8067005c0188021002a00bc508801d00e6073405687790066003402b4033a0b628a2017c01d00e612540b3802f0e3213048a593171cd602dc284814e802b008400e803100e6005c0048015142a053c98b80328073061c3de91df1e8e16542d085a9258900ce07380ae802b008400e803100e6005c00a80b700ce452c0524015802e00540a784c3092a03d4967802108a233942838033036e4c4c511403399da005a00ac021003a00c40398017087616fc00480332c6e00542ca819d299e06c437c87dd041100ce010801d006201cc06f8014804300c40398017092a00242e2802102b200cc04e8fab00b21adc37f84c105e6199c39c893f11ce50b48158137259d00ce00780170b7e1254019804921f611b42d993d5077a02dc3eb803907ce053c96780f5163a123a024c033004205640188073002e12540b3802f09820bcc333873d0f9a250c06f890d14521e8c44c4033804205642e2803100e6005c24a803302ce00bc26082f30cce1cf43e6893f01ba239c0a7902b2c3e02da019c02102b2005c87d9101029e037405982f100650086007803100920164010816680b3171400787ed014901262e28031002e002438f86ff009202747d586b700020fac33180b68093005c37f871f0b8a00c4039804900b202dc1f3902b0cca23ac46a87130001016600b8075002e587c2508a288093250400b4031801200c400b80490982016428480b70dfe40ac473893f009b0fb40264059800e012437f84950e3e1c6400b84c10c5901260188009000e15ec00b849502ce1434a128059016e12f41bd800702ce14340244059807a1ed4343837b0e461f54679805c8063001c00b8009029e037405984c30062059c1be815905e200cc283837b00931d9c0b881630bb500ce0a784c300da02dc08990d3211900c64498017892a005c01981670ee61c64024803101f6037447940318062005c0198167092a1dcc38c814f0a063a7473584c7016d0126018804913ca053a024c0170066059c00480311d3a02dc45e83c300e619a40264033800e01cc0188049003a005c0294031802e002454e8033003a17140188fab1436198c068404b8082286a019c5d9001200cc03980070dda0dec5314033a0a6005c3e080008063005c54e86ff092a0caa00bc025134200c40a78033003a00f4286849500122a6402580170eba) (ReplayFast.packedGroup 5 0x16004801106f6002400193a5000a170c27480130f7a078c00583b5002e15e4752958902c205dc02787110a4631f41918a4c8027000c00280730036059c74e84e9274a053c00d80b701ee0c4a002c009000602b403993a5029e006c0c38015002e059c0028019002602da00cc00f274a006c2bc84ef28ae539ca328a49007e03c410787c8800b006c0b3814f000a007c05b857928ae539ca798ea72dc629249a3858f0f11005e0c387bd03c6002c2bc83ef28ae539c0b0859b0c5e148c4c59032802b00240018011002a4e9400d81870032060c1bc8311010e15e41f784ef017a0ad400b80230f7a0182011d3a5029e006c0b3801f016e3a9cb718a452bce354403d8f02803f01cc3328084802f005400880090032060c0318003015a4e940a7801b1f56007c05b8165002d007e015800f274a006c2bc83ef09de02f4078842d148a186c01b87c8803300240018011002a02b49d281870bae056c9be937b23ce39d401a807f0af20fbc0b780190a4a24f43df87b9003e003c2e286e303ea00a200fc073208a007200bc16700e60004a1e84151545005600180150016006c0b393a5029e0bd40088009015609a200ac5a70b2e2cb4a184013882a029a008c0030012009c59980071f564c0a001c02700120034553896b0022000c023971100e62ac400980c102d6426c3bf89011d7220fc4ab8ca680271ef41da882f0e221c3c0c3800b1196003c19089bb0dc60544b3b4003802200340138aa70012061c0cc85cd0026005400180730f461f7c8348977002e003c23681d7003e070c41d859702a23a9492790492b2d005e0cc8011002a000c03987a3004e00345538013107a41a44bb87df0b9a25ac0eb8023002e2a6a011c0ed029e0f5492780b72106528a00ac83d0026053c14a82f503321bf4008802704da23ec4bd8945002a02dc33787e10e7601cc35b880e802b00540cc8295004e23ec4bb8f610026053c0068aa71d4a40e454d401f804e005e45b8ab0802b00540cc8295004e004447d89771ec2004c007800d154e12a4256801702361bac5a780a92d8e2ac200bc013003d00560cc8295004e002447d897b128a215c009814f05ea0034553823b2006005c06b8015004e56247428a9a802f066414a80270022002447d897b128a1bf4009814f05ea08ec39d86b720060034553801707de019200bc295002b0dec1cc401383320044007896b001a009c5538009107a0c8400a8017052a1bf447d897712f62514009802186f601ca00bc0e9007a370c63281ff0896184a00ac0090022009c0068aa701d220f4190800f12d600540b3803d1b861c1c0ff8612802b009c004800d154e))) (q (ReplayFast.packedGroup 3 0x134c73295ff029d0016001800d14ca191c50e4003801a00140058a970006004c5548011003a440487d814f016e4a445524011801a0014004800300262aa40738aaf07520044a74807322822a92008c00d000a002400180131552039c55783a900162a5c008814f207221ac7d091b70041004e006800500162a5c001800900262abc50a8fab029e514c00e4013801a00140058a970b9a0ea43ef86fd0be625dc45b8aa480170014001800d004a2aa45528013002a002c55788fb129e25dc7b08eb921e20f2c0b290b32d8e007405487ee802b3a74001401380063a743b7800d000a2a9400180251552002c557845b0a59) (q (ReplayFast.packedGroup 2 0x400e871f00a5000600487bd22e2003c04e84190d6e156c3b7828f0b8a1c7c0038003001a198c05b8e89000a0c84000800b143a2a5c56f904a8017262c00589a0800b001c03980030b8a198c05b85730e3e3a24004800f013a1adc82c839f0ab60a3c0028001001605947e58a1a8017001c03986650ede) (ReplayFast.packedGroup 1 0x100062042000c00100060ef49ea830480030034003807300020014554810120a62a92002c00100360292000c00700e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37304 : (runProg 6 (evenMask 217) (s37304,get4 s37304 0) p37304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6377 := (m.poolC false [18, 39] [40] 0 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h32 h64 h76 h78 h87 h92 h93 h96 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37304 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3191,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,(R (R Z4864 u32 32) u96 96),Z930,Z930⟩,⟨Z1841,(R Z6777 u16 16),Z1841,Z1841⟩,⟨(R u113 Z2511 113),(R Z7654 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3467,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1107,(R (R Z5669 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1986,(R Z6973 u30 30),Z1986,Z1986⟩,Z2668⟩,⟨⟨Z357,Z3715,Z357,Z357⟩,⟨Z1239,Z6022,Z1239,Z1239⟩,⟨Z2089,(R Z7262 u30 30),Z2089,Z2089⟩,(R u23 Z2806 23)⟩,⟨⟨(R u107 Z551 107),(R (R Z4010 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u92 (R Z1460 u76 76) 92) u96 96),Z6425,(R (R u92 (R Z1460 u76 76) 92) u96 96),(R (R u92 (R Z1460 u76 76) 92) u96 96)⟩,⟨(R u45 Z2297 45),(R Z7425 u30 30),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3236 u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R (R Z5272 u32 32) u96 96),Z990,Z990⟩,⟨Z1877,(R (R Z6828 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u49 Z2528 49),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3551,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R (R Z5766 u32 32) u96 96),Z1133,Z1133⟩,⟨Z2021,(R (R Z7015 u64 64) u128 128),Z2021,Z2021⟩,(R u49 Z2688 49)⟩,⟨⟨Z383,Z3763,Z383,Z383⟩,⟨Z1284,Z6142,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2841⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4558 u32 32) u96 96),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z6578 u30 30),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2323 109),(R (R Z7478 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1022,(R (R Z5380 u32 32) u96 96),Z1022,Z1022⟩,⟨(R u45 Z1910 45),(R (R Z6883 u64 64) u128 128),(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2575,(R Z7788 u30 30),Z2575,Z2575⟩⟩,⟨⟨Z283,Z3613,Z283,Z283⟩,⟨(R u23 Z1150 23),(R (R Z5782 u32 32) u96 96),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2052,(R (R Z7081 u64 64) u128 128),Z2052,Z2052⟩,Z2749⟩,⟨⟨Z399,Z3827,Z399,Z399⟩,⟨Z1340,(R Z6241 u16 16),Z1340,Z1340⟩,⟨(R u43 Z2222 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2867⟩,⟨⟨Z767,(R (R Z4579 u32 32) u96 96),Z767,Z767⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6646,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7551 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3052⟩⟩,⟨⟨⟨Z139,Z3433,Z139,Z139⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5608 u32 32) u96 96),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1959,(R Z6929 u16 16),Z1959,Z1959⟩,⟨Z2637,(R (R Z7831 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨Z328,Z3674,Z328,Z328⟩,⟨(R u23 Z1166 23),(R Z5859 u106 106),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2068,(R (R Z7157 u64 64) u128 128),Z2068,Z2068⟩,Z2775⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3864,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R Z1383 u28 28),Z6332,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2240 107),(R Z7388 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4686 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1781 u106 106),(R Z6722 u30 30),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7602 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3203,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z4868,Z934,Z934⟩,⟨Z1853,(R Z6784 u30 30),Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3495,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1116 u30 30),(R (R Z5754 u32 32) u96 96),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1990,(R (R Z6981 u64 64) u128 128),Z1990,Z1990⟩,Z2672⟩,⟨⟨Z365,Z3722,Z365,Z365⟩,⟨(R (R Z1248 u87 87) u96 96),Z6058,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2093,(R (R Z7277 u64 64) u128 128),Z2093,Z2093⟩,Z2818⟩,⟨⟨(R u107 Z558 107),(R (R Z4215 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u96 96),Z6476,(R (R u92 (R Z1465 u76 76) 92) u96 96),(R (R u92 (R Z1465 u76 76) 92) u96 96)⟩,⟨(R u45 Z2307 45),Z7430,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2973⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3258 u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,(R (R Z5276 u32 32) u96 96),Z996,Z996⟩,⟨Z1882,(R Z6852 u30 30),Z1882,Z1882⟩,⟨(R u49 Z2532 49),(R Z7772 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3566,Z247,Z247⟩,⟨Z1137,(R (R Z5770 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2032,(R (R Z7026 u64 64) u128 128),Z2032,Z2032⟩,(R u113 Z2714 113)⟩,⟨⟨Z387,Z3774,Z387,Z387⟩,⟨Z1304,Z6186,Z1304,Z1304⟩,⟨Z2176,(R Z7324 u16 16),Z2176,Z2176⟩,Z2847⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R Z4565 u32 32) u96 96) u106 106),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z6590 u30 30),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 Z2327 109),(R (R Z7488 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨Z88,Z3373,Z88,Z88⟩,⟨(R u92 Z1026 92),(R (R Z5444 u32 32) u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u109 Z1925 109),Z6895,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3635,Z292,Z292⟩,⟨(R u23 Z1154 23),(R (R Z5786 u32 32) u96 96),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2056,(R (R Z7106 u64 64) u128 128),Z2056,Z2056⟩,Z2757⟩,⟨⟨Z403,Z3831,Z403,Z403⟩,⟨(R u92 Z1345 92),(R Z6266 u16 16),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2226 107),(R (R Z7366 u16 16) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2873⟩,⟨⟨Z775,(R (R Z4588 u32 32) u96 96),Z775,Z775⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6677,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7558,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3439,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5612 u32 32) u96 96),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1966,(R Z6937 u30 30),Z1966,Z1966⟩,⟨Z2647,(R (R Z7839 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z335,Z3682,Z335,Z335⟩,⟨(R u23 Z1173 23),Z5970,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2077,(R (R Z7169 u64 64) u128 128),Z2077,Z2077⟩,Z2779⟩,⟨⟨(R u14 Z477 14),Z3874,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u92 Z1388 92),(R (R Z6346 u64 64) u128 128),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2245 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z883,(R (R Z4789 u32 32) u96 96),Z883,Z883⟩,⟨(R u43 Z1792 43),(R Z6732 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2482 u128 128),(R (R Z7611 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3207 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z954 23),(R (R Z5212 u32 32) u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1862,Z6794,Z1862,Z1862⟩,⟨(R u113 Z2519 113),Z7675,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3527,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1124,(R (R Z5758 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1994,(R Z7003 u30 30),Z1994,Z1994⟩,Z2676⟩,⟨⟨(R Z375 u16 16),Z3738,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1252 u87 87) u96 96),Z6089,(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨Z2098,(R (R Z7286 u64 64) u128 128),Z2098,Z2098⟩,Z2830⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4330 u32 32) u96 96),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z6506,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u109 Z2314 109),(R Z7455 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2985⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3263,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,(R (R Z5353 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1886,Z6858,Z1886,Z1886⟩,⟨(R u113 Z2552 113),(R Z7778 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3575,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1141,(R (R (R Z5774 u32 32) u96 96) u106 106),Z1141,Z1141⟩,⟨Z2043,Z7047,Z2043,Z2043⟩,(R u113 Z2725 113)⟩,⟨⟨Z391,Z3800,Z391,Z391⟩,⟨Z1315,Z6209,Z1315,Z1315⟩,⟨(R u43 Z2211 43),(R Z7330 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2856⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4569 u32 32) u96 96),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1591,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1591,Z1591⟩,⟨(R u45 Z2331 45),Z7506,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3392,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1030 92),(R (R (R Z5467 u32 32) u96 96) u106 106),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1943,(R Z6908 u30 30),Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z7803,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3652,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1158 23),(R Z5805 u106 106),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2060,(R (R Z7117 u64 64) u128 128),Z2060,Z2060⟩,Z2764⟩,⟨⟨(R Z429 u13 13),Z3849,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u92 Z1349 92),Z6304,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2230 107),(R Z7377 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2882⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z4616,(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1755,Z6694,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7572,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u92 Z3093 92)⟩⟩,⟨⟨⟨Z164,Z3455,Z164,Z164⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5616 u32 32) u96 96),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1975,(R (R Z6945 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2659,(R (R Z7848 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z348,Z3688,Z348,Z348⟩,⟨(R u23 Z1207 23),Z5984,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2081,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2081,Z2081⟩,Z2783⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3879,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u92 Z1394 92),Z6374,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7405,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z2947⟩,⟨⟨Z906,(R (R Z4803 u32 32) u96 96),Z906,Z906⟩,⟨(R u107 Z1818 107),(R Z6755 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2486 u128 128),Z7624,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z985 u87 87),(R (R Z5268 u32 32) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1870,Z6812,Z1870,Z1870⟩,⟨(R u49 Z2524 49),(R (R Z7684 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,(R (R (R Z5762 u32 32) u96 96) u106 106),Z1128,Z1128⟩,⟨Z2008,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2008,Z2008⟩,Z2680⟩,⟨⟨(R Z379 u16 16),Z3759,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1266 29),Z6114,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7298 u16 16) u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2837 u87 87)⟩,⟨⟨(R u109 Z657 109),(R (R Z4474 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R Z6570 u30 30),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2319 109),Z7464,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z2995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3327,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R (R (R Z5376 u32 32) u96 96) u106 106),Z1018,Z1018⟩,⟨Z1890,(R (R Z6868 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u113 Z2556 113),(R Z7784 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3591,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1145,(R (R (R Z5778 u32 32) u96 96) u106 106),Z1145,Z1145⟩,⟨Z2048,(R Z7062 u16 16),Z2048,Z2048⟩,Z2736⟩,⟨⟨Z395,Z3816,Z395,Z395⟩,⟨(R (R Z1330 u28 28) u30 30),Z6222,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2216 43),(R Z7339 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2863⟩,⟨⟨Z755,(R (R Z4574 u32 32) u96 96),Z755,Z755⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z6626 u64 64) u128 128),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2335 45),(R Z7531 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,(R (R Z5471 u32 32) u96 96),Z1034,Z1034⟩,⟨Z1950,(R Z6920 u16 16),Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z7819,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3660,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1162 23),(R Z5842 u106 106),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2064,(R Z7140 u30 30),Z2064,Z2064⟩,Z2771⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,⟨Z1358,Z6318,Z1358,Z1358⟩,⟨(R u107 Z2235 107),(R Z7384 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2889⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4628 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1773,(R (R Z6710 u64 64) u128 128),Z1773,Z1773⟩,⟨Z2435,(R Z7598 u30 30),Z2435,Z2435⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z180,Z3462,Z180,Z180⟩,⟨Z1099,(R (R Z5665 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1981,(R Z6962 u30 30),Z1981,Z1981⟩,Z2664⟩,⟨⟨(R Z352 u87 87),Z3708,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1214,Z6010,Z1214,Z1214⟩,⟨Z2085,(R (R Z7237 u64 64) u128 128),Z2085,Z2085⟩,Z2787⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,⟨(R u92 Z1441 92),Z6386,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2273 107),(R Z7414 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2958⟩,⟨⟨Z922,(R (R Z4860 u32 32) u96 96),Z922,Z922⟩,⟨(R u107 Z1830 107),(R Z6766 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2507 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3193,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,(R (R Z4865 u32 32) u96 96),Z931,Z931⟩,⟨Z1847,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1847,Z1847⟩,⟨(R u113 Z2512 113),(R Z7655 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3488,Z190,Z190⟩,⟨Z1108,(R (R Z5670 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1987,Z6976,Z1987,Z1987⟩,Z2669⟩,⟨⟨Z359,Z3716,Z359,Z359⟩,⟨Z1240,(R (R Z6025 u64 64) u128 128),Z1240,Z1240⟩,⟨Z2090,(R Z7263 u30 30),Z2090,Z2090⟩,(R u23 Z2807 23)⟩,⟨⟨(R u107 Z554 107),(R (R Z4012 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u92 Z1461 92) u96 96),(R (R Z6446 u64 64) u128 128),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u45 Z2299 45),Z7426,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2968⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3237,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,(R (R Z5273 u32 32) u96 96),Z992,Z992⟩,⟨Z1879,(R Z6849 u30 30),Z1879,Z1879⟩,⟨(R u49 Z2529 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3553,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1134,(R (R Z5767 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2022,Z7016,Z2022,Z2022⟩,(R u113 Z2708 113)⟩,⟨⟨Z384,Z3764,Z384,Z384⟩,⟨Z1296,Z6158,Z1296,Z1296⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7320 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2843⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R Z4560 u32 32) u96 96),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1584 29),(R Z6582 u30 30),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2324 109),(R (R Z7482 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1023 92),(R (R Z5381 u32 32) u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1913,(R Z6885 u16 16),Z1913,Z1913⟩,⟨(R u49 Z2576 49),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3620,Z285,Z285⟩,⟨(R u23 Z1151 23),(R (R Z5783 u32 32) u96 96),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2053,(R Z7086 u30 30),Z2053,Z2053⟩,Z2750⟩,⟨⟨Z400,Z3828,Z400,Z400⟩,⟨Z1341,(R Z6245 u16 16),Z1341,Z1341⟩,⟨(R u43 Z2223 43),(R (R Z7362 u16 16) u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2869⟩,⟨⟨Z772,(R (R Z4580 u32 32) u96 96),Z772,Z772⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6650 u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2357 109),Z7552,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨Z141,Z3434,Z141,Z141⟩,⟨(R u29 (R u23 Z1056 23) 29),(R (R Z5609 u32 32) u96 96),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1962,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1962,Z1962⟩,⟨Z2639,Z7834,Z2639,Z2639⟩⟩,⟨⟨Z330,Z3675,Z330,Z330⟩,⟨(R u23 Z1167 23),Z5954,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2069,Z7160,Z2069,Z2069⟩,Z2776⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3866,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z1384 u28 28),Z6334,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2241 107),(R Z7389 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4692 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1782 u106 106),Z6724,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨Z2474,(R Z7603 u30 30),Z2474,Z2474⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3204,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4879,Z936,Z936⟩,⟨Z1856,Z6786,Z1856,Z1856⟩,⟨(R u113 Z2516 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3496,Z194,Z194⟩,⟨(R Z1117 u30 30),(R (R (R Z5755 u32 32) u96 96) u106 106),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1991,(R (R Z6991 u64 64) u128 128),Z1991,Z1991⟩,Z2673⟩,⟨⟨Z366,Z3733,Z366,Z366⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z6066 u30 30),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨Z2094,Z7279,Z2094,Z2094⟩,Z2819⟩,⟨⟨(R Z559 u76 76),(R (R Z4216 u32 32) u96 96),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z6490 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2309 45),(R (R Z7433 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2976⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3260 u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,(R (R Z5317 u32 32) u96 96),Z999,Z999⟩,⟨Z1883,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1883,Z1883⟩,⟨(R u113 Z2549 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3570,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1138,(R (R Z5771 u32 32) u96 96),Z1138,Z1138⟩,⟨Z2035,(R (R Z7030 u64 64) u128 128),Z2035,Z2035⟩,(R u113 Z2718 113)⟩,⟨⟨Z388,Z3793,Z388,Z388⟩,⟨(R Z1305 u93 93),(R Z6198 u30 30),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2177,(R Z7325 u16 16),Z2177,Z2177⟩,Z2850⟩,⟨⟨Z724,(R (R (R Z4566 u32 32) u96 96) u106 106),Z724,Z724⟩,⟨(R u29 Z1588 29),(R Z6594 u30 30),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2328 109),(R Z7492 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,(R (R Z5464 u32 32) u96 96),Z1027,Z1027⟩,⟨(R u109 Z1930 109),(R (R Z6900 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2603 113),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3637,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1155 23),(R (R Z5787 u32 32) u96 96),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2057,(R Z7109 u30 30),Z2057,Z2057⟩,Z2759⟩,⟨⟨Z404,Z3842,Z404,Z404⟩,⟨(R u92 Z1346 92),(R Z6269 u16 16),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2227 107),(R (R Z7367 u16 16) u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2876⟩,⟨⟨Z776,Z4592,Z776,Z776⟩,⟨Z1731,Z6678,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7560 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3451,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5613 u32 32) u96 96),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1967,Z6938,Z1967,Z1967⟩,⟨Z2648,(R (R Z7841 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z341,Z3683,Z341,Z341⟩,⟨Z1201,Z5972,Z1201,Z1201⟩,⟨Z2078,(R (R Z7171 u64 64) u128 128),Z2078,Z2078⟩,Z2780⟩,⟨⟨(R u14 Z478 14),Z3875,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u92 Z1389 92),(R (R Z6348 u64 64) u128 128),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u113 Z2937 113)⟩,⟨⟨Z894,Z4794,Z894,Z894⟩,⟨(R u43 Z1793 43),Z6736,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2483,(R (R Z7617 u64 64) u128 128),Z2483,Z2483⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3208 u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R (R Z5237 u32 32) u96 96),Z960,Z960⟩,⟨Z1863,Z6801,Z1863,Z1863⟩,⟨(R u113 Z2521 113),Z7676,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3528,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,(R (R Z5759 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1995,(R Z7004 u30 30),Z1995,Z1995⟩,Z2677⟩,⟨⟨Z376,Z3741,Z376,Z376⟩,⟨(R Z1253 u96 96),Z6094,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2099,(R (R Z7291 u64 64) u128 128),Z2099,Z2099⟩,Z2834⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z4332 u32 32) u96 96),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z6514,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u109 Z2315 109),(R Z7456 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2987⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R (R Z5373 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1887,(R (R Z6862 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2553 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3578,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1142,(R (R (R Z5775 u32 32) u96 96) u106 106),Z1142,Z1142⟩,⟨Z2044,(R Z7055 u16 16),Z2044,Z2044⟩,(R u113 Z2726 113)⟩,⟨⟨Z392,Z3810,Z392,Z392⟩,⟨Z1316,Z6210,Z1316,Z1316⟩,⟨(R u43 Z2212 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2859⟩,⟨⟨(R Z749 u16 16),(R (R Z4570 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1592 23),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2332 45),Z7507,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3393,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,(R (R Z5468 u32 32) u96 96),Z1031,Z1031⟩,⟨Z1944,Z6911,Z1944,Z1944⟩,⟨(R u113 Z2613 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3653,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1159 23),(R Z5838 u106 106),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2061,(R Z7137 u30 30),Z2061,Z2061⟩,Z2768⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z6306,Z1350,Z1350⟩,⟨(R u107 Z2232 107),(R Z7379 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2885⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4620,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1756,(R (R Z6698 u64 64) u128 128),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7574,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u92 Z3098 92)⟩⟩,⟨⟨⟨Z173,Z3456,Z173,Z173⟩,⟨Z1095,(R Z5619 u106 106),Z1095,Z1095⟩,⟨Z1976,(R Z6950 u30 30),Z1976,Z1976⟩,⟨Z2661,(R (R Z7850 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R Z349 u87 87),Z3691,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1208 23),(R Z5994 u30 30),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2082,(R (R Z7201 u64 64) u128 128),Z2082,Z2082⟩,Z2784⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3880,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u92 Z1395 92),Z6377,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2250 43),Z7406,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2949⟩,⟨⟨Z908,(R (R Z4828 u32 32) u96 96),Z908,Z908⟩,⟨(R u107 Z1819 107),Z6757,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2503 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2503 49),(R u49 Z2503 49)⟩,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3232 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R (R Z5269 u32 32) u96 96),Z986,Z986⟩,⟨Z1873,(R Z6820 u30 30),Z1873,Z1873⟩,⟨(R u49 Z2525 49),(R (R Z7687 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3540,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,(R (R Z5763 u32 32) u96 96),Z1130,Z1130⟩,⟨Z2017,Z7009,Z2017,Z2017⟩,Z2681⟩,⟨⟨Z380,Z3760,Z380,Z380⟩,⟨(R u29 Z1267 29),(R Z6134 u30 30),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u109 Z659 109),(R (R Z4476 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z6573 u30 30),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2320 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z2996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3328,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R (R Z5377 u32 32) u96 96),Z1019,Z1019⟩,⟨(R u45 Z1892 45),Z6869,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2557 113),(R Z7785 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z3594,Z270,Z270⟩,⟨Z1146,(R (R Z5779 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2049,(R Z7064 u16 16),Z2049,Z2049⟩,Z2737⟩,⟨⟨Z396,Z3817,Z396,Z396⟩,⟨(R u92 Z1334 92),(R (R Z6230 u64 64) u128 128),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2217 43),(R Z7341 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z2864 u64 64)⟩,⟨⟨Z756,(R (R Z4576 u32 32) u96 96),Z756,Z756⟩,⟨(R (R Z1621 u93 93) u96 96),Z6630,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7534 u30 30),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1035 92),(R (R Z5472 u32 32) u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1953,(R (R Z6923 u16 16) u30 30),Z1953,Z1953⟩,⟨Z2626,(R (R Z7822 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z309,Z3668,Z309,Z309⟩,⟨(R u23 Z1163 23),(R Z5854 u106 106),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2065,(R Z7141 u30 30),Z2065,Z2065⟩,Z2772⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1360,Z6322,Z1360,Z1360⟩,⟨(R u107 Z2236 107),(R Z7385 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4644,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1778 u106 106),Z6713,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R Z2456 u64 64),(R Z7599 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨Z183,Z3463,Z183,Z183⟩,⟨Z1101,(R (R (R Z5666 u32 32) u96 96) u106 106),Z1101,Z1101⟩,⟨Z1982,Z6963,Z1982,Z1982⟩,Z2665⟩,⟨⟨Z353,Z3710,Z353,Z353⟩,⟨Z1217,Z6012,Z1217,Z1217⟩,⟨Z2086,(R (R Z7247 u64 64) u128 128),Z2086,Z2086⟩,Z2795⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3884,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u92 Z1443 92),Z6394,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u107 Z2274 107),Z7415,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2959⟩,⟨⟨Z923,(R (R Z4861 u32 32) u96 96),Z923,Z923⟩,⟨Z1833,(R Z6767 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2508 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3201,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,(R (R Z4866 u32 32) u96 96),Z932,Z932⟩,⟨Z1849,Z6779,Z1849,Z1849⟩,⟨(R u113 Z2513 113),(R Z7656 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3489,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1111,(R (R Z5671 u32 32) u96 96),Z1111,Z1111⟩,⟨Z1988,Z6978,Z1988,Z1988⟩,Z2670⟩,⟨⟨Z360,Z3719,Z360,Z360⟩,⟨Z1243,(R (R Z6026 u64 64) u128 128),Z1243,Z1243⟩,⟨Z2091,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2091,Z2091⟩,Z2815⟩,⟨⟨(R u107 Z556 107),(R (R Z4213 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u96 96),(R Z6458 u30 30),(R (R u92 (R Z1462 u76 76) 92) u96 96),(R (R u92 (R Z1462 u76 76) 92) u96 96)⟩,⟨(R u45 Z2300 45),Z7428,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2970⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3252,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,(R (R Z5274 u32 32) u96 96),Z993,Z993⟩,⟨Z1880,(R Z6850 u30 30),Z1880,Z1880⟩,⟨(R u49 Z2530 49),(R Z7770 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3560,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1135,(R (R (R Z5768 u32 32) u96 96) u106 106),Z1135,Z1135⟩,⟨Z2025,(R (R Z7021 u64 64) u128 128),Z2025,Z2025⟩,(R u113 Z2712 113)⟩,⟨⟨Z385,Z3765,Z385,Z385⟩,⟨(R Z1301 u93 93),(R (R Z6166 u64 64) u128 128),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2844⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z4562 u32 32) u96 96),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1585 29),(R Z6586 u30 30),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2325 109),(R (R Z7485 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3357,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1024 92),Z5408,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 Z1918 109),Z6889,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2579 49),(R Z7791 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z286,Z3632,Z286,Z286⟩,⟨(R u23 Z1152 23),(R (R Z5784 u32 32) u96 96),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2054,(R (R Z7094 u64 64) u128 128),Z2054,Z2054⟩,Z2754⟩,⟨⟨Z401,Z3829,Z401,Z401⟩,⟨Z1342,(R (R Z6258 u16 16) u30 30),Z1342,Z1342⟩,⟨(R u43 Z2224 43),(R (R Z7364 u16 16) u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2870⟩,⟨⟨Z773,(R (R Z4582 u32 32) u96 96),Z773,Z773⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6658,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2358 109),Z7553,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3436,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u29 (R u23 Z1057 23) 29),(R (R Z5610 u32 32) u96 96),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1964,Z6933,Z1964,Z1964⟩,⟨Z2645,(R (R Z7836 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z331,Z3677,Z331,Z331⟩,⟨(R u23 Z1168 23),Z5958,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2072,(R (R Z7162 u64 64) u128 128),Z2072,Z2072⟩,Z2777⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3868,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z1385 u28 28),Z6338,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2243 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4708,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z6725,Z1784,Z1784⟩,⟨Z2476,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2476,Z2476⟩,(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3205 u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z941 23),Z4888,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1858,Z6788,Z1858,Z1858⟩,⟨(R u113 Z2517 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3498,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1119 u30 30),(R (R Z5756 u32 32) u96 96),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1992,(R Z7001 u30 30),Z1992,Z1992⟩,Z2674⟩,⟨⟨Z369,Z3735,Z369,Z369⟩,⟨(R Z1250 u87 87),(R Z6068 u30 30),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2095,Z7280,Z2095,Z2095⟩,Z2821⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4274 u32 32) u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R Z6492 u64 64) u128 128),(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7443 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z2979⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3261 u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,(R (R Z5342 u32 32) u96 96),Z1001,Z1001⟩,⟨Z1884,Z6856,Z1884,Z1884⟩,⟨(R u113 Z2550 113),(R Z7776 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3572,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1139,(R (R Z5772 u32 32) u96 96),Z1139,Z1139⟩,⟨Z2038,(R (R Z7033 u64 64) u128 128),Z2038,Z2038⟩,(R u113 Z2719 113)⟩,⟨⟨Z389,Z3794,Z389,Z389⟩,⟨(R Z1306 u93 93),Z6202,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2178,(R Z7327 u16 16),Z2178,Z2178⟩,Z2852⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z4567 u32 32) u96 96) u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u23 Z1589 23),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2329,(R (R Z7500 u64 64) u128 128),Z2329,Z2329⟩,(R u43 Z3019 43)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,(R (R Z5465 u32 32) u96 96),Z1028,Z1028⟩,⟨(R u109 Z1931 109),(R Z6901 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),Z7797,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3639,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1156 23),(R (R Z5788 u32 32) u96 96),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2058,Z7112,Z2058,Z2058⟩,Z2762⟩,⟨⟨Z405,Z3847,Z405,Z405⟩,⟨(R u92 Z1347 92),(R Z6282 u16 16),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2228 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2878⟩,⟨⟨Z812,Z4596,Z812,Z812⟩,⟨Z1742,Z6682,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7563 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨⟨Z160,Z3452,Z160,Z160⟩,⟨(R Z1091 u87 87),(R (R Z5614 u32 32) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1969,Z6939,Z1969,Z1969⟩,⟨Z2650,(R (R Z7842 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨Z344,Z3684,Z344,Z344⟩,⟨(R u23 Z1204 23),Z5974,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2079,(R Z7175 u16 16),Z2079,Z2079⟩,Z2781⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3876,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u92 Z1391 92),(R Z6366 u30 30),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2247 43),Z7399,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2942⟩,⟨⟨Z904,Z4795,Z904,Z904⟩,⟨(R u43 Z1804 43),(R Z6739 u30 30),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2484 u128 128),Z7618,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3209,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z983 u87 87),(R Z5241 u106 106),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1866,(R (R Z6805 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2522,(R (R Z7677 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3531,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1126,(R (R Z5760 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1996,(R Z7005 u30 30),Z1996,Z1996⟩,Z2678⟩,⟨⟨(R Z377 u16 16),Z3756,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1254,Z6102,Z1254,Z1254⟩,⟨Z2100,(R (R Z7292 u64 64) u128 128),Z2100,Z2100⟩,(R Z2835 u87 87)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4430 u32 32) u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1563,Z6518,Z1563,Z1563⟩,⟨(R u109 Z2316 109),(R Z7457 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,(R (R Z5374 u32 32) u96 96),Z1016,Z1016⟩,⟨Z1888,Z6863,Z1888,Z1888⟩,⟨(R u113 Z2554 113),(R Z7782 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,Z3579,Z263,Z263⟩,⟨Z1143,(R (R (R Z5776 u32 32) u96 96) u106 106),Z1143,Z1143⟩,⟨Z2046,(R Z7056 u16 16),Z2046,Z2046⟩,Z2731⟩,⟨⟨Z393,Z3811,Z393,Z393⟩,⟨Z1317,Z6214,Z1317,Z1317⟩,⟨(R u43 Z2213 43),(R (R Z7334 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2861 u64 64)⟩,⟨⟨Z752,(R (R Z4571 u32 32) u96 96),Z752,Z752⟩,⟨Z1617,Z6618,Z1617,Z1617⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7508,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3394,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1032 92),(R (R Z5469 u32 32) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1946,(R (R Z6916 u64 64) u128 128),Z1946,Z1946⟩,⟨(R u113 Z2614 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3654,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1160 23),(R Z5839 u106 106),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2062,(R Z7138 u30 30),Z2062,Z2062⟩,Z2769⟩,⟨⟨(R u65 Z446 65),Z3858,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,(R Z6314 u30 30),Z1351,Z1351⟩,⟨(R u107 Z2233 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2887 u128 128)⟩,⟨⟨(R (R Z828 u76 76) u96 96),Z4624,(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1769,(R (R Z6700 u64 64) u128 128),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7577 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨Z177,Z3458,Z177,Z177⟩,⟨Z1096,(R (R Z5663 u32 32) u96 96),Z1096,Z1096⟩,⟨Z1979,(R (R Z6958 u64 64) u128 128),Z1979,Z1979⟩,Z2662⟩,⟨⟨(R Z350 u87 87),Z3694,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1211 23),Z5998,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2083,(R (R Z7214 u64 64) u128 128),Z2083,Z2083⟩,Z2785⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3881,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1397,Z6378,Z1397,Z1397⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z7410 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z2952⟩,⟨⟨Z920,(R (R Z4839 u32 32) u96 96),Z920,Z920⟩,⟨(R u107 Z1827 107),Z6758,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2505 49),(R (R Z7629 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z3234 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z988 u87 87),(R (R Z5270 u32 32) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,Z6823,Z1875,Z1875⟩,⟨(R u49 Z2526 49),(R Z7699 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3546,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1131,(R (R Z5764 u32 32) u96 96),Z1131,Z1131⟩,⟨Z2018,Z7010,Z2018,Z2018⟩,(R u49 Z2682 49)⟩,⟨⟨Z381,Z3761,Z381,Z381⟩,⟨Z1278,Z6137,Z1278,Z1278⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2839 u87 87)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4554 u32 32) u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z6574 u30 30),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2321 109),Z7474,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z2997 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1020 92),(R (R Z5378 u32 32) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u45 Z1899 45),(R (R Z6873 u64 64) u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2558 113),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3595,Z276,Z276⟩,⟨Z1147,(R (R Z5780 u32 32) u96 96),Z1147,Z1147⟩,⟨Z2050,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2050,Z2050⟩,Z2742⟩,⟨⟨Z397,Z3823,Z397,Z397⟩,⟨(R u92 Z1335 92),(R Z6237 u16 16),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2218 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z2865 u64 64)⟩,⟨⟨Z758,(R (R Z4577 u32 32) u96 96),Z758,Z758⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z6638,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2337 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3403,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R Z5482 u106 106),Z1038,Z1038⟩,⟨Z1955,(R Z6926 u16 16),Z1955,Z1955⟩,⟨Z2628,(R (R Z7826 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u23 Z310 23),Z3671,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1164 23),(R Z5857 u106 106),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2066,(R Z7142 u30 30),Z2066,Z2066⟩,Z2773⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3862,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z1381 u28 28),Z6326,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2238 107),(R Z7386 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4676 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1779 u106 106),(R Z6715 u16 16),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R Z2457 u16 16),(R Z7600 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨Z186,Z3464,Z186,Z186⟩,⟨Z1102,(R (R Z5667 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1983,Z6967,Z1983,Z1983⟩,Z2666⟩,⟨⟨Z354,Z3712,Z354,Z354⟩,⟨Z1220,Z6014,Z1220,Z1220⟩,⟨Z2087,(R Z7259 u30 30),Z2087,Z2087⟩,(R u23 Z2796 23)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3885,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u92 Z1448 92),(R (R Z6398 u64 64) u128 128),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2276 107),Z7419,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2960⟩,⟨⟨Z926,(R (R (R Z4862 u32 32) u96 96) u106 106),Z926,Z926⟩,⟨Z1837,(R (R Z6770 u16 16) u30 30),Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R Z7652 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3202,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R (R Z4867 u32 32) u96 96),Z933,Z933⟩,⟨Z1850,Z6781,Z1850,Z1850⟩,⟨(R u113 Z2514 113),(R Z7657 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3491,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1114,(R (R Z5753 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1989,Z6979,Z1989,Z1989⟩,Z2671⟩,⟨⟨Z363,Z3721,Z363,Z363⟩,⟨Z1246,Z6034,Z1246,Z1246⟩,⟨Z2092,(R (R Z7271 u64 64) u128 128),Z2092,Z2092⟩,Z2816⟩,⟨⟨(R u107 Z557 107),(R (R Z4214 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u96 96),Z6470,(R (R u92 (R Z1464 u76 76) 92) u96 96),(R (R u92 (R Z1464 u76 76) 92) u96 96)⟩,⟨(R u45 Z2306 45),Z7429,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2971⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3255,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,(R (R Z5275 u32 32) u96 96),Z995,Z995⟩,⟨Z1881,(R Z6851 u30 30),Z1881,Z1881⟩,⟨(R u49 Z2531 49),(R Z7771 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3561,Z244,Z244⟩,⟨Z1136,(R (R Z5769 u32 32) u96 96),Z1136,Z1136⟩,⟨Z2028,Z7023,Z2028,Z2028⟩,(R u113 Z2713 113)⟩,⟨⟨Z386,Z3773,Z386,Z386⟩,⟨(R Z1302 u93 93),Z6174,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2175,(R (R Z7323 u16 16) u30 30),Z2175,Z2175⟩,Z2846⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R Z4564 u32 32) u96 96),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z6588 u30 30),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 Z2326 109),(R (R Z7487 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨Z87,Z3359,Z87,Z87⟩,⟨Z1025,(R (R Z5433 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u109 Z1924 109),(R Z6892 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z3633,Z289,Z289⟩,⟨(R u23 Z1153 23),(R (R Z5785 u32 32) u96 96),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2055,(R Z7098 u30 30),Z2055,Z2055⟩,Z2756⟩,⟨⟨Z402,Z3830,Z402,Z402⟩,⟨(R u92 Z1344 92),(R (R Z6260 u16 16) u30 30),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2225 43),(R (R Z7365 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2872⟩,⟨⟨Z774,(R (R Z4584 u32 32) u96 96),Z774,Z774⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6670 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2363 109),(R (R Z7556 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3437,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1078,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1078,Z1078⟩,⟨Z1965,Z6934,Z1965,Z1965⟩,⟨Z2646,Z7838,Z2646,Z2646⟩⟩,⟨⟨Z333,Z3680,Z333,Z333⟩,⟨(R u23 Z1170 23),Z5962,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2076,Z7164,Z2076,Z2076⟩,Z2778⟩,⟨⟨(R u12 Z475 12),Z3873,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u92 Z1387 92),Z6342,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2244 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4774 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z6730 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2479,Z7608,Z2479,Z2479⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3206 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z953 23),(R (R Z5198 u32 32) u96 96),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1859,(R (R Z6792 u64 64) u128 128),Z1859,Z1859⟩,⟨(R u113 Z2518 113),Z7674,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3501,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1122,(R (R Z5757 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1993,(R Z7002 u30 30),Z1993,Z1993⟩,Z2675⟩,⟨⟨Z372,Z3737,Z372,Z372⟩,⟨(R (R Z1251 u87 87) u96 96),Z6078,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2096,(R (R Z7282 u64 64) u128 128),Z2096,Z2096⟩,Z2827⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4276 u32 32) u96 96),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),(R Z6498 u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 Z2313 109),(R Z7454 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2983⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3262 u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,(R Z5346 u106 106),Z1002,Z1002⟩,⟨Z1885,Z6857,Z1885,Z1885⟩,⟨(R u113 Z2551 113),(R Z7777 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3574,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1140,(R (R Z5773 u32 32) u96 96),Z1140,Z1140⟩,⟨Z2041,(R (R Z7036 u64 64) u128 128),Z2041,Z2041⟩,(R u113 Z2720 113)⟩,⟨⟨Z390,Z3799,Z390,Z390⟩,⟨Z1307,Z6206,Z1307,Z1307⟩,⟨Z2179,(R Z7328 u16 16),Z2179,Z2179⟩,Z2853⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R Z4568 u32 32) u96 96) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u23 Z1590 23),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2330 45),(R Z7503 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3380,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1029 92),(R (R Z5466 u32 32) u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1939,Z6906,Z1939,Z1939⟩,⟨(R u113 Z2605 113),Z7798,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z3641,Z296,Z296⟩,⟨(R u23 Z1157 23),(R Z5803 u106 106),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2059,Z7115,Z2059,Z2059⟩,Z2763⟩,⟨⟨(R u1 Z414 1),Z3848,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1348 92),Z6294,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2229 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2879⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),Z4608,(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1754,(R (R Z6686 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7569 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u92 Z3087 92)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3454,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1093 u93 93),(R (R Z5615 u32 32) u96 96),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1972,Z6942,Z1972,Z1972⟩,⟨Z2651,(R (R Z7845 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R Z347 u87 87),Z3686,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1205 23),Z5982,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2080,(R (R Z7179 u16 16) u30 30),Z2080,Z2080⟩,Z2782⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3878,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u92 Z1392 92),Z6370,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2248 43),(R Z7402 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2946⟩,⟨⟨Z905,Z4796,Z905,Z905⟩,⟨(R u107 Z1815 107),(R (R Z6747 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2485 u128 128),(R (R Z7622 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3210 u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z984 u87 87),(R (R Z5248 u32 32) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1869,(R Z6809 u30 30),Z1869,Z1869⟩,⟨(R u49 Z2523 49),Z7679,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3533,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,(R (R Z5761 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2006,(R Z7006 u30 30),Z2006,Z2006⟩,Z2679⟩,⟨⟨(R Z378 u16 16),Z3758,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1255 29),Z6110,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2101,(R Z7294 u16 16),Z2101,Z2101⟩,(R Z2836 u87 87)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4432 u32 32) u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R Z6530 u64 64) u128 128),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2317 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z2993 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1017 92),(R (R Z5375 u32 32) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1889,Z6864,Z1889,Z1889⟩,⟨(R u113 Z2555 113),(R Z7783 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3589,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1144,(R (R (R Z5777 u32 32) u96 96) u106 106),Z1144,Z1144⟩,⟨Z2047,(R (R Z7059 u16 16) u30 30),Z2047,Z2047⟩,Z2734⟩,⟨⟨Z394,Z3813,Z394,Z394⟩,⟨Z1327,Z6218,Z1327,Z1327⟩,⟨(R u43 Z2214 43),(R Z7337 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2862 u64 64)⟩,⟨⟨Z753,(R (R Z4572 u32 32) u96 96),Z753,Z753⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z6622,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2334 45),(R (R Z7511 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3395,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1033 92),(R (R Z5470 u32 32) u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1949,(R Z6919 u16 16),Z1949,Z1949⟩,⟨(R u113 Z2616 113),Z7818,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3656,Z300,Z300⟩,⟨(R u23 Z1161 23),(R Z5841 u106 106),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2063,(R Z7139 u30 30),Z2063,Z2063⟩,Z2770⟩,⟨⟨(R u65 Z449 65),Z3859,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1353,(R Z6316 u30 30),Z1353,Z1353⟩,⟨(R u107 Z2234 107),(R Z7383 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2888 u128 128)⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z4626 u106 106),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z1770,(R (R Z6706 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7597 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3105⟩⟩,⟨⟨⟨Z179,Z3460,Z179,Z179⟩,⟨Z1098,(R (R Z5664 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1980,Z6959,Z1980,Z1980⟩,Z2663⟩,⟨⟨(R Z351 u87 87),Z3707,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1213,Z6002,Z1213,Z1213⟩,⟨Z2084,(R (R Z7226 u64 64) u128 128),Z2084,Z2084⟩,Z2786⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3882,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1412,Z6382,Z1412,Z1412⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7411,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z2957⟩,⟨⟨Z921,(R (R Z4859 u32 32) u96 96),Z921,Z921⟩,⟨(R u107 Z1828 107),(R (R Z6763 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2506 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3235 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R (R Z5271 u32 32) u96 96) u106 106),Z989,Z989⟩,⟨Z1876,Z6824,Z1876,Z1876⟩,⟨(R u49 Z2527 49),(R Z7700 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1132,(R (R Z5765 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2020,Z7012,Z2020,Z2020⟩,(R u49 Z2687 49)⟩,⟨⟨Z382,Z3762,Z382,Z382⟩,⟨Z1283,Z6138,Z1283,Z1283⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7311 u16 16) u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2840⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z4556 u32 32) u96 96),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1572,(R Z6577 u30 30),Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z7475,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,(R (R Z5379 u32 32) u96 96),Z1021,Z1021⟩,⟨(R u45 Z1905 45),(R (R Z6877 u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2574,(R Z7787 u30 30),Z2574,Z2574⟩⟩,⟨⟨Z277,Z3596,Z277,Z277⟩,⟨(R u23 Z1149 23),(R (R Z5781 u32 32) u96 96),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2051,(R Z7073 u30 30),Z2051,Z2051⟩,Z2748⟩,⟨⟨Z398,Z3826,Z398,Z398⟩,⟨(R u92 Z1337 92),(R Z6238 u16 16),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2219 43),(R (R Z7344 u16 16) u30 30),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R Z2866 u64 64)⟩,⟨⟨Z764,(R (R Z4578 u32 32) u96 96),Z764,Z764⟩,⟨(R (R Z1624 u87 87) u93 93),Z6642,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7545 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3432,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,(R (R Z5588 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1956,(R Z6928 u16 16),Z1956,Z1956⟩,⟨Z2633,(R (R Z7829 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R u23 Z320 23),Z3672,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1165 23),(R Z5858 u106 106),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2067,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2067,Z2067⟩,Z2774⟩,⟨⟨(R u14 Z466 14),Z3863,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1382 u28 28),Z6330,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2239 107),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4680 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,Z6719,Z1780,Z1780⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7601 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3465,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1105,(R (R Z5668 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1985,(R (R Z6970 u64 64) u128 128),Z1985,Z1985⟩,Z2667⟩,⟨⟨Z356,Z3713,Z356,Z356⟩,⟨(R Z1227 u32 32),Z6018,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2088,(R Z7261 u30 30),Z2088,Z2088⟩,(R u23 Z2797 23)⟩,⟨⟨(R u43 Z531 43),Z3886,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1454 92),(R Z6416 u30 30),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7422 u64 64) u128 128),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z2962⟩,⟨⟨Z927,(R (R Z4863 u32 32) u96 96),Z927,Z927⟩,⟨Z1840,(R Z6773 u16 16),Z1840,Z1840⟩,⟨(R u113 Z2510 113),(R Z7653 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3189⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37304 ok37304)
