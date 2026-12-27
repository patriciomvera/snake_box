import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s19099 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13825835086) (lf 90119) (lf 90119)) (node (lf 35738356211743) (lf 936853185627668494) (lf 35738356211743) (lf 35738356211743)) (lf 7047274567) (lf 3408201)) (node (node (lf 13624254603) (lf 954865381221548086) (lf 13624254603) (lf 13624254603)) (node (lf 99740291179273090748661770) (lf 1062977066146562152) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9298240007368015970476) (lf 3539321)) (node (node (lf 10805797005) (lf 140751649439752) (lf 10805797005) (lf 10805797005)) (node (lf 942163) (lf 8781505959779352690736) (lf 942163) (lf 942163)) (lf 8121147447) (lf 107214866481210)) (node (node (lf 8633913990596238000266) (lf 936842190108573704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6510321749) (lf 3178765) (lf 1080966172666970136))) (node (node (node (lf 1597579) (lf 13690830902) (lf 1597579) (lf 1597579)) (node (lf 42336097181701) (lf 129756331606036) (lf 42336097181701) (lf 42336097181701)) (lf 13282160193960349040712) (lf 3375445)) (node (node (lf 1171471) (lf 1080966172667019322) (lf 1171471) (lf 1171471)) (node (lf 12249124504285601103884) (lf 140748494700580) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1657386792662171752) (lf 102265520603160)) (node (node (lf 1368227) (lf 950357389318963242) (lf 1368227) (lf 1368227)) (node (lf 729159) (lf 1153025970157371442) (lf 729159) (lf 729159)) (lf 16980599019) (lf 1080977171206242382)) (node (node (lf 1450033) (lf 1153049057083326472) (lf 1450033) (lf 1450033)) (lf 123709622460577) (lf 3359007) (lf 1080977167783411736))) (node (node (node (lf 13221798021) (lf 13690830912) (lf 13221798021) (lf 13221798021)) (node (lf 13893181639) (lf 140748898172970) (lf 13893181639) (lf 13893181639)) (lf 15906726059) (lf 3539297)) (node (node (lf 149536802701320) (lf 927853678659469376) (lf 149536802701320) (lf 149536802701320)) (node (lf 12322920488879339946054) (lf 1062940778772791334) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 141303419314353) (lf 4496818206)) (node (node (lf 1324114368157466630) (lf 114361960652862) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 2023623) (lf 140753326932028) (lf 2023623) (lf 2023623)) (lf 139105000128748) (lf 109955994861592)) (node (node (lf 11437512784544503578662) (lf 114358605021196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1876163) (lf 3162411) (lf 112155286749214))) (node (node (node (lf 13356032135) (lf 131955086458956) (lf 13356032135) (lf 13356032135)) (node (lf 128107132035269) (lf 129753110380604) (lf 128107132035269) (lf 128107132035269)) (lf 13429788193594314358860) (lf 3162479)) (node (node (lf 10134634630) (lf 9298113886230101524552) (lf 10134634630) (lf 10134634630)) (node (lf 132505178595533) (lf 1153025969620500522) (lf 132505178595533) (lf 132505178595533)) (lf 68727329415253) (lf 13087752250)) (node (node (lf 1351817) (lf 936826796945555464) (lf 1351817) (lf 1351817)) (node (lf 761931) (lf 1153049061109858372) (lf 761931) (lf 761931)) (lf 17249050849) (lf 14227767320)) (node (node (lf 105015911276715) (lf 855771899660582926) (lf 105015911276715) (lf 105015911276715)) (lf 7315693637) (lf 3178813) (lf 927853678659469342)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16912842876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 175926223028284) (lf 1044949472289554446) (lf 175926223028284) (lf 175926223028284)) (lf 6912794663) (lf 3539273)) (node (node (lf 11476885643) (lf 113254932676662) (lf 11476885643) (lf 11476885643)) (node (lf 15772278987) (lf 1071986464424575084) (lf 15772278987) (lf 15772278987)) (lf 13503521126143666995278) (lf 3391869)) (node (node (lf 1310860) (lf 950352989393338382) (lf 1310860) (lf 1310860)) (node (lf 1990867) (lf 1062963873080770608) (lf 1990867) (lf 1990867)) (lf 13872496543863466164312) (lf 113254932676643)) (node (node (lf 95119232770189) (lf 114358336585736) (lf 95119232770189) (lf 95119232770189)) (lf 8389369941) (lf 3408145) (lf 8053587992))) (node (node (node (lf 1409359877) (lf 16107044918) (lf 1409359877) (lf 1409359877)) (node (lf 117111747322053) (lf 114360216453156) (lf 117111747322053) (lf 117111747322053)) (lf 15638241481) (lf 3490133)) (node (node (lf 9597698182) (lf 9298059835337991585850) (lf 9597698182) (lf 9597698182)) (node (lf 130305886871749) (lf 1044949473765949476) (lf 130305886871749) (lf 130305886871749)) (lf 141303419363565) (lf 123158389325848)) (node (node (lf 160531180961796) (lf 116012436766762) (lf 160531180961796) (lf 160531180961796)) (node (lf 974931) (lf 1044939574134423612) (lf 974931) (lf 974931)) (lf 2056379) (lf 116561319755860)) (node (node (lf 16107577516) (lf 936826797213990924) (lf 16107577516) (lf 16107577516)) (lf 123709555343520) (lf 3490079) (lf 442398))) (node (node (node (lf 4764803079) (lf 16107044928) (lf 4764803079) (lf 4764803079)) (node (lf 13893165191) (lf 882802294725836848) (lf 13893165191) (lf 13893165191)) (lf 16846250155) (lf 3260771)) (node (node (lf 12013756563) (lf 954876376337989696) (lf 12013756563) (lf 12013756563)) (node (lf 131405666967755) (lf 140751448358950) (lf 131405666967755) (lf 131405666967755)) (lf 9445818464106941382832) (lf 116561319460894)) (node (node (lf 1368229) (lf 134154378182751) (lf 1368229) (lf 1368229)) (node (lf 5973385289) (lf 1062963874020294718) (lf 5973385289) (lf 5973385289)) (lf 17249001711) (lf 8053309464)) (node (node (lf 1531963) (lf 1153025967607234572) (lf 1531963) (lf 1531963)) (lf 1892547) (lf 3178801) (lf 8053506078))) (node (node (node (lf 1677795333) (lf 13825409102) (lf 1677795333) (lf 1677795333)) (node (lf 128107132035209) (lf 114361961283646) (lf 128107132035209) (lf 128107132035209)) (lf 130307900154029) (lf 3482023)) (node (node (lf 1261056275853262856) (lf 1135019264605880396) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 123709085556937) (lf 1062963872678117418) (lf 123709085556937) (lf 123709085556937)) (lf 68727329300565) (lf 13826023502)) (node (node (lf 1908913) (lf 792721504474628104) (lf 1908913) (lf 1908913)) (node (lf 679963) (lf 140753059315816) (lf 679963) (lf 679963)) (lf 3162371) (lf 16912449560)) (node (node (lf 1126004372998078634) (lf 1071944681774759950) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 6778560549) (lf 3375425) (lf 113257751363614)))) (node (node (node (node (lf 1335429) (lf 1080973873275338824) (lf 1335429) (lf 1335429)) (node (lf 565315) (lf 9003056021156922195982) (lf 565315) (lf 565315)) (lf 16577781927) (lf 3440973)) (node (node (lf 5167489035) (lf 1135017065582231606) (lf 5167489035) (lf 5167489035)) (node (lf 59928551710789) (lf 140753864228980) (lf 59928551710789) (lf 59928551710789)) (lf 16040943823) (lf 3506557)) (node (node (lf 10551960982613777367054) (lf 116009886548010) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 64327135043605) (lf 1153049059767681072) (lf 64327135043605) (lf 64327135043605)) (lf 1693419988264484952) (lf 109964249989192)) (node (node (lf 130304007577765) (lf 1153025967338799112) (lf 130304007577765) (lf 130304007577765)) (lf 778271) (lf 3522835) (lf 1080973869248479256))) (node (node (node (lf 4630618117) (lf 109963645616186) (lf 4630618117) (lf 4630618117)) (node (lf 8412670172896167502018) (lf 792724804620124198) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449976939) (lf 3391835)) (node (node (lf 13825597574) (lf 918836586618650682) (lf 13825597574) (lf 13825597574)) (node (lf 130306155323533) (lf 140751448342564) (lf 130306155323533) (lf 130306155323533)) (lf 141303419363505) (lf 13087211544)) (node (node (lf 1417381) (lf 1098994318964588586) (lf 1417381) (lf 1417381)) (node (lf 974871) (lf 1062957271447273532) (lf 974871) (lf 974871)) (lf 68727329366077) (lf 1135030264486920288)) (node (node (lf 11289920815357025861650) (lf 114359947853836) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 876645) (lf 3227941) (lf 13690830878))) (node (node (node (lf 9597689991) (lf 113263120072776) (lf 9597689991) (lf 9597689991)) (node (lf 57729259970569) (lf 1071953479075741744) (lf 57729259970569) (lf 57729259970569)) (lf 62129722712141) (lf 3228009)) (node (node (lf 1243039678052057092) (lf 116556286296128) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 131405532717199) (lf 1153019372550635562) (lf 131405532717199) (lf 131405532717199)) (lf 16577896691) (lf 13087211550)) (node (node (lf 11879637129) (lf 140753461993582) (lf 11879637129) (lf 11879637129)) (node (lf 8120967257) (lf 1153049060707205182) (lf 8120967257) (lf 8120967257)) (lf 16846282943) (lf 131952938975256)) (node (node (lf 33539064487963) (lf 1062963870664851468) (lf 33539064487963) (lf 33539064487963)) (lf 1925283) (lf 3227955) (lf 102262634922014))) (node (node (node (lf 109960357789828) (lf 131956428636256) (lf 109960357789828) (lf 109960357789828)) (node (lf 8560262138234951729288) (lf 114362363936836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091565) (lf 3277173)) (node (node (lf 2080595979) (lf 1135023662652391508) (lf 2080595979) (lf 2080595979)) (node (lf 8855446076609906966728) (lf 1153052357899960362) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16980549875) (lf 16912769148)) (node (node (lf 1400875) (lf 114359947821064) (lf 1400875) (lf 1400875)) (node (lf 104576584825608356753915930) (lf 140753461969006) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3252619) (lf 131948911968280)) (node (node (lf 68723839311931) (lf 936839991487938574) (lf 68723839311931) (lf 68723839311931)) (lf 15638241445) (lf 3506497) (lf 1135030259721961502)))) (node (node (node (node (lf 1335431) (lf 1135039059036438640) (lf 1335431) (lf 1335431)) (node (lf 1630403) (lf 114361020842004) (lf 1630403) (lf 1630403)) (lf 66527500755017) (lf 3408207)) (node (node (lf 13758472331) (lf 1135030259721961526) (lf 13758472331) (lf 13758472331)) (node (lf 12249124504285601153092) (lf 936845490522554404) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 62129856946281) (lf 13086474264)) (node (node (lf 319523) (lf 950356289404665892) (lf 319523) (lf 319523)) (node (lf 1098997070630109380) (lf 1062947375842558002) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8255332411) (lf 1008918479804039244)) (node (node (lf 1062946280693907620) (lf 1071971069651173384) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1585320401457348696) (lf 3424537) (lf 954875276826345496))) (node (node (node (lf 9463472261) (lf 131953878499386) (lf 9463472261) (lf 9463472261)) (node (lf 8412670172895966150788) (lf 93469226270762) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7181262891) (lf 3440993)) (node (node (lf 3288440841) (lf 1080966173204283450) (lf 3288440841) (lf 3288440841)) (node (lf 1062963875027697804) (lf 1153055656032239652) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 141303419347153) (lf 13086670878)) (node (node (lf 15369347237) (lf 116012436815920) (lf 15369347237) (lf 15369347237)) (node (lf 2023641) (lf 17181573180) (lf 2023641) (lf 2023641)) (lf 139105067245805) (lf 138551552344184)) (node (node (lf 2007219) (lf 1153012773467504652) (lf 2007219) (lf 2007219)) (lf 106994141370981130044981282) (lf 3162407) (lf 983070))) (node (node (node (lf 10134610055) (lf 138551887888456) (lf 10134610055) (lf 10134610055)) (node (lf 12101532535098123517960) (lf 114361155977266) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 68726792429645) (lf 3195245)) (node (node (lf 3691192343) (lf 138546787582016) (lf 3691192343) (lf 3691192343)) (node (lf 1071971074416656526) (lf 140748897353770) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16846315699) (lf 13087637558)) (node (node (lf 15637733513) (lf 1152998479547695112) (lf 15637733513) (lf 15637733513)) (node (lf 8120901657) (lf 1044949475913433156) (lf 8120901657) (lf 8120901657)) (lf 140754267521214) (lf 524312)) (node (node (lf 34638576115755) (lf 738678309348737038) (lf 34638576115755) (lf 34638576115755)) (lf 7315726437) (lf 3408183) (lf 116553870213150))) (node (node (node (lf 2885804043) (lf 138554572243056) (lf 2885804043) (lf 2885804043)) (node (lf 5302231115) (lf 129756332032108) (lf 5302231115) (lf 5302231115)) (lf 139104127393965) (lf 3408249)) (node (node (lf 1269907) (lf 950352988990685192) (lf 1269907) (lf 1269907)) (node (lf 1080987069898670280) (lf 1062946276330930224) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16980549845) (lf 112163272884278)) (node (node (lf 10994736881380117200906) (lf 140748226887688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 2056395) (lf 1153052362329145452) (lf 2056395) (lf 2056395)) (lf 3326211) (lf 918836583665713176)) (node (node (lf 173731159212093) (lf 1153018271159943182) (lf 173731159212093) (lf 173731159212093)) (lf 16443547845) (lf 3227973) (lf 12483657786))))) (node (node (node (node (node (lf 548871) (lf 15033794656) (lf 548871) (lf 548871)) (node (lf 34638576148511) (lf 1153025967741452302) (lf 34638576148511) (lf 34638576148511)) (lf 7047274535) (lf 3424585)) (node (node (lf 10403045515) (lf 102262634922038) (lf 10403045515) (lf 10403045515)) (node (lf 13893214411) (lf 1071984265401319528) (lf 13893214411) (lf 13893214411)) (lf 9298240007367613317292) (lf 3187075)) (node (node (lf 1310874) (lf 950352989259120652) (lf 1310874) (lf 1310874)) (node (lf 679955) (lf 936856486444302384) (lf 679955) (lf 679955)) (lf 2023667) (lf 900822190994817082)) (node (node (lf 1053944578863022218) (lf 936845488643506184) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 6510321741) (lf 3244301) (lf 102262634922008))) (node (node (node (lf 1597587) (lf 13825065014) (lf 1597587) (lf 1597587)) (node (lf 55531042086981) (lf 140753058463764) (lf 55531042086981) (lf 55531042086981)) (lf 13282196222757368004680) (lf 3391829)) (node (node (lf 2080497675) (lf 7527172404258653405242) (lf 2080497675) (lf 2080497675)) (node (lf 114912724082885) (lf 936853187104063524) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792662171696) (lf 109962102112280)) (node (node (lf 1400995) (lf 116009885728810) (lf 1400995) (lf 1400995)) (node (lf 974937) (lf 140751448457266) (lf 974937) (lf 974937)) (lf 16980598971) (lf 1080977173353726030)) (node (node (lf 7583834161) (lf 1153051256106614792) (lf 7583834161) (lf 7583834161)) (lf 141302345441441) (lf 3408159) (lf 113257751363608))) (node (node (node (lf 1105927) (lf 13825065024) (lf 1105927) (lf 1105927)) (node (lf 15503794375) (lf 801737501433020464) (lf 15503794375) (lf 15503794375)) (lf 16846282987) (lf 3162467)) (node (node (lf 1204243) (lf 1008918473160097856) (lf 1204243) (lf 1204243)) (node (lf 12322848423038629232654) (lf 140748628918310) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 141303419117745) (lf 109964249595934)) (node (node (lf 10847144912192639614982) (lf 116012436930622) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1108004269683425430) (lf 140753461166140) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 140754468897004) (lf 112155286552600)) (node (node (lf 11437512784544503578646) (lf 1062926485121630220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1876131) (lf 3195179) (lf 113254932594718))) (node (node (node (lf 7305658333200028598407) (lf 13691191372) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 114912455598217) (lf 130852622024764) (lf 114912455598217) (lf 114912455598217)) (lf 139104396091627) (lf 3285391)) (node (node (lf 13745439023113) (lf 9298239987019668127816) (lf 13745439023113) (lf 13745439023113)) (node (lf 123709085573321) (lf 936856486041649194) (lf 123709085573321) (lf 123709085573321)) (lf 68727597867109) (lf 1597504)) (node (node (lf 1908901) (lf 1152999579059339272) (lf 1908901) (lf 1908901)) (node (lf 1007709) (lf 1153051260133146692) (lf 1007709) (lf 1007709)) (lf 17248952545) (lf 15033171992)) (node (node (lf 105015911211163) (lf 114359947870222) (lf 105015911211163) (lf 105015911211163)) (lf 7315693605) (lf 3244349) (lf 112158239719454)))) (node (node (node (node (lf 1106053) (lf 138550008840246) (lf 1106053) (lf 1106053)) (node (lf 1441187619047702576) (lf 1062963870799069198) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16040927463) (lf 3293515)) (node (node (lf 13624500363) (lf 116553870213174) (lf 13624500363) (lf 13624500363)) (node (lf 13893197963) (lf 1099008062188847212) (lf 13893197963) (lf 13893197963)) (lf 16175194347) (lf 3416479)) (node (node (lf 10551960965571011592206) (lf 116012436537358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1728659) (lf 1071971072335527984) (lf 1728659) (lf 1728659)) (lf 1693419988264583272) (lf 918844288233209928)) (node (node (lf 130303739125925) (lf 1062924286098374664) (lf 130303739125925) (lf 130303739125925)) (lf 8389369933) (lf 3457297) (lf 918844280247222296))) (node (node (node (lf 2483101701) (lf 983094) (lf 2483101701) (lf 2483101701)) (node (lf 125907840344261) (lf 1062939682751217700) (lf 125907840344261) (lf 125907840344261)) (lf 16175145161) (lf 3359063)) (node (node (lf 113259295359110) (lf 7600977394952135344186) (lf 113259295359110) (lf 113259295359110)) (node (lf 130305886871693) (lf 1062963872275464228) (lf 130305886871693) (lf 130305886871693)) (lf 132507192107185) (lf 131948911812632)) (node (node (lf 160535408844834) (lf 1044951123436044330) (lf 160535408844834) (lf 160535408844834)) (node (lf 679959) (lf 1062953972912341052) (lf 679959) (lf 679959)) (lf 16846315707) (lf 1135023667417153620)) (node (node (lf 1466419) (lf 1152999579327774732) (lf 1466419) (lf 1466419)) (lf 140752589619360) (lf 3522847) (lf 12482723870))) (node (node (node (lf 2617368583) (lf 983104) (lf 2617368583) (lf 2617368583)) (node (lf 1646665) (lf 114361021759536) (lf 1646665) (lf 1646665)) (lf 15772246187) (lf 3309923)) (node (node (lf 46730922074131) (lf 113257751363648) (lf 46730922074131) (lf 46730922074131)) (node (lf 114912858300559) (lf 936845490925207594) (lf 114912858300559) (lf 114912858300559)) (lf 1990771) (lf 123158389325854)) (node (node (lf 11208532105) (lf 17181573203) (lf 11208532105) (lf 11208532105)) (node (lf 8120901717) (lf 1071971073275052094) (lf 8120901717) (lf 8120901717)) (lf 17249001663) (lf 138546786844696)) (node (node (lf 34638710399027) (lf 936856484028383244) (lf 34638710399027) (lf 34638710399027)) (lf 1892515) (lf 3211569) (lf 138546787041310))) (node (node (node (lf 4899151881) (lf 138552290541646) (lf 4899151881) (lf 4899151881)) (node (lf 8560262142083443769540) (lf 1044939577892864062) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104396091621) (lf 3506545)) (node (node (lf 1261056275853246472) (lf 9298113889528636407886) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 132505178579145) (lf 140751448391722) (lf 132505178579145) (lf 132505178579145)) (lf 13724936103172250681444) (lf 14228676692)) (node (node (lf 15637815433) (lf 801728703729385480) (lf 15637815433) (lf 15637815433)) (node (lf 1007691) (lf 1071986467645800556) (lf 1007691) (lf 1007691)) (lf 3187075) (lf 102258474139672)) (node (node (lf 1126004372998078618) (lf 1098966279539032078) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906709733) (lf 3408193) (lf 1135020364117164062)))) (node (node (node (node (lf 1597573) (lf 1135019267827138636) (lf 1597573) (lf 1597573)) (node (lf 581699) (lf 1153049057485979662) (lf 581699) (lf 581699)) (lf 15503777959) (lf 3457357)) (node (node (lf 5167489029) (lf 1135019264605519926) (lf 5167489029) (lf 5167489029)) (node (lf 42336231399437) (lf 765702100633337892) (lf 42336231399437) (lf 42336231399437)) (lf 16040911055) (lf 3539325)) (node (node (lf 86441664369572064459407374) (lf 17181179987) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 102762974726248130400632900) (lf 1153051258790969392) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693419988130267224) (lf 1135017068199903304)) (node (node (lf 130304007577741) (lf 936856483759947784) (lf 130304007577741) (lf 130304007577741)) (lf 1843297) (lf 3277077) (lf 109959216431128))) (node (node (node (lf 2483200005) (lf 113262180548666) (lf 2483200005) (lf 2483200005)) (node (lf 7822338331541218279556) (lf 114360350670886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315742795) (lf 3318163)) (node (node (lf 1006739465) (lf 9298077849736501100602) (lf 1006739465) (lf 1006739465)) (node (lf 130305886822541) (lf 1153049058962374692) (lf 130305886822541) (lf 130305886822541)) (lf 132507191877809) (lf 138551552344088)) (node (node (lf 1351813) (lf 140751649718314) (lf 1351813) (lf 1351813)) (node (lf 103367511432038938879508502) (lf 140750642249788) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14020088513050675347548) (lf 131952335061104)) (node (node (lf 12550824083) (lf 140748226920460) (lf 12550824083) (lf 12550824083)) (lf 876647) (lf 3260709) (lf 14227767326))) (node (node (node (lf 10134560903) (lf 123158724870216) (lf 10134560903) (lf 10134560903)) (node (lf 12101532535098123534404) (lf 140749300826160) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 68726792478797) (lf 3309929)) (node (node (lf 1243039678253408260) (lf 1135023662652096576) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 131405532684431) (lf 114360618287146) (lf 131405532684431) (lf 131405532684431)) (lf 16846332147) (lf 138549404860446)) (node (node (lf 15637815463) (lf 5239505895649074839560) (lf 15637815463) (lf 15637815463)) (node (lf 6510288921) (lf 8781713133058793504830) (lf 6510288921) (lf 6510288921)) (lf 16577847487) (lf 138550008840216)) (node (node (lf 67624059232307) (lf 140751448145932) (lf 67624059232307) (lf 67624059232307)) (lf 1990851) (lf 3277107) (lf 1135009369000722462))) (node (node (node (lf 1138699) (lf 15033368672) (lf 1138699) (lf 1138699)) (node (lf 8560262142083443769480) (lf 1062957274937262148) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057627309) (lf 3309941)) (node (node (lf 3959676955) (lf 1135030259722158176) (lf 3959676955) (lf 3959676955)) (node (lf 1008921229322191048) (lf 1153055656434892842) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16443662549) (lf 16913031292)) (node (node (lf 1342104577679573002) (lf 1062937482117349384) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1728715) (lf 1153051262549065832) (lf 1728715) (lf 1728715)) (lf 3285391) (lf 8053506072)) (node (node (lf 173727132655674) (lf 936842190511226894) (lf 173727132655674) (lf 173727132655674)) (lf 16443613413) (lf 3522881) (lf 131949449314334)))) (node (node (node (node (lf 1597575) (lf 12482723894) (lf 1597575) (lf 1597575)) (node (lf 1663171) (lf 17180360724) (lf 1663171) (lf 1663171)) (lf 62129454227529) (lf 3440975)) (node (node (lf 11610988677) (lf 900822184887844922) (lf 11610988677) (lf 11610988677)) (node (lf 12249052438445024641036) (lf 1153018272636338212) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 62129856946225) (lf 1597464)) (node (node (lf 352291) (lf 116012436717604) (lf 352291) (lf 352291)) (node (lf 118761551708356) (lf 140749434224690) (lf 118761551708356) (lf 118761551708356)) (lf 8255266875) (lf 1080976073842098252)) (node (node (lf 8707655931444491223180) (lf 1098992667415445512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 193520556818524) (lf 3473689) (lf 112158239719448))) (node (node (node (lf 11074084997) (lf 12483231802) (lf 11074084997) (lf 11074084997)) (node (lf 1630279) (lf 855777398426681386) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 3473761)) (node (node (lf 149534520999944) (lf 1135009369001230394) (lf 149534520999944) (lf 149534520999944)) (node (lf 1062962225558880396) (lf 936845490656772134) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141303419347121) (lf 102265520603166)) (node (node (lf 1368103) (lf 140751649767472) (lf 1368103) (lf 1368103)) (node (lf 1728711) (lf 1062977062656868412) (lf 1728711) (lf 1728711)) (lf 141304224719085) (lf 245784)) (node (node (lf 2007205) (lf 936842190377009164) (lf 2007205) (lf 2007205)) (lf 1892581) (lf 3211559) (lf 16912449566))) (node (node (node (lf 11208351879) (lf 113263388508236) (lf 11208351879) (lf 11208351879)) (node (lf 114912455614661) (lf 104464342564924) (lf 114912455614661) (lf 114912455614661)) (lf 13429788193594314408036) (lf 3244397)) (node (node (lf 2080563219) (lf 9298077857433082495048) (lf 2080563219) (lf 2080563219)) (node (lf 1071971074416623758) (lf 936853187506716714) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2007157) (lf 123158389948512)) (node (node (lf 1450149) (lf 720654014831771656) (lf 1450149) (lf 1450149)) (node (lf 15101272277) (lf 1062963874422947908) (lf 15101272277) (lf 15101272277)) (lf 140753999085758) (lf 13422362648)) (node (node (lf 94905178124558541550665754) (lf 792721504877281294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852597349) (lf 3424567) (lf 123151745286174))) (node (node (node (lf 9597722763) (lf 16912449656) (lf 9597722763) (lf 9597722763)) (node (lf 7181279307) (lf 130855843659886) (lf 7181279307) (lf 7181279307)) (lf 9298240007368016167116) (lf 3424633)) (node (node (lf 1269899) (lf 114358336774152) (lf 1269899) (lf 1269899)) (node (lf 1080987069898653896) (lf 140749300006960) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16443547861) (lf 123158389325878)) (node (node (lf 129205167038635) (lf 936838891573641224) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663131) (lf 1153055660864077932) (lf 1663131) (lf 1663131)) (lf 3350935) (lf 927843783054671896)) (node (node (lf 1564735) (lf 114358739238926) (lf 1564735) (lf 1564735)) (lf 15369543845) (lf 3293509) (lf 1409088))))) (node (node (node (node (node (lf 155659) (lf 16107536496) (lf 155659) (lf 155659)) (node (lf 1564858) (lf 936856484162600974) (lf 1564858) (lf 1564858)) (lf 7449927751) (lf 3457353)) (node (node (lf 11476787339) (lf 109955995140150) (lf 11476787339) (lf 11476787339)) (node (lf 15772262603) (lf 1099005863165591656) (lf 15772262603) (lf 15772262603)) (lf 1957999) (lf 3219847)) (node (node (lf 10738679948) (lf 116012436520972) (lf 10738679948) (lf 10738679948)) (node (lf 1745107) (lf 1153029268558086192) (lf 1745107) (lf 1745107)) (lf 2023655) (lf 109962102112320)) (node (node (lf 97318390292621) (lf 1153018270757289992) (lf 97318390292621) (lf 97318390292621)) (lf 8389402717) (lf 3293453) (lf 1135009369000722456))) (node (node (node (lf 7158066364012550996100) (lf 14227767350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97926681079912863791333380) (lf 140753326931988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257865) (lf 3424597)) (node (node (lf 2080497671) (lf 7822320309438543102010) (lf 2080497671) (lf 2080497671)) (node (lf 130306155323595) (lf 936856485638996004) (lf 130306155323595) (lf 130306155323595)) (lf 1657386792662138928) (lf 109964249595928)) (node (node (lf 1466531) (lf 950363986388828202) (lf 1466531) (lf 1466531)) (node (lf 729111) (lf 1153049059901898802) (lf 729111) (lf 729111)) (lf 2056435) (lf 1008922877850550356)) (node (node (lf 167133284139057) (lf 1153055654153191432) (lf 167133284139057) (lf 167133284139057)) (lf 141302345375905) (lf 3440927) (lf 1080980466318344216))) (node (node (node (lf 1006706695) (lf 14227767360) (lf 1006706695) (lf 1006706695)) (node (lf 13490512007) (lf 96767761154096) (lf 13490512007) (lf 13490512007)) (lf 16040943819) (lf 3195235)) (node (node (lf 3422724115) (lf 112158239719488) (lf 3422724115) (lf 3422724115)) (node (lf 12322920488879339945998) (lf 936853187238281254) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9445818464107210014896) (lf 112161125400606)) (node (node (lf 126455045701766) (lf 116012436979780) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777753) (lf 936856487383826494) (lf 1777753) (lf 1777753)) (lf 17249034479) (lf 113254932398104)) (node (node (lf 11437512780695877238806) (lf 140746884087820) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1925351) (lf 3244331) (lf 116553870131230))) (node (node (node (lf 1122313) (lf 138552156323916) (lf 1122313) (lf 1122313)) (node (lf 128106595131529) (lf 134151156957244) (lf 128106595131529) (lf 128106595131529)) (lf 132507057873069) (lf 3441009)) (node (node (lf 1261021641035644936) (lf 9298167931624653324364) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 132505178595529) (lf 1153029268155433002) (lf 132505178595529) (lf 132505178595529)) (lf 68727597867093) (lf 13423370312)) (node (node (lf 15637717129) (lf 114358336258056) (lf 15637717129) (lf 15637717129)) (node (lf 761883) (lf 1062977069367787624) (lf 761883) (lf 761883)) (lf 141304224686305) (lf 16107044888)) (node (node (lf 138001528610987) (lf 1044923084010487822) (lf 138001528610987) (lf 138001528610987)) (lf 7852564549) (lf 3277117) (lf 1135019264605519902)))) (node (node (node (node (lf 1138821) (lf 954865387127341114) (lf 1138821) (lf 1138821)) (node (lf 175926223028272) (lf 1071971070053826574) (lf 175926223028272) (lf 175926223028272)) (lf 16040911047) (lf 3375437)) (node (node (lf 7453250302387237781643) (lf 131948912050230) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8634004080183119200394) (lf 140753327358060) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175194343) (lf 3441021)) (node (node (lf 10551960982613777399830) (lf 140751649488910) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1744981) (lf 1098992670099800112) (lf 1744981) (lf 1744981)) (lf 1693419988264583256) (lf 1008916280780783688)) (node (node (lf 130303739125901) (lf 140746615652360) (lf 130303739125901) (lf 130303739125901)) (lf 794719) (lf 3490065) (lf 927851479636181016))) (node (node (node (lf 4630585349) (lf 16912449590) (lf 4630585349) (lf 4630585349)) (node (lf 112713432342661) (lf 1098968479770247204) (lf 112713432342661) (lf 112713432342661)) (lf 1080992019110461640) (lf 3424599)) (node (node (lf 113259295359110) (lf 7822338323837052616762) (lf 113259295359110) (lf 113259295359110)) (node (lf 130306155323589) (lf 1071971071530221604) (lf 130306155323589) (lf 130306155323589)) (lf 132507192074449) (lf 131948912074776)) (node (node (lf 1315106069256880132) (lf 1062965521945559082) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 974919) (lf 140750239547452) (lf 974919) (lf 974919)) (lf 16846250171) (lf 1080987068958376032)) (node (node (lf 11289668611578869858322) (lf 792721504743063564) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 140752589553824) (lf 3178789) (lf 524318))) (node (node (node (lf 2617434119) (lf 16912449600) (lf 2617434119) (lf 2617434119)) (node (lf 40136939708425) (lf 1044931881311469616) (lf 40136939708425) (lf 40136939708425)) (lf 1941613) (lf 3178857)) (node (node (lf 46730922074117) (lf 1135020364117164096) (lf 46730922074117) (lf 46730922074117)) (node (lf 131405666967695) (lf 1153018273038991402) (lf 131405666967695) (lf 131405666967695)) (lf 7852679219) (lf 131954482479134)) (node (node (lf 15637733541) (lf 140753059340392) (lf 15637733541) (lf 15637733541)) (node (lf 5973385241) (lf 8707908142365311565886) (lf 5973385241) (lf 5973385241)) (lf 17248936127) (lf 1409048)) (node (node (lf 34638710399019) (lf 1153029266142167052) (lf 34638710399019) (lf 34638710399019)) (lf 1990891) (lf 3162419) (lf 918836583665713182))) (node (node (node (lf 9740205143286557491204) (lf 131955623329876) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7969930299079227113608) (lf 1071961175657136190) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507057823917) (lf 3539313)) (node (node (lf 1269787) (lf 1080977168320561230) (lf 1269787) (lf 1269787)) (node (lf 132506252353741) (lf 1153049059365027882) (lf 132506252353741) (lf 132506252353741)) (lf 13724936101522781798484) (lf 16107724912)) (node (node (lf 1908873) (lf 87970057519112) (lf 1908873) (lf 1908873)) (node (lf 614427) (lf 1099008065410072684) (lf 614427) (lf 614427)) (lf 3219847) (lf 116553870131224)) (node (node (lf 1126004372998013082) (lf 140748226936846) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16443580645) (lf 3440961) (lf 1008922871206674462)))) (node (node (node (node (lf 1138823) (lf 1080980470345105492) (lf 1138823) (lf 1138823)) (node (lf 614467) (lf 1153055654555844622) (lf 614467) (lf 614467)) (lf 1908841) (lf 3490125)) (node (node (lf 1207006482449645572) (lf 1135020364117164086) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 51132458639373) (lf 936842191987621924) (lf 51132458639373) (lf 51132458639373)) (lf 1080995317913796814) (lf 3383707)) (node (node (lf 1835169) (lf 17181179999) (lf 1835169) (lf 1835169)) (node (lf 102762089264516544363790356) (lf 1153052358302613552) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056315) (lf 1135017070347386952)) (node (node (lf 130303739076749) (lf 1044949471886901256) (lf 130303739076749) (lf 130303739076749)) (lf 1585320401457348696) (lf 3293461) (lf 1135017065582231576))) (node (node (node (lf 4630683653) (lf 116560715481146) (lf 4630683653) (lf 4630683653)) (node (lf 8412634141899923931268) (lf 792727003643379754) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315742763) (lf 3375457)) (node (node (lf 3288457229) (lf 927843785873408058) (lf 3288457229) (lf 3288457229)) (node (lf 1062963875027697860) (lf 1153051257985663012) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 141303419347177) (lf 1597470)) (node (node (lf 1876133) (lf 950367285326413872) (lf 1876133) (lf 1876133)) (node (lf 1777875) (lf 127557308317756) (lf 1777875) (lf 1777875)) (lf 14020088513050675216444) (lf 131954482544752)) (node (node (lf 1089973376418857106) (lf 936838891842076684) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 942183) (lf 3309861) (lf 15033171998))) (node (node (node (lf 11208302727) (lf 131954818023496) (lf 11208302727) (lf 11208302727)) (node (lf 12101460469257547055112) (lf 97867272781874) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 62129722662989) (lf 3342697)) (node (node (lf 1677910035) (lf 123153356161088) (lf 1677910035) (lf 1677910035)) (node (lf 1071971074416656582) (lf 1044928579018129450) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16443662515) (lf 138551552344094)) (node (node (lf 1368201) (lf 720652915320127496) (lf 1368201) (lf 1368201)) (node (lf 8120901705) (lf 1153051259730493502) (lf 8120901705) (lf 8120901705)) (lf 140754267586798) (lf 442392)) (node (node (lf 33539064422427) (lf 1153049057351761932) (lf 33539064422427) (lf 33539064422427)) (lf 8929278100447367282850) (lf 3309875) (lf 112155286831134))) (node (node (node (lf 1006739467) (lf 138553498501216) (lf 1006739467) (lf 1006739467)) (node (lf 8560262142083443753096) (lf 140750643003460) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127590573) (lf 3252619)) (node (node (lf 3959644179) (lf 1135039055815180400) (lf 3959644179) (lf 3959644179)) (node (lf 1080978823360118984) (lf 936846590839504944) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 139104664461525) (lf 102265520603190)) (node (node (lf 1342130966965346338) (lf 1071944681372106760) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 2056403) (lf 1153052362060709992) (lf 2056403) (lf 2056403)) (lf 3293443) (lf 138546787041304)) (node (node (lf 1423205656265465914) (lf 1153014972625010702) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 15906676933) (lf 3547567) (lf 138546787581982)))) (node (node (node (node (lf 1204363) (lf 524342) (lf 1204363) (lf 1204363)) (node (lf 1613893) (lf 114361960480788) (lf 1613893) (lf 1613893)) (lf 66528037642313) (lf 3457359)) (node (node (lf 13758734477) (lf 927843783054721082) (lf 13758734477) (lf 13758734477)) (node (lf 12249124496039062568972) (lf 114360215633956) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 62129856913457) (lf 10939187224)) (node (node (lf 417827) (lf 950352991003951142) (lf 417827) (lf 417827)) (node (lf 134154915848402) (lf 8560145031993947045938) (lf 134154915848402) (lf 134154915848402)) (lf 2072827) (lf 112163273244748)) (node (node (lf 1062944631225090188) (lf 140751448113160) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 193520556818520) (lf 3490073) (lf 1135019264605519896))) (node (node (node (lf 13221568645) (lf 138550948364346) (lf 13221568645) (lf 13221568645)) (node (lf 5302198343) (lf 114360619106346) (lf 5302198343) (lf 5302198343)) (lf 16846266603) (lf 3490145)) (node (node (lf 149536802717708) (lf 954873077803057216) (lf 149536802717708) (lf 149536802717708)) (node (lf 1062963875027648652) (lf 1153018272770555942) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 132507057660081) (lf 4295254046)) (node (node (lf 1324087979878400006) (lf 129756532932668) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 2023635) (lf 140753058463804) (lf 2023635) (lf 2023635)) (lf 140754468946164) (lf 102258473943064)) (node (node (lf 16376021156) (lf 936845488911941644) (lf 16376021156) (lf 16376021156)) (lf 1925349) (lf 3227943) (lf 102258474139678))) (node (node (node (lf 13355835527) (lf 116561923440716) (lf 13355835527) (lf 13355835527)) (node (lf 128107132035271) (lf 13959954492) (lf 128107132035271) (lf 128107132035271)) (lf 13429734148749317144652) (lf 3309933)) (node (node (lf 2080563207) (lf 9298086864632337252424) (lf 2080563207) (lf 2080563207)) (node (lf 1071970524325265550) (lf 8560145027595900534826) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 68727597867123) (lf 131952938975299)) (node (node (lf 11879620745) (lf 6051171642093026263048) (lf 11879620745) (lf 11879620745)) (node (lf 14564368585) (lf 1071971073677705284) (lf 14564368585) (lf 14564368585)) (lf 137455464202430) (lf 13690830872)) (node (node (lf 94905178124558541550600218) (lf 801728704132038670) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7047258181) (lf 3506487) (lf 8053587998))) (node (node (node (lf 10403029131) (lf 102258876825654) (lf 10403029131) (lf 10403029131)) (node (lf 5167996939) (lf 134154378543220) (lf 5167996939) (lf 5167996939)) (lf 9298240007368016167084) (lf 3449251)) (node (node (lf 1532059) (lf 116012436488200) (lf 1532059) (lf 1532059)) (node (lf 1728595) (lf 8560145030894435418160) (lf 1728595) (lf 1728595)) (lf 1135041812513980628) (lf 138551552344118)) (node (node (lf 1053944578930204834) (lf 1153011673687425032) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 2056347) (lf 1153055660998295662) (lf 2056347) (lf 2056347)) (lf 3547567) (lf 954865381221548056)) (node (node (lf 35738356244535) (lf 1062927584633257998) (lf 35738356244535) (lf 35738356244535)) (lf 1892455) (lf 3342661) (lf 13423181896))))) (node (node (node (node (node (lf 548875) (lf 1409144) (lf 548875) (lf 548875)) (node (lf 35738356260913) (lf 1153029266276384782) (lf 35738356260913) (lf 35738356260913)) (lf 7449927719) (lf 3490121)) (node (node (lf 13624270987) (lf 112155286831158) (lf 13624270987) (lf 13624270987)) (node (lf 13758980235) (lf 140753058922600) (lf 13758980235) (lf 13758980235)) (lf 1648379043718709350) (lf 3375485)) (node (node (lf 1261708) (lf 140751649472524) (lf 1261708) (lf 1261708)) (node (lf 1728707) (lf 1044949474571255856) (lf 1728707) (lf 1728707)) (lf 66528440393833) (lf 109964249595968)) (node (node (lf 130304007577771) (lf 936846588155150344) (lf 130304007577771) (lf 130304007577771)) (lf 6241820749) (lf 3375377) (lf 112155286831128))) (node (node (node (lf 1089541) (lf 15033172022) (lf 1089541) (lf 1089541)) (node (lf 97926681115941660810297348) (lf 792723705108496420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175145189) (lf 3473749)) (node (node (lf 5301854223) (lf 900822188109135930) (lf 5301854223) (lf 5301854223)) (node (lf 114912724082829) (lf 1153029267752779812) (lf 114912724082829) (lf 114912724082829)) (lf 1657386792527921200) (lf 116561319460888)) (node (node (lf 1351717) (lf 950367284923760682) (lf 1351717) (lf 1351717)) (node (lf 680007) (lf 114361960480828) (lf 680007) (lf 680007)) (lf 2056427) (lf 1080980471888609364)) (node (node (lf 16174686381) (lf 720654015100207116) (lf 16174686381) (lf 16174686381)) (lf 140752589619408) (lf 3473695) (lf 1409054))) (node (node (node (lf 2617319431) (lf 15033172032) (lf 2617319431) (lf 2617319431)) (node (lf 15503843527) (lf 855780696961564720) (lf 15503843527) (lf 15503843527)) (lf 16040943787) (lf 3228003)) (node (node (lf 82814444134824463330082835) (lf 1135019264605519936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12322920488879339913230) (lf 936856485773213734) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8892402629997261095088) (lf 112163272884254)) (node (node (lf 11879637157) (lf 129756331606111) (lf 11879637157) (lf 11879637157)) (node (lf 6510288981) (lf 1044949475510779966) (lf 6510288981) (lf 6510288981)) (lf 17249034431) (lf 116553869934616)) (node (node (lf 11437512784544503480342) (lf 936853185493450764) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1990887) (lf 3326251) (lf 123151745204254))) (node (node (node (lf 1677795335) (lf 116562057658446) (lf 1677795335) (lf 1677795335)) (node (lf 128107668971721) (lf 17181179964) (lf 128107668971721) (lf 128107668971721)) (lf 139104127639725) (lf 3457393)) (node (node (lf 1261056275853262868) (lf 1080976068808933452) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 132506252353743) (lf 1044949474168602666) (lf 132506252353743) (lf 132506252353743)) (lf 66528306045013) (lf 13691805772)) (node (node (lf 1450121) (lf 738678308946083848) (lf 1450121) (lf 1450121)) (node (lf 680011) (lf 1071984268622545000) (lf 680011) (lf 680011)) (lf 141304157569248) (lf 983064)) (node (node (lf 855786745484361882) (lf 1062937482520002574) (lf 855786745484361882) (lf 855786745484361882)) (lf 7852564517) (lf 3350935) (lf 954876376337989662)))) (node (node (node (node (lf 1204357) (lf 927851485944463432) (lf 1204357) (lf 1204357)) (node (lf 1597507) (lf 140751448162318) (lf 1597507) (lf 1597507)) (lf 16040911015) (lf 3391821)) (node (node (lf 1155085) (lf 138546787123254) (lf 1155085) (lf 1155085)) (node (lf 1679437) (lf 1099009161700474990) (lf 1679437) (lf 1679437)) (lf 16175194319) (lf 3473789)) (node (node (lf 10551960982613777399822) (lf 116009885581332) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 64327672045589) (lf 140751448440880) (lf 64327672045589) (lf 64327672045589)) (lf 13872496543863466164312) (lf 1080973874818842696)) (node (node (lf 97318390243469) (lf 936853185225015304) (lf 97318390243469) (lf 97318390243469)) (lf 778319) (lf 3522833) (lf 954873077803057176))) (node (node (node (lf 2483134469) (lf 12482773050) (lf 2483134469) (lf 2483134469)) (node (lf 117111478853765) (lf 140748495519780) (lf 117111478853765) (lf 117111478853765)) (lf 1925227) (lf 3359067)) (node (node (lf 13825597578) (lf 8855355991966666555450) (lf 13825597578) (lf 13825597578)) (node (lf 114912724033677) (lf 1098992669294493732) (lf 114912724033677) (lf 114912724033677)) (lf 141303419363537) (lf 131954482479128)) (node (node (lf 1315106069256880132) (lf 1071972721200316458) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 581655) (lf 114362363183164) (lf 581655) (lf 581655)) (lf 2072701) (lf 123158389522528)) (node (node (lf 11289920813158002606098) (lf 87970325954572) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 843877) (lf 3195173) (lf 13422362654))) (node (node (node (lf 4765048839) (lf 112163608428616) (lf 4765048839) (lf 4765048839)) (node (lf 57729259986953) (lf 1062946279820984368) (lf 57729259986953) (lf 57729259986953)) (lf 68727060930667) (lf 3211625)) (node (node (lf 1243006692703223812) (lf 1080980466318344256) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 113813078204559) (lf 8707664936990316838954) (lf 113813078204559) (lf 113813078204559)) (lf 111830139851395719213236274) (lf 10939727902)) (node (node (lf 1450151) (lf 140753327775852) (lf 1450151) (lf 1450151)) (node (lf 6510288969) (lf 8781695118660283990078) (lf 6510288969) (lf 6510288969)) (lf 16846348479) (lf 113261241024536)) (node (node (lf 33539064487979) (lf 1044949472155336716) (lf 33539064487979) (lf 33539064487979)) (lf 1925315) (lf 3195187) (lf 954865381221548062))) (node (node (node (lf 13490004103) (lf 14228062292) (lf 13490004103) (lf 13490004103)) (node (lf 8560226109437932765320) (lf 140750240350270) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104396091597) (lf 3359091)) (node (node (lf 2080595987) (lf 1008922872817385556) (lf 2080595987) (lf 2080595987)) (node (lf 132506252353737) (lf 1153051258388316202) (lf 132506252353737) (lf 132506252353737)) (lf 139104664576213) (lf 1597560)) (node (node (lf 1044931881714614408) (lf 855771899257929736) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1007643) (lf 140753327751276) (lf 1007643) (lf 1007643)) (lf 3227907) (lf 123151745204248)) (node (node (lf 1126002723126591642) (lf 1153011674090078222) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15638241477) (lf 3473729) (lf 1135023662652096542)))) (node (node (node (node (lf 1204359) (lf 1080987067414872160) (lf 1204359) (lf 1204359)) (node (lf 1614019) (lf 13959954452) (lf 1614019) (lf 1614019)) (lf 62129454243913) (lf 3359055)) (node (node (lf 11610988683) (lf 1135023662652096566) (lf 11610988683) (lf 11610988683)) (node (lf 59928551661581) (lf 1153014974101405732) (lf 59928551661581) (lf 59928551661581)) (lf 1974385) (lf 13087211555)) (node (node (lf 303139) (lf 950352990869733412) (lf 303139) (lf 303139)) (node (lf 102762974726248130400632852) (lf 1153055656837546032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615675) (lf 954875284275494988)) (node (node (lf 792728653582860428) (lf 1062963870396416008) (lf 792728653582860428) (lf 792728653582860428)) (lf 1585320401457348696) (lf 3375385) (lf 927853678659469336))) (node (node (node (lf 4630814725) (lf 123157785346106) (lf 4630814725) (lf 4630814725)) (node (lf 8412670170696942895236) (lf 801734202898137130) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449960491) (lf 3408225)) (node (node (lf 3288457225) (lf 9298113878533520130106) (lf 3288457225) (lf 3288457225)) (node (lf 936861435992506508) (lf 1153052357497307172) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507057856689) (lf 10939187230)) (node (node (lf 11611185285) (lf 114361021128752) (lf 11611185285) (lf 11611185285)) (node (lf 1777863) (lf 129756331606076) (lf 1777863) (lf 1777863)) (lf 14020088513050138345532) (lf 1135039060579942512)) (node (node (lf 1466533) (lf 1153011673955860492) (lf 1466533) (lf 1466533)) (lf 942187) (lf 3326245) (lf 16107044894))) (node (node (node (lf 13355786375) (lf 13422755912) (lf 13355786375) (lf 13355786375)) (node (lf 12101532535098123534344) (lf 855781796473192498) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 68727060930637) (lf 3178861)) (node (node (lf 2080579607) (lf 1135039055815114816) (lf 2080579607) (lf 2080579607)) (node (lf 936862535504150670) (lf 1062942977796046890) (lf 936862535504150670) (lf 936862535504150670)) (lf 16577880243) (lf 1597612)) (node (node (lf 1908903) (lf 936825697433911304) (lf 1908903) (lf 1908903)) (node (lf 5973286937) (lf 1153052359242137662) (lf 5973286937) (lf 5973286937)) (lf 140754267586750) (lf 12482723864)) (node (node (lf 67624059232299) (lf 1153052355886694412) (lf 67624059232299) (lf 67624059232299)) (lf 1876069) (lf 3359031) (lf 113254932676638))) (node (node (node (lf 2885787659) (lf 16107110512) (lf 2885787659) (lf 2885787659)) (node (lf 1663051) (lf 127557308776552) (lf 1663051) (lf 1663051)) (lf 130307497500845) (lf 3375481)) (node (node (lf 3959644171) (lf 116009886015530) (lf 3959644171) (lf 3959644171)) (node (lf 1080987069898670284) (lf 114361020940336) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16980549861) (lf 107214866432054)) (node (node (lf 1342130965958639626) (lf 1098966279136378888) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1728667) (lf 1153055660595642472) (lf 1728667) (lf 1728667)) (lf 3318163) (lf 900822184887795736)) (node (node (lf 173731159187514) (lf 936845489046159374) (lf 173731159187514) (lf 173731159187514)) (lf 15906676901) (lf 3195205) (lf 1409078)))) (node (node (node (node (lf 1335435) (lf 13422362678) (lf 1335435) (lf 1335435)) (node (lf 46734412161093) (lf 114362363183124) (lf 46734412161093) (lf 46734412161093)) (lf 13282196226605860044900) (lf 3539279)) (node (node (lf 918828891447050372) (lf 954865381221597242) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12249124504285601153036) (lf 1062939679261163556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129722695729) (lf 13086670872)) (node (node (lf 1351843) (lf 950356289807319082) (lf 1351843) (lf 1351843)) (node (lf 134154714497220) (lf 8707718984583891894322) (lf 134154714497220) (lf 134154714497220)) (lf 16980599027) (lf 1135019269370642508)) (node (node (lf 1062946280693858444) (lf 9003056017858387312648) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 141302345441489) (lf 3522841) (lf 954876376337989656))) (node (node (node (lf 13221601413) (lf 13422362688) (lf 13221601413) (lf 13221601413)) (node (lf 98531217785703672605851654) (lf 1062942981286101034) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726091) (lf 3514795)) (node (node (lf 149536802717704) (lf 1080973869248479296) (lf 149536802717704) (lf 149536802717704)) (node (lf 1695823) (lf 114360349851686) (lf 1695823) (lf 1695823)) (lf 141303419314385) (lf 10939269150)) (node (node (lf 1324114369164140578) (lf 17181597756) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1728663) (lf 1071986461069115452) (lf 1728663) (lf 1728663)) (lf 140754468946156) (lf 4295213080)) (node (node (lf 11437260579116744491030) (lf 1153018271025725452) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1990885) (lf 3326247) (lf 4295409694))) (node (node (node (lf 11208417415) (lf 123158993305676) (lf 11208417415) (lf 11208417415)) (node (lf 119311039013061) (lf 127554087092284) (lf 119311039013061) (lf 119311039013061)) (lf 13429788191944845590604) (lf 3342701)) (node (node (lf 3691241495) (lf 8265096218100487585864) (lf 3691241495) (lf 3691241495)) (node (lf 123709085573325) (lf 8707718980185845383210) (lf 123709085573325) (lf 123709085573325)) (lf 66528306159701) (lf 13087637624)) (node (node (lf 15637815461) (lf 6272532570977943535624) (lf 15637815461) (lf 15637815461)) (node (lf 15101272265) (lf 140751448604740) (lf 15101272265) (lf 15101272265)) (lf 17249050865) (lf 13825064984)) (node (node (lf 94905178124557991190806554) (lf 87970460172302) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7047258149) (lf 3359035) (lf 138546787123230))) (node (node (node (lf 11476770955) (lf 918836583665713206) (lf 11476770955) (lf 11476770955)) (node (lf 7181295691) (lf 17181573280) (lf 7181295691) (lf 7181295691)) (lf 8855504637150434525356) (lf 3506553)) (node (node (lf 12550627467) (lf 114358336872456) (lf 12550627467) (lf 12550627467)) (node (lf 696403) (lf 8707718983484380266544) (lf 696403) (lf 696403)) (lf 2023543) (lf 102265520652346)) (node (node (lf 1053936882281627786) (lf 936839991085285384) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 137453047988378) (lf 3293449) (lf 1008908577555300376)) (node (node (lf 35738356244511) (lf 140747018305550) (lf 35738356244511) (lf 35738356244511)) (lf 7449944167) (lf 3293511) (lf 13691617356))))))
set_option maxRecDepth 524288 in
private def p19099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8cc1fa824b132e108c210853109be000c4ce404d800a25ec08b81b913360f9c4b28033025e16c433a85830cb626240948125077e0f341e984cb09b205a40a7899512fe26742588181132e0134297847b08fa0a3c0c381930b990136092812912ca26240dc899b077e0f341e984cb09b205a44ca814f12fe26740c08997000a25ec08b83e7006604bc2d886750cb612c42d986630ce2178c2c185ad0d0617042dc81ab09da11844ab81f70b960254147847f030e26040eb81cd03aa01322e5c07300ee1742230c31117050606002897b022e0f9c019812f0b6219d432d84030b66198c33885af0d0a193c47e853109da0c34188899308c2000c4ab803f04720a3c22f807d086a26040a1c1850301000e002897b022e00cc09785b10cea196c25d89990806178c2c185ad0d06190c2dc81f703f2050c00180010772114404a4143800a25ec08b814303fa1b72230c42108c2092c1478230897712645f644b1800a25ec1f38497096212ec2e545cd92ae2f244c045cb9332265c2988bec876f045c03c8173076b171409fc6750b6204ba094c98302520ed40e48125000a25ec09f814502ae103c4ca899907be12742e5898103c226241db898e8b9700144bd8117086e05d42e286750b6204aa09fc1c9000a25ec02d8961131204fc2d685b10d0619d42e085e30ca2260421cc0790ba50ed60948983024a00144bd8117076a10e40c189810b960f1c26a81451336016c1f3896100f204ac4c485ad0d0617042e981cd040a263a2e5c3b5024a10e40c18981036a005c0a2813f02ae0ff420785ad132a2664341849d086e19842434439824a0f141e68145002e06d21dbc13f040e06962d785cb03490ed60928015003a05141e381b4825304a434185ad027f00144bd813f0372266a187c03312c904fe08b83e7025504a64bf8125000a25ec08b81b912ca26244cd8bdd0b9a26045ea81cd131e26742a68999080e10dc5d6404d800a25ec08b8033025216cc331867107ce23fc47d83b502ee0ecc1db8439027e050427584ed009a140418781c306e217643458630876b00144bd83e7022e000403b814112ae0ed420184ed132a0c441f58b83932600fc5fc45cd800a25ec08b8989006604a42d886750cb60f9c5fe8447088217345c14bfd93062ff44ab80b512c202140c14bfd80fe060a5c1c99713322e0c5f6c43108b52f76002897b022e260c4b28033025216c433a85e312fe07245ea865113012f562e085b902ea05cc1d98001028119460e481e1131e081c0f945d3822e05ca2e8c183130115c624b847a8adb045c094456b805e056e08b83df025d052633a8650800b05240db8987026200142e285710ba215ac0e4856c800b25fc0b189950806056c4c085d3000a07242b54005823605d40b983b7000200140a08bcf03612eb608d85b90b82050400081768dbb15344c7467397aa263a324c6950ced174e0ad898102362f740e789888b9f17142de8bbc8b9b14c44cb45698ad200222b5c15b130206dc4c48bad130d056e0ad84470ad5056e0a4897f0232058c4ca815b1306266424e8131037606dc4c4899b130e0f6c266856b0882265c26385310dba2fb22b5c56b0262072408f817c8ad719cc2b5856c8ae719d42f1456d829225fc08c81bb1336259426680c5036115ae2b581bb133515ae0a4897f0b9e15b42dd811902c6265420181410096258404280030ba615cc32485cd0ad6178408f83db099a0ee4217817f031626244cb8bfb8a6207da224c44906fd2fe6186831113262fde10b82b304712fd6154837e97e71a0c2e64bf1840e07340f9459f81d215f62be859e8ce706dc4c3457789da03442bb867297df174433a85c497db10c41ff845b0772195c341864297d701741a14bd3933a10dc5e94be9842e08e232fc6630ce1172e34285ca8af715ec32f4be78d0616e22dec5710b792f9621a817497c711ec5f0c43d17bf10fc1bf45c9834a16e434185c897bb2f740ba8957086a06544cb4bdd80ee05ca5edc5bb0d0a170a5ecc44102fd06b606281ac97af03f40f543fb842e01041fd823497ab26745e9c54d1331165610b804107f608da2bbc5770b292f4634185c0979f16ec34285ce979b2e9408345858c6616125e5c35d063917e633a85f8979301dc04a4bc78cea16c25e2c05b01512f0e1f18033025d2f06225808b0301191e2b8864707712efe223817e89070d6c1d4448189020ef42414bbd8236012c0a04bbb8b0e02c634a85a0815f02bc00a80b08fe71fcc05388ec96fb2df45bb4bb9808e100c0a04b7d96f612645be4bb781f62ed6045837e9767021422081829763083433d867d0bd92ebe1d183a10aaa0de416a4bad839e1fe2302c6690c092eae0d1876497530c141ad8342974f0b7c14182d68a57111c24a42758a5a14ac1ea41438806050a137c275066e09ba221c44508860dfa5d2c0f901f600925d1c63717431a2c3114b9f8d1618da5cec2790535153e1a1854f06fd2e6e1af82e3173215341d34b9985c6090416d4b9784820b8c16b4b958a5215625c9c2e9074d2e46223818283d3168434a859683cf07a41be81e6971f0fb42164b8d88ce11d41ea4b8b86b214325c2c20117092e261c6834707020e625c3c38307352e1606f810c970726644cb849b13052e061c6835307390e561c6808186a60e5203ec07d01020dfa5bfc1170259) (ReplayFast.packedGroup 6 0x18b419942818c160a0211fc5ff047d031e2c880c6801315e4004456f8ade00221cbc38d072d30fe06f810d8722043261ec50117152e161c88b8483ab046c0ea40078246001a209c12308252ece0918bb29723103c295497b82462e42118c217046108de10b8236828b04840a2431f860a0c7a18dc30506350a3610d828c8467085c1194235842e08d20c1c123030505f6091817c82ff048c0bf4005800a25ea4c3c003130d06d609281b498330d7c60c4b9386be2e4a61dc56317d930e601e82b6986f00340554c35843e0952619c10b06da0b0a618c35301030e3404080e8985f0d4c6178b888b330a0c15c40818b3219f431c8080985f167c3204c2d81b2071a615c4f10915118e2318964985311ac27b8542984f08741364c1985d20ea2301cc190c05309634886158c7e1852314c6290d21172e11e8b9d04aa172c3074399871a0e62611c39101ae0432333c5ed0bde19f4334867b0cce1444252864989fe12142aa4617970603a22d0c3250b41148632486168a3f148428f83d4984319f43014c1f8a021442287c4150a1d3076047829e862b0bfc18a4c05872230122d0c391041a17a42f686950cfa168433d810d0662144260dc67b183319f43324575801218cc2ba46258722189260bc4f90639305606b80e68b3718142cd46298c7e18a22c7c5f50b1d2f6634a861681d7048c5ec40e581d60c940724c138aca2fb2608cb830bd911861828460981f08f412b4c098cd2199a255c39109551a26604868888fb07fc06b820908fa1742606c5d30bd52ffe5ff850c98170a0c1bf4c098d1619e2338c41d0ce21422603c1f1041130160868c0388fa0832600c2cd015d2ffe5d086788b730e341a883850b712f2e1828bca8baf1a542eb4bfd81fa040a315c6950c560cca4b2c5030a0a0f522f2c2010bca25925fdc62304192fe626d850c97db0bbc5efc35f074d17962d081f10bc92f762d084db0d2a19dc28645f38bea17ca30ec6690c392f5628e855697a701ac0744bc189f214f25dfc28305a92ebe1aa841d0a212eb6184837e8ce30cb412b463d85da0e9a1cbc34f072d17c62f485f10d2a18fc2d0863d0ce204322d5c5f50b55176e33e85da973f18e45c1c67d0b31266e291853c895712ac086462581ae04343128080932b0a0c4bfc48f05a9189631285a08bf7149c29283d48b5316a42fd820a863b0c1418e496581be174218cc305063123fe31f863c91f7035c2e846dd848a0d0a339c485094919c619283988ca3168434a86351701123628b81f10a69122e245848d07a9189634a86348c4718f42fdc63f0be1179634a85e90411176612082728b6316c429a45d38d161a222e8c39103fe03cc08645cd8c46172e34586008b8719f4312431785fe0d1c18b85c197462e222dcc535073216c65cf86888b3b029c05f45738c7e16a2258c63d0c7e19fa255c20908fb168434a85e8825b00dc096446184520c6a22fc35901d1104e03f8bbe8823104c2088342876b19fc1d8c63f0b390c3e2b985b0855711040be4239839207ca0eac437013d06060e482048287012c08b814302820ebc1d9812b004e027a0a1c1170b7216ec34186850b5a170c09583b1013d04fe02c8342825f0cdc19c8bae8253198c2f240c98a3a14f204fc07902ed0226044837e800f02140bf4003800a25ec1878007132e00144bd81b913360f9c00181c9022e04bc2d886750bc62fec4c4402797a216b2003c003004e03f400340278a52000a003c129024a00144bd88fd000e0a3c5fa800f1326255c1f48037004e027a061c6330bf5027e002897b022e025409f8582804f01cc03b8981030e2f62003c003039204a4002897b022e001c0c3819303da26044ab8077004e2f4c0bc4027800a25ec01781170b8a19d42d881b9013d001e09288fd000e11045da817e803b2f9c2d64007800e009c4c08003039204a400e81a8813f266c1f3812e803b00144bd8117096e12ac4ca8999013e10dc2d686830b8205d2003c01d00e6260400181c9025200144bd8117000e120425b84ab132a266421b81790b8a19d42d8830f013f00140ad897a800f04a40018981003a072404f8957000e06a4094409f91fa01f200ec981003a027c4ab401d800a25ec00181c90252045c01780770186120425b84ab132a26641ef801c818700144bd802f1312000c0e4812911fa14bc00380c317be11fa061c003039200144bd811707ae04bc026c5b10cea178c0fb400780ee00144bd802f022e12ac23584631332001c00ec437076a05e2007c2ab06fd001e002897b11fa0fa41ef8993132a2fd425b847e800706e44cd8965131204a4092804d000606d4002897b022e0f9c019812f0b66198c2c9812501860324068801d11fa003c0038980801f06140a18bc10891001e1888993000a25ec08b83e7006604bc2d886750bc6196c00383ef07ea26544cb853103ee12ec0e68672800f0c444c9830d0046003c002897b07ce08e45fc828f132e14c421a845e8007255c4b28989009a00144bd81170372266c1f38033025e16cc33185930b6219d42c185af0d0a193c2d686830c8604a40928169029e26544bf81b50806003c01180c301a20c34188899300060ef42178239046e0a3c12580950846001c26f83b880070c444c9830d080600144bd811707ce00cc09785b10cea160c2d786850c9e172c04a828f0472)) (q (ReplayFast.packedGroup 6 0x34961de81829a4701e40bb4d21886e05da661c3df093a0ffc661812a9a3f127468ec3ff0841346e0258d19880e050268bc4971a09345623483d49a27012c688c4030281343e042897a8383009c0bb41bf83820cc40df4d0d80562dfa003c441030e001a685c02f16fd0ebe1d783b308b9342603b81769a0f029c32c810e9a0b10ec23d468b86921a2a681c34f19a534061a7839c99b3016c66c4cff813a041a63ec355083a31f267ec17d030601fc0cf4cfb807a0fbc132823495072a24528849f150533e60c1819699eb0d4467a839c99ef302431d4cf599aa18ea679c24b085932ce1fa83f90a851bde1a88cb28deb1bd437b896499e3147429f4b298e5e10743864ae18032006c4b24add839e2b8256acadd03b2072c56a4add9652073c56e4cef8b1e1902676c2df074d31d62078c7499d709ac0b6826c99d30d441cc455b8ab2156c28285fa99cf0e0c1cc4ce5816e27b2671c35300d60e74670cb9f17c9337e32984208013002411345918b22108266ec121023e05ba020c04106350f3e1e483cf0929336e1de849499b30514282840f0ab9310e3168c4299af046408e81c499ab30242514cb7996e18da669c3850731166e2c980d086cf169c30e85a507220d9a12cc359083a01ac074859b04b10d9e053823d06660d9c1614cd1970608f40538c4681cf0d640734ccf86b23272666c0fd0209310e6218c3c97f314041ac8c3f0b4a18b45fc441188220512665c43f0519332601f831a998f145c29a4cc580f602b2661c4210bce16da09dc415027533061ef8b7f003a050265fc4790a7d32f623c82ba99770b3417b42c584f20b12238c4710a7d320e64185a48f1f0d2c1aa878e858f13941634bff88ae145c29b42c797fe0c4a089c2c702251a2e1c3821f0d15149e293855c99732f1c2c14267832e2ecc0cf425d84ce09741a14cb78c1e0a7a187c11b025907e618781f8996b03640734cb38a1a12c41cc4cb185ce0eb20c6c18d01d532be0bd83d4934f0bb41d6495b934e256c05c89da992f03f464b4cad8af61172655cbd102ed32a623782b4994f139428645fd8ba6168a004c5fd0011329622b829e99470b3417c42c798b20b1a650c07f02fd30ae61585549023086c1bf480f9022123c4074c9f89ca311264ec06b083a312a64dc44b011605fa64cc43b07a902660068098992f14a40f5409981322f3264ac0a70175324e053810a99232dfc2fe85b68923124c24883d4991f0fd411a4c8d8d0e14ca645c0a717851a2e189868b054132261c38b9d0d160c4a643c51706e132162d58680990718b4286499598de041a170c2e11329320612082d498ff0dac14f4c7d8c5a30841294c6988ae31a414c446b8d2223fc1cd446388d6118a63dc03f046531e61bd82b898ef08f4152431587020d1c10f831498eb016c0a2463f847a18fa339c0a1016e19cc16e4c3f840603cc61f4c738ac214f2638c51d0a8131be01f82348c530c4c314853298db2e0c6234257847a029c6238c2104ad31ae14f8c6986d614ca30bc617188d319e19780e88b870c4c2e18c4698cb0e4c08a4c63807a01c25fccbf90639315e07e852318ad3186028807098bf035c31fc0a70c7d3176294855698b7155c2aa81fb090a04441628c598c3a169a36ec0590db9315e29f853d06fe0fcc21f847e98ab0b342ae446186ba1182629c3310a19314620a8270989f0d6c60b4c4d86b60e9a317c62f0c9d312e5f283b5183d2e3e1f68b8f18930f1c27e45cd84b217341894c478b4a186c31f4c4597ca0ed461e4c27869a0bfc06b83910a0230f433b86790c562e8411d8c270625310e26d831c9883110c168828c98670d7460b4be581b203a25e1c23d058516462c8864e974700f41194b8797122e8c18946958162042a345c6130c4d04ee09d816e862b0c545d0863707311a1622b84a28d070fe411a424d8a020d3417f84e5071230f433b86790c562e8412683128cfb09e4161467b86da0b0a33ac40f028919be0e983708cd314742ac45ff8aea17fa331c3ef0469094e12985088cab18b432a8663043a136c18f466181d22e0c3304253865a094a331c41d0a25198631c839c8cb302c431a839c8cab3084316841d04a60cb428842c18a3a1552152c279058104d6152837e826704d40998be88c97015c1a1464584860f52321cbd90c1918fe1c78c328c670e345c345f1871a17c218bc381062d04b61f4812c89770f6425d42ab82460aaa04fc119013d06b608e81ac8c63046c5f245f5822e2f0a087c391021d04f608c813c873b0e341ce41af823a06ba0d8c11d0361050608c814082ef046c0bb4173823605ca0bcc11b02f105d608d8174844b084411242278422089a095c11702550b0e1c782c286270bfc189439b871a0e6a089c3910225042e1c8810a82230e4408842c7871e0b1a160c38f05810b161c782c4818f17d4063458d8c7e1632303c63f0c0d15be33a856e8b231a142c845f78d0a17da2d7c6850b5d18be34286588c2719a4309458b8cd2162a199c67d066518b633e867a8af31a2c2bc460f8d16183a267c695099d0dc634a83708bbf1a542ef45e78bce19522fec5e70bf90a063198280847f18cc11f457f8c6615fa2c9c6630b250ee634183b88ad31a0c2b4460b8d061982267c66f099d0ee632183b88bff192c1dc45918c8a0ee21b8c62f06e115e631883708667) (ReplayFast.packedGroup 6 0x2c7a231c7070e0a118c45f4259843e09621b5c36b0d2a237441e487d81ae21f246ec0d70ba235840f485a30b4a183c5d0862d1706039c46e81a310f1238e0d188e291bb03cc61d84fb172e35fc1c38bf9062202e40358b9d11b92fe61c380d706b21434189832d043e359c46e4b9798760d6c5fc8d7c8d2b0dac23e8d690d2921f62808201179e20ce2f6820c8d2b11f42ee881a8b87035c1ac8833106220d4053821f047a170a338c0a712c50dbe1b7810a8c0311f441c436b86d621322e6cbbb01790dae1b585cd0c02227c2728c3b1142115c1c58619113a19c40328c248ce30b8c44f835f184e21f2300cc3b0716035c0798517064e211417f84e51ae6168c08580a110860e2c5cb8277191a115c42445cd8716035c1ac8601113e226c272806b043e0c4c2e68621083a02c45ec88a10c7e13ec44e46018d2a21142728d730cf2180441f806b0ce2212234ac0d70716145c0798327108613ee2b1848f05ce32c409783a6864f0e44193436b9aaa08746ab84db07160d6427d8db71876228422b86950d1214341b586790c1e0a626dbc89b00d63096622887c89f7355c6aa821d09b60d640798517190a309422b84fb18762232193c279014e359c08583270af2168a27dcd55042e355c27984fb051e1a0c6378011020e0df4446848b8916158c6a4c2050ab130961c580d70a661a1c34880b10762042c07480b318491dfe0508b968d2b140443e46198716035c1ac80a70c320cb4344850d06de1a5433b4619814e09e41c58d6705860dbc6a48618876b0d64035841d01d20ed4191461781ae226c44e806b014e08f430b476f8a0214322f2c76f0bca1dfa413c8270ec52f3e3168b830bb6133c61e80e708be070c0e384cd018a2f3a413c847100635e44138db71ac6169461f88369b7f32e42b64c298abe14fc231c46318512f3e0d88bcf177136f627285dc9b7704c43fd4c2b86f6041a614c51d0abe30a4615853c9b7313ec18e4db78402209a6dac4f508ea1502238c51d0abe11c26d9c53f0a7a13bc5c64db192f6369460dc0fb06fd12861918c1b09410a9613c8bd906e20c9c1524daf86fa041a6ccc3bb1b310f261e083c9085936b616e84af05ad36ae03d8da89ae70e4407985171ae536a602880a8996732cc1184d8781f206d20efc11b023a077a4cac31f1796361c4ca4da786b60c743418d549b4b022c0c142a1823e048c0cb429d853a0d841504c85987a321461f4da3883a2da26a7cd4f0d1d14b66cf83f506fe14b423d466384c2198a6d0c0fd0a5207b26cfc3f5087e11ea338c3550ce1367601b83e91922089a6cdc44108f536661e2847a9b2f11040c14ce592f233945294d95814e0b0a6c9c195090136461de83cd09f9363e1a583590f49360e1fc803f17d10efe1df8d829b1b035c6494c2587160a846128532991b145c35c8c8c9b17064c2404d89826206626c3c3f307ea0c7a1dfc3bf079a11ea35cc3910d71237e1a5835511bd361627287608d131a242864d8387e613f266fc23d1acd012620080490426337a6c0c60f053535fe03588e09afb01ac4484d7b88ca0f526bcc11517f935de10f8b5e9ae7174c5d0838b069613941898d730a152e1e10f8b868a4f3414293847a976b14a45da81ec9aeb087418f4d73852214ca6b8c829187e20e21cacb9f072911f60f8847c9adf01fc0c28d648dbb0b8c1af8b9919020dcc14586dd015135b61c581f117fe35ae606820a9ad3136c2728d57106917661af82e30bb1300e60181108c9317b42f7862d1812143432484a28b4303cc0ff85a11ac1359e13c80a7021631641614d6598fe2c4a2eec20101ae311461e86770d0202c42f98d648ae7035c2ee85d7076215cc2f4845f1acb044405b820c9ac704c406c85010c5a176c61e81c309b606ac0de467f8716035c33b86790cfe02c430785d3076214cc22f836f06c602cc0854d6181e607fc6024c7f949e0e945844a2196da28841888b5a96572cac530436386c631fa6afca4517ab2bec1d28af696572d041d28b3683d307fc06b8c2303d2117a58fc56117a91a2634485329633026c0844adf81f6025c0824acf959e2b7c58f81cf16552b3e58c8ad703962b3a58cc1d9039a2c626aec3ef17d1321e66481088a170bfc1c385788647142c19185128d7303cc64346b78d6e1ae40124d5b8716087c1634d5989b6355e1ad831c988b0d646224c4b86b2312a5f2c3df0255133e1ac8c1e86070d645f240c78606031a140c301099d08fe10a82808427084c11f478f86b21e3a096c117025935561ad831a9aa716a40874d51872e18ec6a7cc09094d353605883910a2e1744079832b06e131061bf80871881190e32182989a97085c18d4bc384f22f0a5ffc1f117fd35262e985329a8f0d6c18c4d4589ca2dda6a1c34906aa1ca25b2cb65160e126c5b34d4186fa040a69fc6b1083a1a9237bc3830ded2ca6594872c83c7078c1bf4d3d99fa066269dc21b060e32de07e852306fd32a610b821b1951303e1c18279196e2e22301cc0f0c06129a69cc0a7022134de1b1836f0c492fde01f83f517ed0636092812303dd01fe03f818c977304645dc4577899a15da2bfc57f16fd34d603180249a6710dc0ba4d31899a06c209ec01d0279308e0798c228aff15fc2da4d2f886a05da696c0a7108534ae218845c9a53007468d466f83a219ba693c0471a31))) (q (q (ReplayFast.packedGroup 6 0x13ec079832b01be337c238874e8657147434e869f18510ca60d1841d0b410c06053875e858709e46ca42a5989e03760d880dd0ed109f61af82e3074d094e1aa836b0a4214320b8c3130c4e2e84302867904a503760d881711b0a0374109817103622eac3b0834b0eaa14041008221976214320b8cd5902e20c1410981b101ba355410e838b051e088413e80fd0a52041c1bf808f04ee08540fd8bab041a36042f5427d87161dec3c08279014e115c14c860d0c2602c45ec868f058614cc197836e844307c40ff848d181a082210ac529176a07b4105c44b0519037661d80dc82e3356406e835f1a960c14109838b036213ec0b88d571b7213cc10580fd0a520dfc0c682890922259436e420b8d421e0424881a30ed62e6410080df0142300a0b8c0f303fe123434380b11a9a09dc3bf810e81bb084c0d880dd02e21d6a0efc0a50ad105c60b88d850f1e0e2c3b0821f062618845ec836b0ebd05c63c784fb02e213943d281a308ae107425386650c5a0ca43b6417183be1e942b9877081bb084c0d8828f06b6352c0b880dd0f1a0884053827907160e4407981ff0a2e043c19385a3065615e206ec38b0362037413e81a308ae0854105427d851e0a9206ec1b101ba0d6c1478d571b720d8c27986a10afa0df4245420b851e35541b1821d0ef609e4321836a81bb0d541c5847f01ba07c40ff80f307161a1c34886930162353430385f30ba2043c148820b065e02dc12a4171842606c40b8827d09f61e4213ec28f03460854110c3630eed08560ff8d6c82e3084c0b88d5903bf068c22b841d094e199431683550a2505c60d8828f02e213ec180417187160a3c07981ff03e2145c06e844d09f635643a8848d1aaa1a1c1fd84630bbe06740b881dc81bb145c0f881ff01e60e2c29b86870d221a4c05885df1a9a18542f9810d021e077c0ee821504f609f410580db01ba02d40bb829d0b8a08842b743298a022eba152c7a1054a0c061b18780854b356413c86ad0d56133422984590a2e07c40ff80f3047a09e41aa838b07221234343868d0bbe2f6435c82a50c5a077416183290602075428485c50832191a266c51703e20e2c29b86910c2a0a64240c21d1aa911fe6ac848c86d709e4645436381fa15f2109c75903630a3c1ac836b01fa0d8c29481b11876084c69d856108fe06344cd853f09b611341f9846712ca2c7c0fd85c303461924106421383620dac1b185d50392092c10981a3187614a407e8481105a115c266882509ca19fc1918619082a208c08385d9012e35bc6d48b9b03d9133607e8d570b96041a240c28f090206a42668d648bab0d8c0d88c3b04960dac0e48213105106c61b1836b01ae06c42b0899b09b617742e183b5103d170e2b0899b09b6177429480fd031a34ec614882888ff15844cd85290a7e0fcc23f8c570876096619e855483630d8c1b580fd0392035c147857d0362068c43e881f04b220920d8c36b051e03f42be852906c6072406b85c30ac613ec0d8885910d620b4053823d0a0208045e78c468363035c1ac85d50a0208042ee8bcf036213942d2861b0c7e219a2eac81f1046209413c80a71ab613fc62d45c386b22154436882910f215ce2808d5a899b115c40442138bba06c606b8359072214041008bcf10fa15cc2d281c703862e14088804b099a0da407780a7016e06c422f8c4b0baa165c20182130c550d8e1b580fd0b860d7c294861706c615844cd853f074e136c22682e3103a30f442288430cf20e1c13c860f183a041a1b1c61706d60d8c2e146458c1e174c63543639876212407e83590c8a14044228363109919161af828f111e222c22b84e50c322224083824105c633ac6c18bf716d9185e627836b0b860d7c61d884901fa355410e8107011e20746218611053a115c42645cb9ade06e40f745c38b860dac14780fd0afa172c41f4363870e115c272850d0d1219e4083860f011e0d8a2e5c0d704b20d6464e888a8b870dac07e8529031a170c2948d3b0ac230a44cd88bf111a136c0358c448b870d64147836b01fa15f430b883f01fa170c04781068b87087c1c383590b8614046ad88d709f601ac2e588cc8b87087c446888f0b861394644461781ae233c45e806b09f603a466888c88b8713ec444457d820e118e1ad8cc91b4d0dae1b584630afa170c2b0851d0a7a14fc26d83f3089a14742b0835903461774324820d03f62c7c2ac843b0de9147e28f8db28b87170c60988388b87313c2b0851d0a7a136c41c84fb0b860e1c41a457d88c6035c6b081a301ae118c2e885a50c5a168c30781e900ca3584079836b06b215f41af8c130172158428e83a70a7a14fc17184db09ee13c4226850d06460a7427f832d082a08742aa8d6704e210ec39087230c8915f623180d70ba2169431681e901e60dac1ac806b0ac2147429e84db0a1a13fc19685551ace203c23888548acb15841d3446388c61bfc380836b01ae0d64627889f0aca228412c889b06be158428e83a70a7a14fc17184f10afa22722b2c89f051e304c2b2889b1966087c30b82e716bd15f613c80a718b614145c687fa88c703cc1b580d706b2158428e853d09b6118c642857d06be0e9c1718843014e359c085832d190515f61da888488c7158428e853d09b614fc06b8359190a15f4074806b08c6304c446457d86b2165c2be80b10d02308c28681fb09fe) (ReplayFast.packedGroup 6 0x14bc43f489d933209445ae489b80b602b2447cc1101c920ce125821f136231ec538481d80d60302222c445051920165c18832900703cc2fe478d8c020aea1eec3dd0f190006203843700010ece1d98aab031e27421d9c193032226d204fcbe717a22ef41d9809e900328243ffc96104a228123fecae304a226023fbcc6504251eae2a3837e8cf30424047838708ae170c27286450cf11d364d680b312d1199e33387a9088707f43d5407d8a8a01f4221837e8c7f2bf4580849915fd18f6286837e8107020c0554203905e1eb4101881c8887110c164828c8b2f130c0d442e18e9a200c40382e10ff61e9c2b085631012201423e81a310fa1fda170c807111e2fb43d387fd01ae06c440c87ff0b2e18f40588bd9066e18fc1708800911f223c3ff81b10f4d223e3fd880517261ff420e81a900d6068c588816d130922366488224822708f40538112911300745bf488587c6342a440c88115560f84552488187d20f8c5ad474f8e9e1a4243fcc65035d21b6253866b11fe0e722e7c5cf013d219e21a8d22907b20d452d81cb03b228e241ac1cb039e28ea416c43502f1209e6948b7e8b8f126c69544d189a2135c0de459b8b3616ca2dfc5bf0b8e00060a0800102ed208e5a58a6d074a2d5a40cc35717a5204e04d8106819f03140674811931a0944599480f85120b72405c49d093e2de23fcc63319de02f23d2cb0f093a2da22fbc3dd177208942fb85ba8f4316bc5bf479f810a060a22cc52908b11e6602581408f231474639453f8a4614fa3c7c5290aa91e3612882248f1701e40b9478183fa301a1dacc65076a2ff43fc43b58ff60ed43a6410f81e607fc0874321822218d41904313868e0c4a3bfc35111bd1df61548d9e8897112c6d2465586aa1952126c0d904991dee1a58c9e8ef30e2c5ff41df8146077a3b5c0a710d11d7e100876a86c32d2c5a48499168d0c86053875f073a0d941b08321021e31646ca4777810a2f123bac20110551dc623982ba8ebf1d7c1cd476d81fa33fa3b5cb890ebf044431a4753935202e44fb469d8a521b7415c82b707ea1a723a7c8ff19a51c8e1c2838111e119ee49a837e82232f6405880a70222043c197867a8e43035c088470786a6334a382c38110b91c0605989908a27136c28946ff84020832046c28701191bd623c819c8dbb0c1c408469381ae3582237c1a30d250bae23782eb05691ae614182d886270e04189466783fe199a356c311112d1aae215826a8cc301ac33046a386a20e7432a86388a27087428946a186f6040415d460d8c1a041a34ec3d504ea2eb234acc2b056d1a4e20e8d508d1f0fd45f4418d81fa0632344c02b0d0f0f8c5bf468187c604aa33fc0df04020442333c2011035196667b84a48c93084c3c5464394fe15345344625824a048c0f34619847a095230bc3f507e60c62306c37b18722e92300c37b020904fe02e813e8bfb0e1431245cd80a200922e1c34b194d148627281708a270e2c63441db86aa356a0d7c51303fe17341c981af0b86169405885e9041a084c2fe8c190a42238c0ed835510161d4c64e88188bfb224c3ce8d631025179619b8ba68bbf0abc63d45dd8402037c60245cd835e21d41a881af0a2619642e1c1ff01e62e1461187748a2706bc5fe883c899b029c43544ab8b9a043a1dac1ff06a2077632c8c22835f2ff41da81af03ba17920d7c4ab099a06bc3b544cd86a2334c31a80b1099a2e12255c35119a618e423e881b01ae14041008bce83bb11f41da8836835f0d4466986370ba618d42ef80b1070a03cc0ff81f1035d076e04e8108835f145c2468d4d0ba2077408781db0a6e137421980db00f2144c0d743b5895614841da84aa8b5302bc4f643b5983217743c78bfd0b5211f430085c309ca11f406b83b5183220c22e1cc19114a327444045a997fa17743b0838909ca1d9460c85a907520cdc2fe80f303fe07c424685c30d0e0a0c16b80b10142043a2fec5fd0eed16a61c484e505be1d5c07981f10b51181e1f48b7e8b87170c27285a88b871df42e1879e8bfb107453e8b8f14ed17762418d55055e04222e1c1a3014e07fc6a945a98b52068c3ab81ff0b8516a63d08781014e07fc24685fd021d143603e828c89570374255847d0a1a2ff443f8dbd1159143623e8d5717fa136c2ee887e89572ff43bc80f303fe07c428684ab0bda18b419284db09ca355c3cc410d8b5204322eac35119a5172e1c4848c8b87145c6b585348b43068c0538d528afb03f41bf4573813a0412290c563134d0c961928c528a272fbc0bb410b81ae042a286c1ff180d142607981ff1a0d0cae100832a8917087c2454171870e087c20e8170899b03b4081448b86960e1c189447f8a3a30a222cc21506fd10664df8985016627e2195c0df1a710ca61fa823082e30d540b842a5840a155a129c0fd020d084e41380dd8362037410982a504a60ca420c8bab0ac21d5c3b0875513360d2c19544198652158428e84190346358406f87548833363c3b8853d0a022f7461f43298a3a304c35286a31851094e06e82a5042606c4194825317560d542b0851d08321074333820d04021d5220cc7810ee2266c195c5010402136c1104253836203742b0851d09f60cac280853d08e2136c129874e86df13dc27883d4865307241aa85610a3a0ca41b787a50a7a0e1c10f84db062618840588d7086df)) (q (ReplayFast.packedGroup 6 0x323a0f2c02b0ad9078e21b80771a4e2f6c0bb402183ca078a00dc0130702086c10c8021003602a424782dc871f139424543818702266437043818dc60e0435a86930d350e0637181a30dd907e60fc8b7e86e301ec166889a86cf0f641ff84bb0c5e1082101c66704050d3e01685f686970ed4170431986ae198215ac3890569085e01b8216862b02146d442f187ca2282175c2010885082e1c189a68133008404c41af8a5e06ba045c08b04150b1e2238db0856b0d2c1634099803e026213fc3531829085e1f4888c83d32f1c34441d19506074424d849d1501074652784991499044e3ef87d909ca1f72088cb6916de12645b840bb96f62d8c1888a248107140406c862a805319042c780ba8027266400986e080470df40824013822200a437780830dc61ba400982170432029c08785a5016218b42f4802310521cb4280878106be1cdc35785610a3a0d640f4853d00ca136c28782708047029c08780b10bd203cc0ff85a10426068c0f884ab0dfe023c08940138026008c010801b0d6e00a436686e301061bbc08881fd041e17b43168b83042e0864365835f0d32133c1788302822300a437786e30dd20d441ce86350c8217cc08881d10d9a083e0d1820c822307fc08841d18026008c010801b03fa1ada014c6ef01061b8c01486ab0df61aa41ac82170436074439882eb0569074628082170f0217b4316876f0b86136c18a872480531bbc04186e30dd2004c011802100360d44014869f073a18d405888fb0d6d00a624b824b03fa14041a8838f041e0e7431a86390c8202c42eb862d170617cc61f876f0a221e0410483db0d3203641818cb519ae071c0e180290806074c0e8857706ce0bfc1c0827f06e10c561ae831885e301946284113842e086c37e86f9197a1b62041c3c10226020a15ac6cb04261c62089c21709f20c7a041c113069e020c17886ef0efe0f24374838f042e0ad4387872d0e4e1c6c11e82ff17120e0418a821f170e18d431c8b590a0e3084315825501c61aba15ac113069e020c17886ef07921b9410b841d16b21b9c10f86ea81071ba437181130dde1dfc04187250a121b22041c6e302261bbc374853501060e04371834f02261bbc37480830efe085c10d82f9056a1134284846f0d99020e1e08113069e0f24594851d0d961b74374801b01060be40538a088783044c1a783c90dc6083c2b3855f0b360f0439786970e221c8c39c87291a06145c0f886370ba6123429b84e909c2113c36f83d3082e12641dc81310b5a04ac1e78ab687a707c459e43c187a60f0408986e3069e159c2af84fd079216e459487311a8a1c922dcc3d30782044c371834f0ace157c2cd84fd0792085c2dc87150e5610745b08b770622288a2dcc6e3069e044c2b3855f0efe0e141cc86370ba6123427286ea8b371cd439687370e4e2e2427285cb0c6d157e37682170436157c39787110e72340c28b81f1070a18dc2e987790a6e1c7422682f90569157e18683c9042e166c28b81f1063e136c2af85b91651166e39886a30e29157e2af821716c206e40dd8a23164a2acc01a80c50b362dfa2afc21716c20f941f48b7703762aca089c34f0dc6044c38786a50d86095e0d1869282270d3c3718013003601c41e486e907a600841e080ab0abe27446a184fd0ce2044c36886d50d9a1b24035841d09ca267a089c8fb0b4e162c06b80f303fe01ac053811303d2095c05f849d0e6919c61e983c109fa0f2435986b10d321abc35380a71a7e1394508455f8026006c03883c90ac2157c34c86af014e34fc509455f8abe01ac338455f8da21b34035841d13410d3e37186e90042006c1a7855f01561b1c36bc47109bd1b1e2b183d30782274427e86c70d661ac4353869909ca029c50a46c787a60f044e884fd1a86004c00d8071042e1b5c36886c700d6035c05382ed0ffe095a36bc013003601c42b186d708fa1b2403584e513491b5e47186d48d8f08f438e89ad0da1157e1a786e30e220e4c36182130e16264438a847d0d490d3e37186e9069e1c4429ac70d0d860d44284434f8db61b1c374828f0dc60bcc1a78ce70c6a2f6431b85d3070609e411e855f0de6145c0f885350dde136c37984e51b2a085c18f86c88abf0f4c011834f19ce18d45ec827918ee121432085f3070607241c7851d0abe252c2ac81fb036a2c8c33782088d8f1ba436d86e30042006c36b82f31a0218dc2e987170e3e157c36380ab014e283a38bc51703e20e1438b85348daf1dc436b471789b6085c38e84e5063e1c5a36dca390e321dc436d4a398e5e084c36549d186b6352a3b8c217043602743b846ab842e08641af82ef0d5526b607980d71acd269e1a38b86906b296c41a8a56933703cc6c6432781ae0c9a302c6050c31266629480fd0db926461768ca88b97174c2e5495588da35ea49ac4351a11227e05a89fe900b02d44aa40e781b2039c5cf8ce881d303640744591913e17b2074c06b06ae201407441dd86a6077226fc39305c10da600e8bb886cf139c26f859086670d9c199836919250d061a082d491c7029c11e80d718da20621eec02d07b9237e5cf8cb48cc70abc33148dd884219345f38bb88ad3046c03c80450ad1235e2618566919f098c03848c9818a34c245fc3ef117b00fc11a8bcb17d122b601e8c8e914b092c03848a1862200d42bbc0c50aed227e2808bce90ff) (q (ReplayFast.packedGroup 6 0x6a413e80af13fe16c42e58510835306a42c187ac835315dc0708afb0aa210b407e893f175614a41bf81a903f608242f480b105c206b43908510835b15dc49f80fd0a520dfc0d481fb17560724098881306c62a841198b3307d204b401b83b70b5a2b645f981e11636286c0d680d90412164424540e18aa2038421641a98a521562070c0fd127e06a4294837f05160d7c13e8215015e00844ff8ad903de07a449f813103662a84070814308222b0a0f4c529127e0dfc10a802115b200540378445051a26345a18be103aa2d0409885c503d22a82145c93f01fa14a41bf8577051615662ac8c5d05920ce41d3428b94ce086c4ff8577127e03f4294837f03520a2c005813106c62a841198b3307d200dc2f8814f158517c641385f08b9b17343a045f196860b2459c428b81fa24fc294837f051603f436e818d102600940d981ef030a2f32179c24b05e5102605989c4809f102402781408bbf001c4ff45cd8c921e4a2e5c0a70ed616e6109885a8b6334b43d645a19186084c46a410d81e604322cfc78704261e222cdc59b10bd0226220844b0112060a2a8c2030aa1166e10988728b330f7c444459782d626322c1c8410afb084c425457785ea2ce22afc7d508ae1f7a224c44b089110b608a8a6684bb09742164551840a2cb22a7c501044112265a88b47074a29aa1b3c49906cd101e20384888a9734ec23f421586f608521a7c3d9069d056e015815a8133005404c4547807e198a29ec47d10f914de1868832842b0dcc10a408386b2020a29ac95b0e9a02dc402451183461eda281c0b512c50a9628182a48a1f1dac3dc45098cba1172086c1ff0219141e182861717c513a62348cf889770c4458644b3959a0e9456544b185be2efa247c48519a9123623b8d148917068c43b446f85be1662235c2c108ce25921e6c5b119a50f1e1e383cd0929113e3218a7a8887167c304441f951a064c4d943cb87960f4424a439d86a20e7220bc379056d0f96258876e87a70abc0cf439d873a188c1074021811600821e7c1a1016e1d4a178c3bb189107b607e81ec82ff20d441e82f1039a28da0bec38508d61de2014c029171103fe0bf8c9b02fa03fc1bf43af81e607fc2f8820884ab0d5c6108b8318ce09521b8c051059a0c1a1a7c4991a550c1e04280ac85fb160c5e3815a85e320f452a41d9965a2c6c0ec8ad885a30d441a388f0859f115c6a7877884b307245d941b786ea09620cac0271a5d049e061865d0ca60ebc21040cf8792248c067891706ee0dd4182890f024e0b3c0f881b7037607bc4988531125a06545fb880d0622249a167c0cf1b76245a0cdc4971b25049e487819b019e245c0db892106ea06ec498854110120f240678127122d066e48783c9019e245c1828bf7124e06dc0dd892105e224c2093c30505e2249c04e8132819f243c16880cf121200cc17e892b0ada16b45f38d13069d033e01982fd12560f7c16880cf024e0cec19a819b12220dc448f856d0b6e179c0cb8039059e3184090824b19d6247468f8417060e24bc24b83e519750dc60b382d083370b44019816705a215b40cd834f82aa2472194c03d0d1d066e17e892b08060b4401e85ad17ce033c09383050f3224240cd83cf046d066e1e183f5059e066a183c3df0806108217ec16d05a30b441948169123d0b46194891f069e23e4495830704960bf4494890301660b444848375067a24cc2618c5505f10c1e49588f9005615b42db85e707be0ca448f80cf06ea0cf44948307125e0ffc2108499125a064c48182d10ab90c1e47c8329123e0d3c0678307060a0c2c19d833f066a12cc1b889090166240c20b82fb0136025c1388be9029e0f0c69a43718652247c259834f019e049c19d8335059a32ec17c841704e20ab40ce4329925223e419480b712110ca647c81a106e20ca449583d3095a092c1a78ca287a723e40d0837106520f4a1b8c8f906e202e4481437191f202dc484834f06e224ac20b83d3095a32ea1e9c92b11f200ac2b685ad17ce24bc69383d286e300ac2b680b7121216dc2f385ad17ce0f7c68f892f06e22ee448e4329819e049c17e83290335105e14782af042e249a1f2c3a512650f4e0ab891c869f24a41a7893286530c141258251124e0ab419443c188160f921a7c3a512210bf618283d2819f24a44998597019d093e128834e819f247c49187fb040e249449983c1082e24ac1ef89230ff604ac2db85e70af616cc2c985ad17e624cc47b849d07fe330c20f824f09b606e448789210066110c062880903e2033c06881ad049a3112127c93312460c14498824f101214c4272892d089e2052127c355126623dc1ba82fd060a150426f844f0ea22054414881701b22e246178635049e020a227c4b91251110e297853b097624b220bc9231266055c48e816d11f21fec0158207124a15344978d270b7616bc2b643e586120c1c1f58c9887b710ec24a43d38496094449385df12510f3e131892887930ddc08343c18a9a24ba168c0b31212086c48842cf80720c1c185807b0b99086e10280fd022a02bc1688547059e15341d282d506e6086a1dac07b17890b461688c01040a1e3c19e8529015e0b2c2be4381860a0dfa168c115015e0e9c19a812f05a215441bf834381fa0812167c33b059e0dfa10dc21b051602a210dc05900ba04bc1a1854b0a9e0b2c1d342198496) (ReplayFast.packedGroup 6 0x922c1c7ed042623ba2c0c02702e515de2b38b948ab3246c1bf447188e20d2a2a8c529031914de25e819c85430a841a5419983320d2a288c5230319143656f834a8a070eec66d409d813a0d2a239c473069506760ce834a87cb0d441f285d486970d2c3d341bf81ae19442e8411d91be2e2208cc119023a06fa086c1f102190ebe1c281f1075d0ede03583b71a0112ee0d084bb16c90d2e1a5880689d3027437a44df824632ba266c7a516e110465838411161112ee24e8b6a89630a1415c44ad89d2067a020c0411992067a245c21f10dd106606680cb0add0c3e20c80b9861e02dc05c89aa88d7027467f847318f11126224818288bb0e0c38244438fe2084c472443995ba2c8221acb03097628621e9c2ad07a50bf605382fc872b1fc4472821311e509fe1ca827e886325b44bb853112e502061a980d7010110b632c83988827088c2738312882312645854407826206f209cc3bd027211b469e43d9807a233a145c3d905150fc606c859087bb0a3c29b43cd836e0dfa1dbc2550c710dc61c283cc86c70e143a78cc686ab0bfc1c48578869f084c3d1433384f2316a193c35708861862187c50312b10c1e1ab806b18690bf611e83550722037c2808333188d0be6035899c80af015c5d342f593362eec2ce405380a6015c5d442e7871603cc19342cd8a0230b2086c0d702190afe2cf873e855726ec05989f2854f2cd44c48251165d0a36165808a849f0454084422588ea11aa104c20912d9049e0938a44842f147465f421584960bea104c9af0166277a0a3c49b028d07a6029864a8367333456f897a82cb13343dd409981321db40c141618a1a004a093c12713bd0576258833719d905360558beb00b202aa000cbd10001051e2e48d26824f02dc4b640ff84960bd2070c24b0469004e080837e800f049c070816501c20a3c009800702ba26340af8b3d028e0534561400795422ce4093800700260384147893f055a0ac459989c501fe2b640a0c14b197204b207fc43b030e0aac29480fe824f06cc00981611672050459e80e10026001c5a08127138a0854600800683672a840708013000e2d040a08b3d024e2714017828f110a16d42c2809500ea27fc6008b38824f049c5508161024e2a840a38ac316720a3c157814d849e2cca093c14d131a0544561840300622b6421a85cf13fe01440938cc48353117432d8bc702550536147815b0b6a030c1ee8b33055e2ce20a0c1690025049e1668b3880e700dc0a64031888e049a003c01301c20a3c018800702ba26340398b3d02822b0c12781a88283004c0a3800680e7004c0af8007954200c4070828f000e2cf41ef807315b20b9c4e280eb829632e468540739542001c0a0803115422cf4070828f00fe03ac4e28073005e06b617e8094800f2a84018801301c2001c56c8b4302d6054c4c68ac303c6349c4e285bb056616bc0968b32800f004c0b5800683532ccc0b2c2ad167105365e38606800f00c4009800713fe2634204803105ce03820a0c0311686004c070828f0326061c4e28ad9036610dc0a58cab0b0100c65a0801300622cf40a0814d02c305744c6414d82822d0c070828f069e195c5f3814d17722b0a0a6c147002505060a08b42829700bc5e4414181c20a3c1a7865b178e2a8434380331435049e0c28ca08063004c0af80131682165c55083e316860a3468685ad17ce349a009cb39006205840094031824e038415889c5055a2ccc018801315f60a3c0f485b50b0a0822093cb391682059459e83d915f6127c093801301c20a3c0d489c502822d0c0a58ac30806053456c8371113d05065a080e10026049c0b28afb167a127c147843107fe0d3c32b8be717a2182c0a58ac31a260004203814113fe2b6415f8043060d06a65a08b3d051e06a41ec8afb093e0a3c0a58ac30806053456c8189082506a65a08b3d15f62d0c1ff8431093e0d3c32b860b090d059609381650025049e0938b38829b10d465685be824f2d045508127138a00bc57d83e30026038414786870b5a16dc5e8857b126a02d42e381ad15b1049e5a08afb15420f8c00980e1051e00e41578b33006e05b459e849f0d0e085c2d685b704962f9c2bd834f08ba2d0c21a8ad906e227fc6898ac300aa01c2009c013131a2bec59c80e1056206a2009c98d15f606a459c8b41044a263457d80e1051e0abc59983e100262cf424f8811024e0f72009cafb168205345a1811f07e2102c15382af127e02dc53389ff059a004c35085fb06fd05361578b3307c20a3c2e386570cb62f9c2fc8d2707ba2b0c0a68b3c844b263457d80e1044a06a4173c2b1167108964c68afb03522ce4070828f15f62d0455083e3131a00ac34385b70af6171c5a185b5018616b45e882af166608941ee824b167a0b9c18782f913fe219c2098ad885f30b3426f82f8861f027407042e7892e12b422e843116850b8602d830681c303841c9842c851b055c561428b8932347210ac0b313fd027e04f85ad0259082605a89ff012a01dc18a8ad883d32a841f4803116fd06ce03b80750bbe2b620d6cb4306e227fa0d4c0b913890386216855101c20b840d480fd127e06b427d8458835b07240d6846d03d204c456c8bed1542065c6378b33061e16b45e8843913fe06cc05741e9927e00840d9c2e7167106b649f8d8909f600820d4c1a705c103860708afb085a))))) (q (q (q (ReplayFast.packedGroup 6 0x13fa30ec49105b9100e2018cc08c2731c42b342a784de0a9c01c404d809a04b22edc25100711766619803889ff067c6cd8196891f176401c406f80de00e2120c24100710d7e102859485830d7c01c42218c1a11343c884db0ac2088410684ff0bde123c16045cd97be00e22dfc46f015d1656306879107e6158458f86130cd1152e0e485de8a2b10c425c89708a0b09bc01c447f983200e2230c4610071118e1418427990200e220dc0270f150cbe4c4898f0396261a0b0cad51639010620d80ea80731ebc324885508e2010401c8853107e0cbc43f8160865f00e4020883f10a606fc3ca404180821c0c197847f11510cbe01c8853008220fc43f88a682c320fc0ff803910a6200c3c9403985da0e4c020859505da0e4c41f86d7007211f42e64039907e13ec42880a7021e169c30e85a50bb6168c07982ed0722236c13c82c50cfa1214197832d007214546d7850b08c6238201cc1a7107e07fc389856305da01042aa889102c20ce428281c30b7e06ac2628407084e00e2020c54b0c92215442b80410f5d152e3248855107e152c42b46498c921eba327cbfb170119263ad864f0c9220fa327c83f0392215c327820f07e2207a327c83f0402207a325c4570039192612b883086df119c1b7463f8262067a2a5c7af10a621fc2a588588b7b159c00345bb874a26322d7c0d91031166609481f68a5703f46c344d9813a22f21ecc87510f20bb443241b7836e15545f0859e86df124c1b743b59802279a1b4c52b03390c5600e8b3d09322d0a17dc7fd15cd0ac61438c1a854b065c158819883ab07ec0f382028353042435085c882c314941524159813a058203ec3e3035101061c9821318760bb44274039808213f200ec01d167e00e457c815913fa02d44e18b3714c22d0449e81d5020201f20eac03915f205644fe80b5013a270a0acc01d02b22cfa01cc01d167e00e44fe815998022cda038c131033900e601c89c30166059c4c5403982d2059c4c5818f153e053c5608b3b06d2056a00ec13102b22b04038819f007236ac00e898a82b300e403883b5033d0076038819f166e2a7c693801d0c9101c60388169167501c6038898b153e056c2d68be702b20674038898b00721ddc5dc8ac082b301c44c58b3700722a7c32481850b5a2b5c00083b5158101c60b58b3b153e0f7c01c812b0b5a05445608001062a2b5a01cc9fd03aa2be401c80b7131500e62cc8a9f166e00e40218055158234642dd85af025a2cc42a38be5167500e659b81590b3200e40ea8af9153e136459d85bd00e1056659b859903aa2be454f863f02b2015459d83df013a0f64598812d0b6e179c68f824b05f518fe2cc89fd153e2b040258d190b7616bc0968b31055e098c17dcb2b05f516f6125826307be347c598864f006e1e820eac59913fa192c4c5818515ae07542e285bd02a218fa325c06513fa166454f898b166e061456b81d50b8a2f1c324c15b1676151c0968b308b3327f44e18649033e05ac4e18649033e054454f8b3b138600bc56085991a351926059898a8c7f346c56044d9897e2d020dec1bd09b206d2317c993052e265a313c62716ea2dcc24d8b108c4f202c5898499093e2c5208fc3c307a211ec08f453f95762af41d28a3089eb14fc0c384ba89df13bc27a83d48c4318fc310849f09362d3a310c6211699188e4f289e90932279a170c2e102dd188624e8b528abb167c2ae45c18b822c3a30bc1970112067a036c02b00d9047e08f81230331184e21d859e8c1b1584678400f97c2003c0b046098056209a302c59f0aa917ee060858b0c7618ca2fbc099032d0cfe2ef84470876066215dc09d0575018e19f833b0616018a29bc537032d022e0458ccb033117c6447820c8273069c09c45df99fa066228fc1210a3d111609184448a9714442a5438f824a13541ea4349843e0d241c786270c0a189c309862117b2087c1c38b9d01662f0a2cac8a70426228a020c0411b4d0c06180873a85db0bb42b18c4d18761652031c0630049165604e84730bbe069c2ca819e8bbf027423982bc8bab292c4f180b712e104de04d8137033d147e03d805b00491116205851e85930b24222405780a2015a2e0cb6f09362dc22c1c58310b912ee29181ec879f0f3c3a980b31379104620884bb093e2d92189c5c106250d2e6da834a808301041a5401b80360d2a26fc4df069512b6256834a88d711ac1a5426784ce0d2a1e9c3d30695101e203834a827304e41a541b383660d2a10bc2170695026604c834a891b12341a5441f883e0d2a112c2250695173e409834a8ae715cc1a545bf8b7e0d2a1d9c3b30695172e58c834a8b9333fc1a545918b220d2a234c4690695119e233834a832306441a54137826e0d2a0c4c1890695063e0c7834a8327064c1a5409b81360d2a0c5c18b0695061e0c3834a830b06141a5417b82f60d2a04bc097069504c6098834a88cb11941a541a7834e0d2a0cfc19f069511de23b834a88eb11d41a5446d88da0d2a0cbc197069511e623c834a8aff100c46e44e989d20d2a000cbe7000101b62bf806c8a3f111c1ea401b8036147a26fc01b09bd171e00d860c8ab7006c2ad448d80361232112c01b044916fe00d895486df006c1b7447f803611fa248c01b0921167e00d89648b3b006c2fd459780362f3213ac01b04e9164600d8b8c87ab006c1ea40258036) (ReplayFast.packedGroup 6 0xacc0cb402b819200cc0988077051e005c20a8a29147a06840b5815312e228cc01581430ada16b42da80010b0a052c05e858f0a1101de098803300ee06640b4801680ef005c1f78131006601dc25b8197007e03842124077802e33ec4b883ef006604c45148a3d14ba06940c989b100ee054c0f28a330b5a16cc0f18bd1025229ec0bc81cd0c85069600b8cfb12e20fbc0198131145229740cb81e5007e2fdc2d980e1061a120c094865f06ba29fc2b3852f0a7607dc53e82fd07ce13b409284cb0b21005e0198131145229dc1ef81a5149606640cb8bf707ea0acc01f80e1198604ac53f8a7b0b6612a4682865f002e33740f041a5834a04220f0ca7f048a0c340988a2914ee0f7c29784670a760e2453e823509da132c1ea417982f207dc217852f08f506960d3819314f2032453b849914f6190c0198a3d14ba06260fd81cd01a3368400440c5898229fa03eca7712e2176c5384033821207d4019807f14f20624514842914ba01f40c2807f03122ff41d4403383ea0614525807f14f20624514808f14ba06941d4820714d229fc0f08a590d0216cc2c98a170066031406883dd0a9a10420d2c429030a292c0c48a2900fe29e41f181f51b5625c40d28d0c83eb02740c28a4b00fe29e40c48a2907c610a452e849b1a1e072432182071b5625c468685b30252210422b81f480fb1a0403e85b3085e04a411c879e885306144f185d5031201fc5148a790d0216b45f381551466344c0b68a768823126c175842501910ea60048a5d145229e40f883e30d0216dc2bd845b085e177a1afc2c107510bf651e81cf14b10b5668782d4804f009c69942eb8822131c064417f82fe076e0f3800881df277452180b712d500263ab882f03b6206c077839305d6002406442eb8eae20bc40d80ef03b610a40d882ed09f60f9417e88aa83b71ef441780ef03b61aec1af87d283b71d5c417842905d61ef4077850105da0f943e681db00d61f3c6ac8c4485d71ef40648429105e1d5c07781a3199e0b0417587cf1886118418e831b0c221a3428987cc85d70d6427282eb0a9d10a63e8882f110610a44178757110603bc27d88b511c60f92214c0c901de0e4c004875688430904172897e88030dec14f43e58ac60bbc2e6438984d6005c01c436d85d217321b2c19302110d3614181be856b0e24314424d807a08ca11dc4e505fe140461e8c45056a19dc032824d043a020c11d826c868f11c40fd822101910a7e08a8102838b11cc064411d88e20322077c83701de04743c1887f0e79047641b80ef01b20d4c18c80d70852125c38386350bae18e4316883b023314041f28c1f09b6138c20381ab0afe0712077c11d0f0a20dc214849701b20c6445d804f116e091418d831d0452136c077404f8a02036418c8353071a0bfc5c481190c6a18e42eb862b0c5a1dbc60f84e7080210843268be717e6013c46481c4823b11c441b84290ead04661a3811c81df20dc06c8319048a310c1f286390c6622ca076c09d01c101a60d380c8806b08d41354009906e08040d1820d0bd202c439080a50bae04642f68b830bd6183c1f885dd01e203bc1b6836501da03a401a8c150be20d3403480b3001222c404e82e9040a271a004c29f05360f841088008806b040c083808f0b9222c4652829f05360f842288211006a15bc2ba85c50bc616d40ba8b7f03ee2f540c2818f15250b3612082da827718d431c85d70c5a0b3409d84ce885303240d182eb0c9d0f66120803885cf00e46ae826c837f090416b40c9909206fc0648878837f1edc0df887110fe21da0dfc1bf10910abe28b82e6837f0e4c06481bf11ea03243db821307b106ce1c58644801f04040074031806206ca139c4790ca1092e01f82ae8463092c1184237849608da119c24b046500e6139803884d709ac01c426d84da00e2117c22f00710b96172803884c3098401c426384c600e2114c229007108b6116803884b7096c01c4425885600e21aec425007108ae115803886a310a401c426584ca00e2134c2690071097e12f8038848b0d7401c4243848a00e211ac243007106fe0df80fd07261edc43b85c90b7506fe3b2883908fa1eda06bc70706a63382064c849019215843b287b7022a0ccc0df8bfd01ad06fe0df887081af035c43888af11720e0c11a4333813a093a064c0c909b613c427b835110e20ccc10b87b70b77084c43043338c1a119c10b851d0f6e1ccc47382250b3e12443b288ed0fe6035c19943518a3a2f0410b887708ba0d441cc86390c5a1dbc4144225844a33c2039c0730b89148e24b85668a1319b425243698b76082211fc23f0a110bbe17780388697136c3c8432987b60da2174c2e9007108d61a883990c6a02c42e88838837b27243808a02826728044e380b3131d005e099803d065208d43418ba30696148c631801703790ca6194803d18662fa427b8c7086530ca461988ac84df09bc01c865313050abe1578be88ccf2dcc4d1825116c5198e4e58957139e176e13785da85c70b8c01c466192c60e944b045bb8b76262232eca2712ce02dc4ec41a9813a06a224dca7914f6126c525465b81fa07ba32cc26f100200e232bc963140e094450946539606094458343fb87f62622328cc79020d0fee4fd80b3138109c6138803882670fec6198132826b14a407e813484fb09f401c46498a52004a27fc19f07e6)) (q (ReplayFast.packedGroup 6 0x8b404e8123037a07360378596837b027409182c1045a165c003824302d200e20d3c09d000e069c0c38650834f08ac160809d000e059c03b82ab0012189413a81ec8257045400041058992113a056c3050b3e04fa045c35b0229014e2cf80528063079c0ec4021860a2fdc1e4400f814e1eb2003c1a7000e0bbc06482e304c2098c01883a5015e003c0108305129e052c4a6824b0932140c4a84021811608140038131034e0ba4171808b001e03f40108529033a18f432d83bd037222f2007c08b034e001c1718031015e0e9417782e904c6097c056800f04a60812045c1a7000e0b8c01880af074a0bbc174826304be022c056800f037a0c3c10184f501fa14b2007cbf70202003c18e85390a0d02b61828bf70295022e045833d06ea155a045c60d015e032404580090406280c095816504b616c2045c0fd08b1018e20489fe806302b403181a704be001c1d5850d05c60bbc17482610262022c08285030062067412583050399041606485b103b5022e04580c8815b069c12f80070a1a0bbc17182e904c6332c0828365040602bc102831480c7069c12f80070756143417182ef05d2098c0988063199604141b280ac820b03f46668bf7060a32dc28340ad8192068c0048d97054602bc18e81270a7607c40b289da80c7069c12f80070756143417780c905c60ba4130813100c6022e04581d1033e0cfc28180fd0a8a0e041254063834e001c1718263015a0c141bb810504960f0c031425b83e2192a031c5cb0a1a02bc0a78062815b069c00382ef04be032417182e904c207340ed80ad04b618340b2425b83e208be5fe800883b702bc31141cd875614341e382c90a9a00c42a2837f0a5605fa095c7b1014e216a056ca5f08b60072003c24f0262069c12f826304c2001c08a831d17fa06e46a08205040605fc0c2816f19b20c52003c0ad000e31c408a812b015a001c0d3826104c604c40ed8431039a2a145458a2d02b616dc2f3828b151e12bc30941cd834e098c1308007015a045409581db039a032417284c3015e049c298842b149d073600380ad022a073409541db822a184c17284af015e10e20e6c4970c2504ae127824b07ae0ef404b80ad000e04c45468a2f1522299c09585310b6604a40fb81c9030629040e6820514dd06d604c819c815b0fe4125824e80f727bc4be80b3136d001e127807b000e0fd40d382e5055a22f429d8566800f001c5fb824e800f069c03d82e5055a0fd412d825f000e02b460b847a815b10ec4074007815a064c0d38187060a001c12f810701f60d0c07e80f90152076c09f84d7036902b60d3822f060a01ec17282ad07ea0984131825f026202b413382cb02de147c07c8be3070214e418e4267860a33940808c1717c502b60d3826302620c3c129826680f7069c13182ad05ee12f425c826102620ccc03d82e10a6d01ee09881a704c6098415682f7097a12e4199807b015a016c0b74333822a339205bc9e912ea02dc5284315948e25bc05b89e0854706645fb8196834f03fc6bc81a7054604c418a80ed077a11b42ef4315834e0c541518131033e14dc1fa84650972038401e879f061d069e0d382a2862b0a8c09881a707a50a8e07f83330429052e48389010166243207fc13102960fd415680ed01c208c4006801106b6321c1298daf074a365c29b80ff003634146a4401b8036124c112414b85460fe4076825305460fe40768109074a041c07d8daf079204c40ce82c7040608140c183c5062a002c01e80a902950c561fc80e105da03246798b551046126424440ed807e03b2151c1311aae11840ce82a30a1a33342e58183077a08da151c3a50262355c230819d062a03f40bd85290b9e08dc11983bb05460bb416f849507990c561d28543033a119c17682df0b7e0324238800d046e0fbc2818b7d062a08141018a0306ba0592238c12312f6060c10283bd0ab5119e1198231001a3492230c03f013a08ca1aec53116a901de1ae807688b71264531444f899a032221cc16513ca27a41b389e68857145429880b713cd10a605b89a0884b0b9406444118ac603221f3ccb700110bee17d850487bb0bbc0644389813a11ea0ecc00903b2076e1c481da85570cbc1fd8133039a0aaa16ac44b05a90e261c4843887530f7c075435f824a048c312800903b20d7c1c4c1cd03962b421afc12502461894004843903b1016602c80a8861b0b041ad823685fb2834504849914150be6102820312f61882159c185031e13a211cc2c104820b9a11ac4fb0191081e1d382f9058107e60d1884283eb2b840f441e1908607c443541a580120fec4c388fd039e0dfc2258980831301ac0bcc75903e21da20a5c203040a06f2062ca0115462b6c0a18ac480fb08dc03bc235007100ce0e482668057189c26280c8802f0bdc000ca7f006628f452e81890056292c22781311452005c5388033025a16b451e80011466054c0a8807c805704c4514801714e204b42d981290056032403b8a77093a29ec0198a3d14ba2fc4321407780ee04c401981a1032e06640158a29002e29c41f4803714ba0274062852f03f103161f585671b3233cc1af40778056068c064402b826228a400b8a71006628f424b81a7033204b42d6860b005629dc53f84a914f610dc1ff8486805704c401981a7033212d453f4017826200cc00b807702960314015414b8332) (q (ReplayFast.packedGroup 6 0x266c01a403d8c3630841ee823d0e7e0d5c03583070c3212043ec4035992a023c0e6402586b603fc18d4019800600fc11980e107f2355a007c003043100163ed85a1000707640018019013a0014001800f013a01c400c828f020a04444e98b690262061c55883a915d5000e0988003013a00645588071051e274c5b483df01d62bac22380988007000c007c2b30a45000e0208019006a098c03e800f007a000c18683a70a8a153404e813105960f1402b831d00a60684012819d18f20ae40dc81db0171014e04e85f6807b00d40078071003214141148056806b003c038801900a6010404e81310596003c0988071078a103c01a8025034205ba012c00f00fa027400c8025079e260a01ac09d0369009604e807d0032003c1fd80410566061c0e682ab02ca15345074003813a01c400c82bd082e0adc32c866306f602d405981a504de000c0c38062801f027400c800f007a1a52007c041013a01c400c800f060a3134241835b0a9201bc11482bd006a0942007c01900e20094020809d057a094420682df04ba098c234859f056e0dec03a807d0ae601bc0078a0e80df0e8c0d640258082098c12e809d003204c4186823705960e9c1e28545011200940fa85c6804b0c2c0378024811301f404e8019050e0ae41588377011a061c0de407d808202ba02bc04104c6027409882cb00e20064186807c808301040448019013a0a0c15b803d00ae22941a640898032027414182b7008200f42378477061a015c1d380a9003e03ec2a2849106122fd2020c493013a11bc0448187024201040684121803215341d683a704361792020c09d08de02240c3812100320104197806b02ba1cea090c07100320b041ec40418032027409880710266010416982c10071010604e807100320a3c5a389c715b601045514089813a04c42378477054212342ce83090242302a038c071013a05a431f407180e20acc0e280890a46006404e800480e30714044816302d2151404e82a1032e0f045db821700e102260e283eb03f2102c04e816905420f042ce8163032e022403841f9838a0fac15981f907a20aec0b482a083f307e41be85c883f30fac2348604836f05e401d8243036d0016002869483b3006413940718816006404e81d9007601c4141824303f10ace00c847905aa0acc32842df858209aa16ac479013a18fa00cc09d0031002632480088597125c1944071892e01c2002c49700090b1e24b8cba8393072417c42bb892e0e220d2c1c90349085624b821481930f9406442ad83920b52154c49705ed005e24b8016854b1084064428b892e33ca142c65b001109d624b84fe84e711ac064426d892e16f2133c1c90891047e24b811e84cb072430b4263892e140a12fcbd70011097624b83ca83db07b400442538012125c2bb4251892e0f6a125c4bb0011090e2a88008845b1444004422b89be002210bc1c9095904e606481c9027102260e480888413125c12e4207892e141a101c1c90405081624b8be2831b063400441f98d3a00220f7c625001107ae6d680c883d3125c6cc41e783920b1a0f1c4970a4d078624b877c83b7072422541d1892e0efa0d4c4971b15069e66680088313325c0044183892e2e420bcc5290011052e25f80c8828312e40644135895e032207ec1c9030502e60f5800880c707bc004403b81fa002200cc007049e0ba40318019017200ec2348285057502e600384770351006600c8011114900ee03181670172093c17482df00c601ec0c4803b026a018c12782e9114a00541d08ccd026212b209ac59f035900ee01d81a68173093c055c3a5021101ee0288c371149018e031824f000e085c23c83a50f19018e00381a9049e0b7c09880ab015e0ba4003828f00f60c3c03180b9030e04d400481651356281c0a089f4826b02ac12782df015e052c09a40ab849e0b7c00383a5073e15cc3c6850d06ee11dc234817901562b840a64179849e0e946668009000e1e34226813105da032416f82e90a6a08240d0818702ca0a3c0f0817906ae01ac301895f12ba01044a941658602059403581f103c20bd43d6406380c60da20d3c09905490626483890d016a24ea0bdcb05130a0944588415d83fe1d62090c0fd0c2d02560bd800880e3140c1e3840b088a0f6c038407586e60ada02ec2c104d9014e1168504800b069c04e828f000e017405086b9060201ac029800512ae00bc03a8dbf0129014e0d3803d114a001c04e81d90262014c1fa81b480a7006401e8053046d003e00783010a1e081c6d1816b161d017606481a7013a001c0c4812100ba31340ae8217046e02bc01e81d113f5048600c8121003e004409180a9114a27cc4d48a0d13e2078c4b0418987ea0fbc2df82fc80bb001c0ec805d03120e8c2e5830c80bb1ae45df833b00ba091c05483d50a4a0ac20ecc09d08d212c20c4c09d015e001c0d389fb0262076401e89610132094c27481890011076605789fb121609cc2cf81ad03a325840c481cd84a600220d6c1e91149069e04e80c9051e001c23f8463015e069c1e781ad13ee2834330849d04ca28220d6c007015e0f3c098800f130626f454c826500ea00bc0d68b06801f07e40d1800e837b24e448580b51209069e0038463015e069c0de8551040906f6098809d037a0674154800708c602bc0d3836d058208b40e68077091a0c241a187aa837b) (ReplayFast.packedGroup 6 0x8c2104c3610049081e1458024840b000c17341f9800608e20fac221004907ce012800304e907ae1ce802483d309b4012411f804a000c08f41e390da00920f0c2530049076e128802483b3000c1ca41d1885a00920e3c003057d0716001828c837b000c2af8024836b082401241ad804a000c103417d82fa00920d4c2cf0049069601280030409068e107802483431484012419b8cf200920c1c003117d05fe00182c882e3000c3474165804a000c0f4416382e200920aec4a10049052e012800303c5051e0018d8282830784012413f8006265209dc00303a2009209cc0250006066a09ac00303520092092c0031881048e342802482431de4012411d98fa009208cc00319f5042e01280031a2d040e67a802481ff333c01240f98ce6009207bc655004903ae0c1802481cf068c01240e588aa0092071c4510049035e24c8024819b127c01240c988ae009205cc0030ae2009205ac00311d1029e00187c0813b000c42e409980061f52046c0030fc50226001879a8107000c36240818006231203ec4a3004901ee20e802480eb148c012407180061e72035c0030e85019e252802480af129c012405380062102028c0030fc9013e00188208093000c42f404180061ec201fc00310c500a6001800b027e0144014403d84ae0092014c30505cd009602780030082009408a803f09b6012403887d50fb2082c000842500ae000c02480710faa1f64033806b03f600f40208025022a00fc26d83170212023c1058001084a1f5c607835300a6334c31a8bd90bae00a43fc82c50cfa038c0a3832d038e1efa033c00300a6012403887d5007a01040128115007e136c3ec83170212023c1058001084a1f5c607845304f20c4c11180cd01960bfc36086bd06a6334c31a8bd90c6e0e141c6851706c619bc28580f700ea00a4162867d00ce101419682810bfd01d60018041007e136c02480710fb21f541058025022a0004212805680e3010401e835300a6334c31a80b1009201c4079899b0a2e042c0518845007e136c0208053070a00f41a98cd30c6e174c299838d06260d541f08433052208fa038c003008200f41a9805319a618d4058803f09b6012403581fb064217f469b872101e20dc40528071108200f4020803f09b60c4c1088317004a0454024820b000207cc21285e30e121062038c049108901ae01f8025022a35040dc825e80a7009408a8041007e136c02480530c6601ac31a800101620474469820b084a01c4117406b809201ac426406f848a0c6a035c4f9007f01240128005007a01bc01f8d75076d00fe08e806f009200fc001803d00d6012461883b701b2221c10f888a80df009408a8001084a01bc02b85a880df009408a8001084a052c0a0813500dd01c6024803d0fbe266c466406f804a0454057805713ce27ac4ef89e513d214c41b340578b62012608e8049009f013c1178057024a048c034c18102fd015e001810301f20dec1178139004a00f4127809b026201a4000800706360c7c19b824509e601ac17980571b56187202bc979029607ac28f816e809f009408a40498092013c024805710de00f406c8319004a10043dc82a50ebe21a202bc0491055013e012887280930124020804f10fe1ea2027c03d0e0e18e431686350bae0d6406c8ce30232035a024c00300de00f41ac807508ba0e64024885d1126013c0fe813100d204ea024c003007a0d6403a845d073218e431686370c1e18d45ec80b1004a04540388109011e01245ce8057112e1f2c1888c5f065a2e2a02bc03d00e218e43168635016230f4188832b0fdd012602b8025022a0004212804880af000c01e835908ba0e6431c862d00ae0c9418c4049800600f41ac845d073218e45c1862d0c6e2e8431a838d11d6225417f841319c6133c0418049060501d60018025072901c6001803d004a110c22e80e704fe1f2a037c00300ca00f41ac802500de0e5422e8399010218e45c183030f9501be01e8025022a01940d7806f0e0e035c31c862d1706117c19885c30f8901be001803d004a04540d780650b061dec3e34057807a01ac5c182550b5e1ab40724041808200943da4053800604744324041800600942cd403f80060e141c188c6807b1d6439d803d023a1da443f8766807b00943b1403580061d72012c025006a104411a80af0602283a01ac035007a029c012823501921044035899d00f6283a01ec003004a00f43f1811d019210443f2806b189a010201ec003004a0324208806b189a26741268d770f6500d60018025046a00d401e87e1019201ac2088c4d133a1f9c1268d76807b08d44348003046a0e4c2dc4035800608d41c98745069e1e5a012c235072600d401e8025069e1d12012c235006a00fc3f4811d0fd60f7403587c30ef600943f3403f806a0e4c01e8213046a21a201ec003006a08d442d403580060f7401a803d0e8601ac08e87e50fc600fc020c85d0ef61f0201fc02507b900f601a83dd007a1d2408e874b069200943a3403d87ba00d408e803d0f921f2c01283490f8900f61ee806b006a0364193821d043e35543d9403587ba08f401a8393014e00f4161821311c6187c2d5867f0ee500f6001875d11c60f7201ac00307ba08d401a87d51182238c3c34035846a0e4c01a87d70426232a01ac3dd006a0dac3d6403580060f741c9861f0b56163c01e82bf00d6)))) (q (q (ReplayFast.packedGroup 6 0x12cc00a401f800a005401083f507ee14bc073801f026a01fc6af8a49146a294451381f1004b009c096401f803e069a010c0050a5e02e421f8441087a10bc073801f00762f8406781750b8a2f1c0128021128a24e40c8812d0ab1009600280150a5e02e401d8be101ce10fc21e8007004a19ec49d83a5025a069c09c8918804b064c0e6401f8032001407381f10242080c6b5401b81ce001200ac0150031005e00c89c1052e2cba002c005002e319411740178032212c109801a800b007c00b80390c1a001200bc017004a006400b803d011e113400f80050f22136c345847501da3554422403d8032212c00d87f70211009663283930049005e00f80170073006c10181dd0eb1005e00b8005006b158413e401f8032212c00d80dd00320054426401b8fba006400d873f003e00141c18ce90c7218b431a85d70f7e140461e80d909b6101c0d582030385007e00d803b053d006e3df801700720b8c160801b0fba00d43ef803b0e7e00f40a781ad003e044c4a4823a807b1cfc3ee801700720b8c1608035037a1f7c4a3823b0012355c3ec40398fba1cfc07f87be806b1afc30687910ac2089422684db04fa121403d815c803700643ee873f00360d6c160801f0342058c1a587de8037006400b87dd0d7e1cfc01a860d0f2215842b2847509b60b8c00d8163003d00d600c87dd0e7e0d6435f80170fbe06f428b8035003e044c0d082b505c6090410e826b02da017201ac01907160c6c6dc8d5709e6087426d84910a661a443468615023a00d414c40178f5a006400b83930af9005e00c80170f5a1fdc425403584ee0552018c039000e09c2012c2150001007e00c88d103621f6200cc053007a007c08a803f006a006401280a7006a0d6402980e700a2153a012c05301ce14f4027401f8082014c00f83af045d007e0248053045e07c40bd809d003e14bc073810d011a13940048a64803f014c03581af0111006626d84e51aae027200ac52f002a14bc00f80750192001400c884b108a0e2c6748637019213940d9808f18ca042200cc52f0076002400c401f8a5e0054004801f004a139442540258a5e002400a884b108a0e2c18e8245000a33a407b8638803f145c1c580c90a661a4447f884719ce2e246748345063a234200cc013027e2dba00ac38b002a05f4073839b0c8218ec2f98c09041a048c0fd848503c1005608a87b5035e21ca004c00902d200241f681bb037207cc00a8075003213cc01881990026111410b4019802a06ec00483ed05e213f40b6830909a204540f9809707da01d46728059036a000200ac1bb03e606e400483ed082a136c00a8d9102760bc427e820702da055c18484d109a604dc04b82c1020605640a6822f024e0eac32e80ef03960c542a68393016e00640738c7f0a7e276c4b483e30c1100660e380190fbe1f743ec87bf0096026200ccc230b4a18b419188cb01020abc46c4015837607cc00483ed060a13cc6aa835b0a8e046400c84830202053c0cc809704ce01dc11540098376005402f8009015600240f98167003e0fcc05c843f030e06e408581cd03aa0604099814b068202ba00fc009002a067400f81cd0302080c104401f8a8a07341e481e6802b017c0048015189a0e9c09d8335037607340ce8daf03ce009200ac1bb000e017c00480151aaa07346c8813b01fa067200ac009002a003400f859680bf093c004c00900ea06e402f806107e600c609d80b9087a10fc03f8381068600c2030c11500ea051202fc00900ea06e40c2803103020182015ca0f15622bac0a18ac880270854003806e801300241f9813b017210f421f8305002605ea004c1b900be059c004809703760492004c097007608bc0a780d700560504034817f001101a65b78b0f019a2da202fc09b037206ec034822f00be0614030c1790509017e01d814f02de066406b802b0cea31d4075806100be06242a98ba9028e041408140d7874a06242a682ea80d3025c0dc81bb00d2040406b8125029f0fcc09d8305034904960e4819881af04d40c2814f03aa06040b08acf01ae00c441183a50a8a03144a1812480d306e40dd817b1b2204ec2a5818500d105ee6aa8007090505561718426828b2a3452980cd150d050649d894d019a253a082c17b0cce195c0668428809714040cd402f830e10540828007160a062c54d83df162a0ffc03f89bf005e2bec49d804b157a15ac2d685b30b6a16dc5f381290186179c68d89f9038a021412c83e703e62c5c0fb805b1b5205ea02dc22709ca108a025c415030e041449d804b038a016c12c814507ce0592025c18713f201fc0c38141157a012c4df802f08050506050807f030e0554187411184820b7a081c2e303f1037e1fa81410216109a05ac56103ea07ec04ac35f0b29020e6788225089a01f6242807c80e300f4073807103f607f410087b90a021bdc26d81ef0a3a092c2a08095089a11d42ae8485020501c601e86330c8217cc0d1403d809e00f402881eb007d01461008040807b012401e80e700a2020c035808d0b2a0d641a3403d809e080407380df00e202d437f803d07e1037e306856108ea037c0738d61089a039c0db848500fa19b42f986fe804b0444012421984b60092001c003058e009210bc5c1004907260e4802481c3000c070421580060854012420f804a000c1544017804a000c00b420b8006) (ReplayFast.packedGroup 6 0x24000841505c6090400582dd101e0de41a880750c09002e00c8005002a000407382e3090a019c33588ff0c6621d2004c00500320054047800101ce0b8c05080bd0ff2161c3f880b10cfe2262000c015000a002c07380010482003c09582c10136005c3698009003a004418e81830fde08140b58434803b0024000812b001e36ac2474009800a006400a800b002e003c000812b0582023c12080e7059a06fc2428277003a123c16f8065043a03042c4860f05360e1c3f780090639007600a80050016005c0958001001e023c12080e7082a019c33586650b1a18b4060806500ba060c3fa84db0645005e00080350255004600283ed000204ac0738415001e023c05080bd0b1e19b40338485084e0a2404b809b058236ac08180ad0151003e0008c2b020e06fc07d80a9000230ac0df812b02aa09f416082410a9200a2000c00b0256003c62780110002005c36785650f2218341b7812e802f00141ab80e70169004600c87470e920d2c0b1400f8016003600a87ba801704c4007800d07ea005c0c98daf1856002c16c81bf05ae10ec08580e104160cdc123801109de0c72005c00d0016003a006c0050002003c073801d033a023c013800d06f20094050821b095603c4015400d800a00740138001033a023c00780e7001a007c050821b095603cc0f6401f859a008416d400d800200740ce8101001e00bc0c68063001a022c18e83f909aa1242006c461003e0032017c00501ce0074013819d011e03cc25580a3030200ae5a48adb154628740ca85f4804b06fc16b802181da118419b83f9063900760028001002e06141e48daf1856041c01d81e703fe008416c4017802a0014007800101ce2bdc49c8a99002e00140738939003a01fc6d782650399007600283f501ce0a8c0cb808b020213640d6853b161d003e00a80050032039c1c8800f15ee2c0c54c821107d2045c01b801d004a2b2c0cb808f143204b42d685b30b6a2f442c98129018607dc0ff80f303ae12ac05181df02ee036c13d85d10b46169c285858b044e20740694025800a00540738a9915ee01340028019002a039c03f89bd05260a542208a99006e045c1f48211126e2bdc1c880f3006604b44fb85ad0b66077c32f80db0ba2168c05885790c6a074c28c851b07362bd41dc821307fa13ac58683f3071d007600a800501ce003c54c893915ee000400bc19f1612066404b8101143217d42d9812904ce07da007c025002e064c0c3801d00560544007402b804a005c0c3802703260314015854d18560b62013c00503f607fc068400f82a6196417d86630166264c4c381cf001d00760128017030e064c5978a9d13f60fec5698151013e2afa00bc019004e2cbc54e89fb003a028c0718017030a2b4c0398176804f00644408027154a28145ad80a5014600bc4e5809301662dfc31785ad02d605445f38b591a222b1a017c01901c6061450f8ae3038217d2013c027001f00540fb85e30bc22f1c5e8812d001d009e00281ff030200645008aa31692028c09682970b5a271c5e881851a5e2b6a012c0050032000410d80a101ce0e4401281ff01e6043c5a28941164e12ac2d1829505260a5c2bc8b4903ae061c56d4025800a000410d8025165e2a74593820102ce0a9c4c48153157e011c09e812c804b00540fb85e30bc22f1c5e8800f02ce04b40f28992801f2a9400789b5076606143188a94801f0064048829702e62aac0c38a94801b09f408a400b801a002c054400d801a03ec043838102e1002e0058171001e176406f402180320054098819d043602145518b27138e2d2405480930d0e09242d982ad0b31007e2a680d0802b001400c80150192007c10c8039011e00f40738d65031e06140178027007e162430781b3053a136c10e8d470042009201fc00501ce030405e841b03c900f600c80050072032400f821901ce293c53c818f030a001c5158a3f14e600dc30385ad17a234cc3c583b5151100e600c8005003e08640e6402f803200540648ab5074a2aaa013c019002a032457783a515d100860028019002a0864064822f14420e9405d401f803200142978165002a007c242810b03b60fcc1fa83eb1a8e009401082e301ce048c0d0866b0ece0ec42d7882a804300546a3802500420442012c019002a0e4c3d9821310dd008600c8005043e06845af87b90a9a1dd45a2401f80420fcc00a83f51a8e0fac1fb83d7003e00bc0c38193004a0e940138039156e2a9c54b8ab9086e0ffc108811b007a171432384dd09c221ba01cc019002a351c1eb80390b5a16d42db8bd10186179c01e8af115e62b941ff803700b601ec245403d800a006401e81f1138a2d0c0488d20807b006469981730122275a01cc56b025a2732013c0050032039c4ea8ab303522bb404885811a150096002801901ce009c5b38b5915522b9c0d48024804f006400280e7002a351c0648027153a2a945568a9507662abc0f88211086e0ffc08d8d33012617140a485f90c8e016c27087610f66209410080e8804f059c00282a70a0a0bec331889d03e2009c685402f800a006400a801f01ce00841f583f507ee0f0c5ea81f10076173c01e85ad17a200fc699803900fe00bc1d289bd160e2a6413780930b2e010c02a8403157500be0178b10807f005458a83a5161500f600a803d074a2c0c0968a98807b2c140968a9a8073)) (q (ReplayFast.packedGroup 4 0x1643980130f69000e39d8001000600143aa400380261d9a000c00d00020e4c00980088003001c00182150002002c0018011072e18d45ec80170019000e00183930012004c00640038006083c0954005802a01c400240198346001200bc36b0031004e109801880230e0c00c400f841a0012005c01510d5002600a887a800f005443a4003800a006400a800104820b8c004800b001e000c00380e700ea076431986410c76163c60480bf0142045400c860114ea0b7414b807c80070194059803100ea0ce408a802313da000c2aa400f8002002c1718075022a26ca005c00105c6002c03a800501ce0454529400b8002023c00482e3031e061400280150032001c0738115001607a403a81d9083e29d45438915122628bc52083830c661fe40728211005a0a446ce815b0c6a190402280790b5a01b45e88569105a035406580f50cde031a005c019002a001407385fb10e90026000826105c6002400a800500321054073807503b20e0c1cd863b1812015c14b811514e9002600082e304d200240098005002a006420a80e700ea076416889bf12b20e0c3fc81d103c6054c0af80e5137218244db4009800a006400a808f0002105407382e3048200241a888d703b20e0c1cd87f90bf618ec604806701f212141bc8289002a1bc43024009823e) (q (ReplayFast.packedGroup 1 0x140fd801b001e17bc6048003000e0002004c1810009001e2b08082800b00040018095000615840004003800600145c086410be6045400c8203045d) (ReplayFast.packedGroup 0 0x8009045a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19099 : (runProg 6 (evenMask 217) (s19099,get4 s19099 0) p19099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h40 h64 h74 h78 h79 h84 h87 h90 h92 h94 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u90 (R u84 Z1441 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1450 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1453 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1454 84) 90) 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s19099 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5424 u22 22) u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1578,(R Z7146 u40 40),Z1578,Z1578⟩,(R u49 Z2578 49),Z3653⟩,⟨⟨(R u65 Z227 65),(R Z5657 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1913,(R Z7388 u16 16),Z1913,Z1913⟩,Z2784,Z3864⟩,⟨⟨(R u78 Z699 78),(R Z6026 u64 64),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7664,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u43 Z3009 43),(R Z4516 u96 96)⟩,⟨⟨Z1093,(R Z6812 u40 40),Z1093,Z1093⟩,(R u45 Z2330 45),Z3372,(R Z5008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5524 u23 23) u87 87) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1744,(R (R Z7279 u40 40) u74 74),Z1744,Z1744⟩,(R Z2651 u20 20),Z3707⟩,⟨⟨Z300,(R Z5713 u96 96),Z300,Z300⟩,⟨(R Z1969 u40 40),(R (R Z7460 u64 64) u94 94),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R (R Z2861 u40 40) u64 64),(R Z4078 u76 76)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6406,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z2212 43),(R Z7711 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3139 109),Z4658⟩,⟨⟨Z1201,(R Z6877 u64 64),Z1201,Z1201⟩,Z2479,Z3460,(R Z5038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5543 u23 23) u87 87) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u107 Z1815 107),(R (R Z7331 u16 16) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2714 113),Z3764⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z5761 u96 96),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R Z2017 u40 40),(R Z7535 u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2884,(R (R Z4215 u79 79) u96 96)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z6605 u40 40),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u107 Z2238 107),(R (R Z7793 u64 64) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3209 u94 94) u110 110),(R (R Z4928 u76 76) u79 79)⟩,⟨⟨(R Z1382 u28 28),(R (R Z7003 u40 40) u94 94),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2509 113),Z3517,(R (R Z5250 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5562 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1875,(R (R Z7366 u16 16) u94 94),Z1875,Z1875⟩,(R Z2760 u22 22),Z3818⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z5805,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨Z2078,(R Z7611 u64 64),Z2078,Z2078⟩,Z2952,(R (R Z4380 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z6742 u40 40),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u45 Z2299 45),(R Z7826 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 Z3293 127),(R (R (R Z4973 u23 23) u76 76) u87 87)⟩,⟨⟨Z1503,(R Z7060 u16 16),Z1503,Z1503⟩,(R u49 Z2528 49),Z3598,(R Z5285 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5429 u22 22) u23 23) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7158 u40 40),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u49 Z2591 49),Z3660⟩,⟨⟨(R u65 Z237 65),(R (R Z5665 u91 91) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u109 Z1930 109),(R Z7392 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2810 u23 23),Z3874⟩,⟨⟨(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110),Z6118,(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u74 74) 78) u94 94) u110 110)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7674 u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3073 u64 64),(R Z4561 u96 96)⟩,⟨⟨Z1127,(R (R Z6850 u40 40) u94 94),Z1127,Z1127⟩,(R u45 Z2335 45),Z3393,(R (R (R Z5018 u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5528 u23 23) u87 87) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1768,(R (R Z7301 u16 16) u40 40),Z1768,Z1768⟩,(R u84 Z2670 84),Z3713⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z5723,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1975,(R Z7474 u40 40),Z1975,Z1975⟩,Z2868,(R Z4104 u76 76)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z6426 u40 40),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u43 Z2217 43),(R Z7771 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u127 (R u109 Z3147 109) 127),(R Z4684 u124 124)⟩,⟨⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z6895 u40 40),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,(R (R Z2483 u110 110) u111 111),Z3465,(R (R (R (R Z5223 u23 23) u79 79) u87 87) u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5547 u23 23) u87 87) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u107 Z1828 107),(R Z7336 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2725 113),Z3771⟩,⟨⟨(R u65 Z449 65),(R Z5768 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z2025,(R (R Z7556 u40 40) u64 64),Z2025,Z2025⟩,Z2891,(R Z4232 u79 79)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z6667 u40 40),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u43 Z2244 43),(R Z7804 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u127 Z3242 127),(R (R (R Z4934 u76 76) u79 79) u124 124)⟩,⟨⟨Z1466,(R Z7015 u64 64),Z1466,Z1466⟩,(R u113 Z2513 113),Z3545,(R (R (R Z5255 u79 79) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R (R Z5569 u23 23) u87 87) u124 124),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1882,(R (R Z7371 u16 16) u40 40),Z1882,Z1882⟩,Z2770,Z3830⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5835 u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z2086,(R Z7619 u40 40),Z2086,Z2086⟩,Z2963,(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R Z6767 u16 16),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u45 Z2308 45),(R (R Z7836 u40 40) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3317,(R (R (R Z4977 u23 23) u76 76) u87 87)⟩,⟨⟨(R Z1514 u94 94),(R Z7065 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u49 Z2532 49),Z3614,(R (R Z5295 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5477 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7165,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2616 113),Z3674⟩,⟨⟨(R u8 Z251 8),(R Z5678 u91 91),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1949,(R (R Z7397 u16 16) u64 64),Z1949,Z1949⟩,(R u127 Z2827 127),Z3878⟩,⟨⟨(R Z749 u16 16),(R Z6242 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2175,(R Z7681 u64 64),Z2175,Z2175⟩,(R (R Z3077 u28 28) u64 64),(R Z4612 u124 124)⟩,⟨⟨Z1134,(R Z6862 u64 64),Z1134,Z1134⟩,(R u45 (R u43 Z2395 43) 45),Z3410,(R Z5025 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5533 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1778,(R Z7308 u16 16),Z1778,Z1778⟩,(R u49 Z2682 49),Z3735⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z5729 u124 124),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1985,(R (R Z7478 u40 40) u64 64),Z1985,Z1985⟩,Z2875,(R (R Z4112 u76 76) u124 124)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z6442,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u43 Z2224 43),(R Z7778 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3176,Z4704⟩,⟨⟨(R Z1279 u26 26),(R (R Z6926 u16 16) u40 40),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u49 Z2491 49),Z3491,(R (R (R Z5227 u23 23) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5552 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1853,(R Z7340 u16 16),Z1853,Z1853⟩,Z2737,Z3795⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5776 u96 96) u124 124),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z2038,(R Z7587 u64 64),Z2038,Z2038⟩,(R u113 Z2921 113),(R (R Z4244 u79 79) u124 124)⟩,⟨⟨(R u84 Z1021 84),(R Z6706 u64 64),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u43 Z2248 43),(R Z7811 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u127 Z3252 127),(R (R Z4962 u22 22) u76 76)⟩,⟨⟨Z1472,(R Z7023 u40 40),Z1472,Z1472⟩,(R u113 Z2517 113),Z3557,(R (R Z5265 u79 79) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5577 u23 23) u87 87),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1887,(R (R Z7377 u16 16) u40 40),Z1887,Z1887⟩,Z2775,Z3847⟩,⟨⟨(R u45 Z633 45),(R Z5860 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z2096,(R Z7631 u64 64),Z2096,Z2096⟩,(R u90 Z2979 90),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨Z1042,(R (R Z6773 u16 16) u40 40),Z1042,Z1042⟩,⟨(R u45 Z2312 45),(R (R Z7841 u40 40) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3322,(R (R Z4998 u76 76) u91 91)⟩,⟨⟨Z1523,(R Z7089 u40 40),Z1523,Z1523⟩,(R u113 Z2552 113),Z3618,(R Z5305 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5504 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7232 u40 40) u74 74),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2636,Z3682⟩,⟨⟨(R u78 Z282 78),(R Z5700 u91 91),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1964 u40 40),(R Z7428 u40 40),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2841,(R (R Z4056 u76 76) u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6302,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z2202 u110 110),(R Z7701 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u45 Z3124 45),Z4632⟩,⟨⟨(R Z1143 u94 94),(R Z6871 u40 40),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R (R Z2458 u16 16) u64 64),Z3434,(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5538 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1782,(R (R Z7323 u16 16) u94 94),Z1782,Z1782⟩,(R u49 Z2700 49),Z3760⟩,⟨⟨(R u8 Z365 8),(R Z5747 u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1993 u110 110),(R Z7488 u64 64),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2880,(R (R Z4208 u79 79) u91 91)⟩,⟨⟨(R u90 Z927 90),(R Z6470 u40 40),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z2229 107),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3189,(R Z4724 u124 124)⟩,⟨⟨(R u92 (R u90 Z1337 90) 92),(R Z6958 u64 64),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u49 Z2505 49),Z3498,(R (R (R (R Z5232 u23 23) u79 79) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5557 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1863 u40 40),(R (R Z7347 u16 16) u40 40),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2751,Z3811⟩,⟨⟨(R u43 Z522 43),(R (R Z5786 u96 96) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z2046 u111 111),(R (R Z7604 u64 64) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u113 Z2937 113),(R (R Z4324 u22 22) u91 91)⟩,⟨⟨(R u84 Z1025 84),(R Z6730 u64 64),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z2252 43),(R Z7818 u40 40),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u127 (R Z3261 u111 111) 127),(R (R (R (R Z4969 u23 23) u76 76) u87 87) u96 96)⟩,⟨⟨Z1477,(R Z7053 u16 16),Z1477,Z1477⟩,(R u49 Z2523 49),Z3574,(R (R Z5271 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5582 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u45 Z1892 45),(R (R Z7384 u16 16) u40 40),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2780,Z3859⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5978,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z2100 u72 72),(R Z7656 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u90 Z2991 90),(R Z4484 u91 91)⟩,⟨⟨(R Z1067 u22 22),(R (R Z6778 u16 16) u64 64),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z2325 109),(R Z7850 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3327,(R Z5004 u76 76)⟩,⟨⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z7117 u64 64),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u113 Z2556 113),Z3635,(R (R (R Z5420 u22 22) u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5426 u22 22) u23 23) u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1584,(R Z7151 u64 64),Z1584,Z1584⟩,(R u49 Z2579 49),Z3654⟩,⟨⟨(R u65 Z231 65),(R (R Z5660 u91 91) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u109 Z1918 109),(R Z7389 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2786,Z3866⟩,⟨⟨(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110),Z6050,(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u74 74) 78) u94 94) u110 110)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7667 u40 40),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u127 (R u107 Z3037 107) 127),Z4518⟩,⟨⟨(R Z1094 u87 87),(R Z6823 u40 40),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u45 Z2331 45),Z3375,(R (R Z5009 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5525 u23 23) u87 87) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1748,(R (R Z7286 u64 64) u74 74),Z1748,Z1748⟩,(R Z2652 u20 20),Z3708⟩,⟨⟨(R u8 Z302 8),Z5717,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1970,(R Z7462 u40 40),Z1970,Z1970⟩,(R (R Z2864 u40 40) u64 64),(R Z4086 u76 76)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6414 u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z2213 43),(R (R Z7722 u40 40) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3141 109),Z4660⟩,⟨⟨(R u8 Z1221 8),(R Z6880 u64 64),(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2480,Z3462,(R (R Z5039 u76 76) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5544 u23 23) u87 87) u96 96),Z88,Z88⟩,⟨(R u107 Z1818 107),(R Z7332 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2718 113),Z3765⟩,⟨⟨Z406,(R Z5763 u96 96),Z406,Z406⟩,⟨(R Z2018 u40 40),(R (R Z7538 u64 64) u94 94),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2886,(R Z4220 u79 79)⟩,⟨⟨(R Z960 u20 20),(R Z6606 u40 40),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7795 u64 64) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R (R Z3210 u94 94) u110 110),(R (R Z4929 u76 76) u79 79)⟩,⟨⟨(R Z1383 u28 28),(R Z7005 u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2510 113),Z3519,(R (R Z5251 u79 79) u91 91)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5563 u23 23) u87 87) u124 124),Z139,Z139⟩,⟨Z1876,(R (R Z7367 u16 16) u94 94),Z1876,Z1876⟩,Z2762,Z3823⟩,⟨⟨Z567,Z5812,Z567,Z567⟩,⟨Z2080,(R Z7612 u40 40),Z2080,Z2080⟩,Z2957,(R (R (R Z4384 u23 23) u87 87) u96 96)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R Z6747 u64 64),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u45 Z2300 45),(R Z7829 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u127 Z3298 127),(R (R (R Z4974 u23 23) u76 76) u87 87)⟩,⟨⟨Z1506,(R (R Z7062 u16 16) u40 40),Z1506,Z1506⟩,(R u49 Z2529 49),Z3601,(R (R Z5289 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5452 u22 22) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7159 u40 40),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2602 113),Z3668⟩,⟨⟨(R u65 Z239 65),(R (R Z5666 u91 91) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u109 Z1931 109),(R Z7393 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u127 Z2815 127),Z3875⟩,⟨⟨(R Z746 u16 16),(R Z6146 u40 40),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7675 u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3074 u28 28) u64 64),Z4592⟩,⟨⟨Z1128,(R Z6852 u94 94),Z1128,Z1128⟩,(R u45 Z2337 45),Z3395,(R Z5021 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5529 u23 23) u87 87) u91 91) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1769,(R Z7303 u16 16),Z1769,Z1769⟩,(R u84 Z2673 84),Z3716⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z5725,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1979,(R Z7475 u40 40),Z1979,Z1979⟩,Z2870,(R Z4105 u76 76)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z6430,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u43 Z2218 43),(R Z7772 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3150 109),Z4688⟩,⟨⟨Z1254,(R Z6900 u64 64),Z1254,Z1254⟩,(R (R Z2484 u110 110) u111 111),Z3467,(R (R (R Z5224 u23 23) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1837,(R (R Z7337 u16 16) u40 40),Z1837,Z1837⟩,(R u113 Z2726 113),Z3773⟩,⟨⟨Z463,(R (R Z5771 u96 96) u124 124),Z463,Z463⟩,⟨Z2026,(R Z7572 u40 40),Z2026,Z2026⟩,Z2893,(R Z4236 u79 79)⟩,⟨⟨(R u84 Z1018 84),(R (R Z6669 u40 40) u64 64),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u43 Z2245 43),(R Z7805 u40 40),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u127 Z3244 127),(R (R Z4935 u76 76) u79 79)⟩,⟨⟨Z1467,(R Z7016 u40 40),Z1467,Z1467⟩,(R u113 Z2514 113),Z3546,(R (R Z5256 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5570 u23 23) u87 87),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1884,(R Z7372 u16 16),Z1884,Z1884⟩,Z2771,Z3831⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5841,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z2087,(R (R Z7622 u40 40) u64 64),Z2087,Z2087⟩,(R Z2968 u26 26),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨(R u84 Z1034 84),(R Z6768 u16 16),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z2309 45),(R Z7837 u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3318,(R (R Z4991 u76 76) u91 91)⟩,⟨⟨(R Z1515 u94 94),(R Z7066 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2549 113),Z3615,(R Z5296 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5486 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7166 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2617 113),Z3675⟩,⟨⟨(R u8 Z260 8),(R Z5685 u91 91),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1950,(R Z7414 u94 94),Z1950,Z1950⟩,(R u127 Z2830 127),Z3879⟩,⟨⟨Z750,(R (R Z6289 u16 16) u64 64),Z750,Z750⟩,⟨Z2176,(R Z7684 u64 64),Z2176,Z2176⟩,(R (R Z3078 u28 28) u64 64),Z4614⟩,⟨⟨Z1137,(R Z6863 u40 40),Z1137,Z1137⟩,Z2435,Z3417,(R (R Z5026 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5535 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1779,(R (R Z7314 u16 16) u40 40),Z1779,Z1779⟩,(R u49 Z2687 49),Z3756⟩,⟨⟨(R u8 Z354 8),Z5730,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1988,(R Z7482 u64 64),Z1988,Z1988⟩,Z2876,(R Z4116 u76 76)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z6446 u64 64),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u43 Z2225 43),(R (R Z7781 u64 64) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3179 u64 64),(R Z4710 u124 124)⟩,⟨⟨(R u90 Z1286 90),(R (R Z6931 u16 16) u64 64),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u49 Z2495 49),Z3493,(R (R (R Z5229 u23 23) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5554 u23 23) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1858 u40 40),(R (R Z7342 u16 16) u64 64),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2742,Z3799⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5777 u96 96),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z2041,(R (R Z7599 u40 40) u94 94),Z2041,Z2041⟩,(R u113 Z2924 113),(R Z4246 u79 79)⟩,⟨⟨(R u84 Z1022 84),Z6713,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u43 Z2249 43),Z7812,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u127 Z3255 127),(R (R Z4964 u22 22) u76 76)⟩,⟨⟨Z1473,(R (R Z7026 u40 40) u64 64),Z1473,Z1473⟩,(R u113 Z2518 113),Z3559,(R Z5266 u79 79)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5578 u23 23) u87 87) u124 124),Z194,Z194⟩,⟨Z1888,(R Z7379 u16 16),Z1888,Z1888⟩,Z2776,Z3848⟩,⟨⟨(R u45 Z634 45),(R Z5866 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z2097 u72 72),(R Z7632 u64 64),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u90 Z2982 90),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R Z6775 u16 16),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z2322 109),(R Z7845 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3324,(R (R (R Z4999 u76 76) u91 91) u124 124)⟩,⟨⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z7101 u40 40),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R u113 Z2553 113),Z3619,(R (R Z5307 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5521 u23 23) u87 87) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2640,Z3683⟩,⟨⟨(R u78 Z290 78),(R Z5708 u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1965 u40 40),(R Z7433 u64 64),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2844,(R (R (R Z4068 u23 23) u76 76) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6326 u40 40),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z7704 u64 64) u94 94),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R u45 Z3125 45),Z4636⟩,⟨⟨Z1144,(R Z6872 u40 40),Z1144,Z1144⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3436,(R (R Z5033 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5539 u23 23) u87 87) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1784,(R Z7324 u16 16),Z1784,Z1784⟩,(R u113 Z2708 113),Z3761⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z5750 u124 124),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R Z1994 u110 110),(R Z7506 u40 40),(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2881,(R Z4210 u79 79)⟩,⟨⟨Z936,(R Z6490 u64 64),Z936,Z936⟩,⟨(R u107 Z2232 107),(R Z7787 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3195,(R (R (R (R Z4923 u23 23) u76 76) u79 79) u87 87)⟩,⟨⟨(R u92 (R u90 Z1348 90) 92),(R Z6965 u40 40),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u113 Z2506 113),Z3500,(R (R (R Z5233 u23 23) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5559 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1864,(R (R Z7362 u16 16) u94 94),Z1864,Z1864⟩,(R Z2756 u22 22),Z3813⟩,⟨⟨(R u43 Z525 43),Z5794,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z2047 u111 111),(R Z7606 u40 40),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2946,(R Z4352 u22 22)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R Z6732 u16 16),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u107 Z2269 107),(R Z7819 u40 40),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u127 (R Z3262 u111 111) 127),(R (R (R Z4970 u23 23) u76 76) u87 87)⟩,⟨⟨Z1489,(R Z7056 u16 16),Z1489,Z1489⟩,(R u49 Z2524 49),Z3575,(R (R Z5272 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5584 u23 23) u87 87) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u45 Z1898 45),(R (R Z7385 u16 16) u40 40),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2781,Z3860⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z6005 u40 40),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z2101 u72 72),(R (R Z7659 u64 64) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u90 Z2992 90),(R Z4496 u91 91)⟩,⟨⟨Z1077,(R Z6787 u40 40),Z1077,Z1077⟩,⟨(R u109 Z2326 109),(R Z7851 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3328,(R Z5005 u76 76)⟩,⟨⟨Z1572,(R (R Z7139 u40 40) u94 94),Z1572,Z1572⟩,(R u113 Z2558 113),Z3639,(R (R (R (R Z5421 u22 22) u23 23) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5427 u22 22) u23 23) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R (R Z1619 u79 79) u87 87) u91 91) u96 96),(R Z7152 u40 40),(R (R (R (R Z1619 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1619 u79 79) u87 87) u91 91) u96 96)⟩,(R u49 Z2587 49),Z3656⟩,⟨⟨(R u65 Z232 65),(R (R Z5663 u91 91) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u109 Z1924 109),(R Z7390 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2787,Z3868⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z6078 u40 40),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7672 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u127 (R u107 Z3042 107) 127),(R Z4554 u96 96)⟩,⟨⟨Z1124,(R Z6828 u64 64),Z1124,Z1124⟩,(R u45 Z2332 45),Z3378,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5526 u23 23) u87 87) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1754,(R (R Z7289 u64 64) u74 74),Z1754,Z1754⟩,(R u84 Z2664 84),Z3710⟩,⟨⟨(R u8 Z305 8),Z5719,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1972,(R Z7468 u40 40),Z1972,Z1972⟩,(R (R Z2865 u40 40) u64 64),(R Z4088 u76 76)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6418,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z2214 43),(R Z7726 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u127 (R u109 Z3143 109) 127),Z4676⟩,⟨⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z6883 u64 64),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,Z2481,Z3463,(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5545 u23 23) u87 87) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u107 Z1819 107),(R (R Z7334 u16 16) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2719 113),Z3767⟩,⟨⟨(R u1 Z414 1),(R (R Z5765 u96 96) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z2020 u40 40),(R Z7540 u40 40),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2888,(R Z4222 u79 79)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z6630 u40 40),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2242,(R Z7797 u40 40),Z2242,Z2242⟩,(R u127 Z3239 127),(R (R Z4930 u76 76) u79 79)⟩,⟨⟨(R Z1384 u28 28),(R (R Z7008 u64 64) u94 94),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2511 113),Z3521,(R (R Z5252 u79 79) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R Z5564 u23 23) u87 87),Z141,Z141⟩,⟨Z1879,(R (R Z7368 u16 16) u94 94),Z1879,Z1879⟩,Z2764,Z3828⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5830,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z2081,(R Z7617 u64 64),Z2081,Z2081⟩,Z2958,(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R u84 Z1031 84),(R (R Z6758 u40 40) u74 74),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z2301 45),(R Z7833 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3304,(R (R (R Z4975 u23 23) u76 76) u87 87)⟩,⟨⟨Z1507,(R Z7063 u16 16),Z1507,Z1507⟩,(R u49 Z2530 49),Z3602,(R Z5290 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5458 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7160 u40 40),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2613 113),Z3671⟩,⟨⟨Z244,(R (R Z5668 u91 91) u96 96),Z244,Z244⟩,⟨Z1939,(R (R Z7394 u16 16) u64 64),Z1939,Z1939⟩,(R u127 Z2818 127),Z3876⟩,⟨⟨(R Z747 u16 16),(R Z6166 u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2155,(R Z7676 u40 40),Z2155,Z2155⟩,(R (R Z3075 u28 28) u64 64),Z4604⟩,⟨⟨Z1131,(R (R Z6855 u64 64) u94 94),Z1131,Z1131⟩,(R u45 (R u43 Z2383 43) 45),Z3397,(R Z5022 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5530 u23 23) u87 87) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1770,(R Z7305 u16 16),Z1770,Z1770⟩,(R Z2675 u124 124),Z3719⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5726,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1981,(R Z7476 u40 40),Z1981,Z1981⟩,Z2872,(R Z4107 u76 76)⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z6434,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u43 Z2222 43),(R (R Z7775 u64 64) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3151 109),Z4696⟩,⟨⟨(R Z1275 u26 26),(R Z6920 u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R (R Z2485 u110 110) u111 111),Z3488,(R (R (R (R Z5225 u23 23) u79 79) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5549 u23 23) u87 87) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1841,(R Z7338 u16 16),Z1841,Z1841⟩,Z2734,Z3793⟩,⟨⟨Z474,(R Z5772 u96 96),Z474,Z474⟩,⟨Z2032,(R Z7577 u64 64),Z2032,Z2032⟩,(R u49 Z2902 49),(R Z4240 u79 79)⟩,⟨⟨(R u84 Z1019 84),(R Z6686 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u43 Z2246 43),Z7808,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u127 Z3246 127),(R (R (R (R Z4952 u22 22) u23 23) u76 76) u87 87)⟩,⟨⟨Z1468,(R Z7021 u64 64),Z1468,Z1468⟩,(R u113 Z2515 113),Z3553,(R Z5260 u79 79)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5573 u23 23) u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1885,(R Z7374 u16 16),Z1885,Z1885⟩,Z2773,Z3832⟩,⟨⟨Z618,(R Z5847 u124 124),Z618,Z618⟩,⟨Z2089,(R Z7626 u64 64),Z2089,Z2089⟩,(R Z2971 u26 26),(R (R Z4408 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R (R Z6770 u16 16) u94 94),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u45 Z2310 45),(R Z7838 u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3320,(R (R Z4996 u76 76) u91 91)⟩,⟨⟨(R Z1516 u94 94),(R (R Z7067 u16 16) u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2550 113),Z3616,(R Z5298 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5495 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7172 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2628,Z3677⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z5691 u91 91),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1961,(R Z7417 u40 40),Z1961,Z1961⟩,(R Z2836 u87 87),Z3881⟩,⟨⟨(R (R (R (R Z828 u72 72) u76 76) u79 79) u96 96),(R (R Z6291 u16 16) u64 64),(R (R (R (R Z828 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z828 u72 72) u76 76) u79 79) u96 96)⟩,⟨Z2177,(R Z7686 u64 64),Z2177,Z2177⟩,Z3105,Z4616⟩,⟨⟨Z1140,(R Z6869 u40 40),Z1140,Z1140⟩,(R (R Z2456 u40 40) u64 64),Z3418,(R Z5027 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5536 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1780,(R Z7320 u16 16),Z1780,Z1780⟩,(R u49 Z2688 49),Z3758⟩,⟨⟨(R u8 Z356 8),(R Z5735 u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1990 u110 110),(R Z7485 u64 64),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2877,(R (R (R Z4200 u23 23) u79 79) u87 87)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z6466,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u107 Z2226 107),(R (R Z7782 u40 40) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3181 u64 64),(R Z4712 u124 124)⟩,⟨⟨(R Z1306 u91 91),(R Z6940 u40 40),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u49 Z2496 49),Z3495,(R (R (R Z5230 u23 23) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5555 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1859 u40 40),(R (R Z7344 u16 16) u94 94),(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2746,Z3800⟩,⟨⟨(R u43 Z516 43),(R (R Z5780 u96 96) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z2043 u111 111),(R Z7600 u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u113 Z2928 113),(R Z4248 u79 79)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R Z6715 u16 16),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u43 Z2250 43),(R Z7814 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u127 (R Z3258 u111 111) 127),(R (R (R (R Z4967 u23 23) u76 76) u87 87) u91 91)⟩,⟨⟨Z1474,(R Z7030 u64 64),Z1474,Z1474⟩,(R u113 Z2521 113),Z3560,(R (R Z5269 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5579 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1889,(R (R Z7382 u16 16) u64 64),Z1889,Z1889⟩,Z2778,Z3854⟩,⟨⟨(R u45 Z637 45),(R Z5869 u124 124),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z2098 u72 72),(R Z7637 u40 40),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2989,(R Z4470 u91 91)⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R Z6776 u16 16),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z2323 109),(R Z7847 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3325,(R (R Z5000 u76 76) u91 91)⟩,⟨⟨(R (R Z1543 u14 14) u22 22),(R Z7106 u64 64),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,(R u113 Z2554 113),Z3620,(R (R Z5310 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5522 u23 23) u87 87) u91 91) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1731,(R (R Z7266 u40 40) u74 74),Z1731,Z1731⟩,Z2645,Z3684⟩,⟨⟨(R u78 Z293 78),(R Z5710 u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1966 u40 40),(R (R Z7455 u40 40) u94 94),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2847,(R (R Z4074 u76 76) u91 91)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6350,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z2204 u74 74) u110 110),Z7707,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u127 (R u109 Z3134 109) 127),(R Z4640 u124 124)⟩,⟨⟨(R Z1146 u94 94),(R (R Z6873 u40 40) u64 64),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3437,(R Z5034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5540 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u43 Z1789 43),(R (R Z7326 u16 16) u40 40),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2712 113),Z3762⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z5755 u96 96),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R Z1995 u110 110),(R Z7511 u64 64),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2882,(R (R Z4213 u79 79) u96 96)⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z6586 u94 94),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u107 Z2233 107),(R (R Z7790 u64 64) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3207 u94 94) u110 110),(R (R Z4926 u76 76) u79 79)⟩,⟨⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R Z6976 u40 40),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,(R u113 Z2507 113),Z3501,(R (R Z5247 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5560 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1869,(R (R (R Z7364 u16 16) u40 40) u94 94),Z1869,Z1869⟩,(R Z2757 u22 22),Z3816⟩,⟨⟨(R u43 Z530 43),Z5800,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z2048 u111 111),Z7607,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2947,(R Z4355 u22 22)⟩,⟨⟨(R u84 Z1027 84),Z6733,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u107 Z2270 107),(R Z7820 u40 40),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u127 (R Z3263 u111 111) 127),(R (R (R Z4971 u23 23) u76 76) u87 87)⟩,⟨⟨Z1490,(R Z7057 u16 16),Z1490,Z1490⟩,(R u49 Z2525 49),Z3578,(R (R (R Z5274 u79 79) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5653 u91 91) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u45 Z1899 45),(R (R Z7386 u16 16) u40 40),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2782,Z3861⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z6006 u40 40),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z2102,Z7662,Z2102,Z2102⟩,(R Z2993 u124 124),(R Z4508 u91 91)⟩,⟨⟨(R Z1090 u87 87),(R Z6792 u64 64),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z2327 109),(R Z7852 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3339,(R Z5006 u76 76)⟩,⟨⟨Z1573,(R Z7141 u94 94),Z1573,Z1573⟩,Z2575,Z3641,(R (R (R Z5422 u22 22) u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5428 u22 22) u23 23) u87 87) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1627,(R Z7157 u64 64),Z1627,Z1627⟩,(R u49 Z2588 49),Z3658⟩,⟨⟨(R u65 Z233 65),(R (R Z5664 u91 91) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u109 Z1925 109),(R (R Z7391 u16 16) u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2809 u23 23) u63 63),Z3873⟩,⟨⟨(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110),(R Z6098 u64 64),(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u74 74) 78) u94 94) u110 110)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7673 u40 40),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3054,(R Z4556 u96 96)⟩,⟨⟨Z1125,(R Z6833 u40 40),Z1125,Z1125⟩,(R u45 Z2334 45),Z3392,(R (R Z5013 u76 76) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5527 u23 23) u87 87) u91 91),Z35,Z35⟩,⟨Z1755,(R Z7295 u16 16),Z1755,Z1755⟩,(R u84 Z2667 84),Z3712⟩,⟨⟨(R u8 Z309 8),(R Z5722 u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1973,(R Z7473 u64 64),Z1973,Z1973⟩,(R (R Z2866 u40 40) u64 64),(R Z4100 u76 76)⟩,⟨⟨Z883,Z6422,Z883,Z883⟩,⟨(R u43 Z2216 43),(R (R Z7770 u40 40) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u127 (R u109 Z3145 109) 127),Z4680⟩,⟨⟨(R u84 Z1240 84),(R Z6885 u16 16),(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R (R Z2482 u110 110) u111 111),Z3464,(R (R (R (R Z5208 u22 22) u23 23) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5546 u23 23) u87 87) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u107 Z1827 107),(R Z7335 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2720 113),Z3769⟩,⟨⟨Z429,(R Z5766 u96 96),Z429,Z429⟩,⟨(R Z2021 u40 40),(R Z7546 u40 40),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2889,(R Z4224 u79 79)⟩,⟨⟨(R u84 Z1016 84),(R Z6659 u40 40),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u43 Z2243 43),(R Z7803 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u127 Z3241 127),(R (R Z4931 u76 76) u79 79)⟩,⟨⟨(R Z1385 u28 28),(R Z7010 u40 40),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2512 113),Z3525,(R (R Z5253 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z5566 u23 23) u87 87),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1880,(R (R (R Z7369 u16 16) u64 64) u94 94),Z1880,Z1880⟩,Z2769,Z3829⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5832 u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z2083,(R Z7618 u40 40),Z2083,Z2083⟩,Z2960,(R (R Z4392 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R Z6764 u16 16),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u45 Z2306 45),(R Z7834 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3316 u96 96) u124 124),(R (R (R (R Z4976 u23 23) u76 76) u87 87) u124 124)⟩,⟨⟨(R Z1513 u94 94),(R Z7064 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u49 Z2531 49),Z3613,(R Z5292 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5474 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1678,(R (R Z7162 u40 40) u64 64),Z1678,Z1678⟩,(R u113 Z2614 113),Z3672⟩,⟨⟨Z247,(R (R Z5670 u91 91) u96 96),Z247,Z247⟩,⟨Z1943,(R Z7395 u16 16),Z1943,Z1943⟩,(R u127 Z2821 127),Z3877⟩,⟨⟨(R Z748 u16 16),(R Z6182 u74 74),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2174,(R (R Z7677 u40 40) u64 64),Z2174,Z2174⟩,(R Z3076 u28 28),Z4608⟩,⟨⟨Z1133,(R Z6857 u40 40),Z1133,Z1133⟩,(R u45 (R u43 Z2393 43) 45),Z3399,(R Z5023 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5532 u23 23) u87 87) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1772,(R (R Z7306 u16 16) u64 64),Z1772,Z1772⟩,Z2681,Z3733⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z5728,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1982,(R Z7477 u40 40),Z1982,Z1982⟩,Z2874,(R Z4108 u76 76)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z6438,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u43 Z2223 43),(R (R Z7776 u40 40) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3158,(R Z4700 u124 124)⟩,⟨⟨(R Z1278 u26 26),(R (R Z6923 u16 16) u94 94),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u49 Z2490 49),Z3489,(R (R (R Z5226 u23 23) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5551 u23 23) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1847,(R Z7339 u16 16),Z1847,Z1847⟩,Z2736,Z3794⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5775 u96 96),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z2035,Z7584,Z2035,Z2035⟩,Z2916,(R (R Z4242 u79 79) u124 124)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z6698 u64 64),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u43 Z2247 43),Z7809,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u127 Z3250 127),(R (R Z4959 u22 22) u76 76)⟩,⟨⟨Z1471,(R Z7022 u40 40),Z1471,Z1471⟩,(R u113 Z2516 113),Z3555,(R Z5262 u79 79)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R (R Z5574 u23 23) u87 87) u124 124),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1886,(R (R Z7376 u16 16) u64 64),Z1886,Z1886⟩,Z2774,Z3833⟩,⟨⟨(R u45 Z631 45),(R Z5854 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z2092,(R Z7629 u64 64),Z2092,Z2092⟩,Z2978,(R (R (R Z4412 u23 23) u87 87) u124 124)⟩,⟨⟨(R u84 Z1038 84),(R Z6771 u16 16),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u45 Z2311 45),(R (R Z7839 u40 40) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3321,(R (R Z4997 u76 76) u91 91)⟩,⟨⟨(R Z1517 u94 94),(R Z7081 u64 64),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2551 113),Z3617,(R Z5301 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5499 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7182 u16 16) u40 40) u74 74),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2634,Z3680⟩,⟨⟨(R u78 Z281 78),(R Z5696 u91 91),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1962,(R Z7422 u64 64),Z1962,Z1962⟩,Z2840,(R Z3962 u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6298,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2178,(R Z7687 u64 64),Z2178,Z2178⟩,(R u45 Z3115 45),Z4628⟩,⟨⟨(R Z1142 u94 94),(R Z6870 u40 40),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R (R Z2457 u16 16) u40 40),Z3432,(R Z5029 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5537 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1781,(R Z7321 u16 16),Z1781,Z1781⟩,(R u49 Z2694 49),Z3759⟩,⟨⟨(R u8 Z359 8),Z5741,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1991 u110 110),(R Z7487 u64 64),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2879,(R (R Z4206 u79 79) u91 91)⟩,⟨⟨(R u90 Z926 90),(R Z6469 u40 40),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z2228 107),(R (R Z7783 u40 40) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3182 u64 64),Z4716⟩,⟨⟨(R u92 (R u90 Z1335 90) 92),(R Z6945 u64 64),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u49 Z2499 49),Z3496,(R (R (R Z5231 u23 23) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5556 u23 23) u87 87) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1862 u40 40),(R Z7345 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2748,Z3810⟩,⟨⟨(R u43 Z519 43),(R Z5784 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z2044 u111 111),(R Z7601 u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u113 Z2934 113),(R (R (R Z4316 u22 22) u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R Z6725 u40 40),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u43 Z2251 43),(R Z7816 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u127 (R Z3260 u111 111) 127),(R (R (R Z4968 u23 23) u76 76) u87 87)⟩,⟨⟨Z1475,(R Z7035 u64 64),Z1475,Z1475⟩,Z2522,Z3572,(R (R Z5270 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5581 u23 23) u87 87) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1890,(R (R Z7383 u16 16) u40 40),Z1890,Z1890⟩,Z2779,Z3858⟩,⟨⟨(R u45 Z638 45),Z5903,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z2099 u72 72),(R (R Z7654 u40 40) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u90 Z2990 90),(R Z4472 u91 91)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z6777 u16 16),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z2324 109),(R Z7848 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3326,(R Z5003 u76 76)⟩,⟨⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z7112 u40 40),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u113 Z2555 113),Z3633,(R (R (R (R Z5419 u22 22) u23 23) u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5523 u23 23) u87 87) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1742,(R (R Z7272 u40 40) u74 74),Z1742,Z1742⟩,(R Z2650 u20 20),Z3688⟩,⟨⟨(R Z296 u72 72),(R Z5711 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1967 u40 40),(R Z7457 u94 94),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2853,(R (R Z4076 u76 76) u91 91)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6402,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z2206 u74 74) u110 110),Z7708,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u109 Z3137 109),Z4644⟩,⟨⟨(R Z1147 u94 94),Z6876,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2478,Z3439,(R Z5036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5542 u23 23) u87 87) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1807,(R Z7328 u16 16),Z1807,Z1807⟩,(R u113 Z2713 113),Z3763⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z5757 u96 96),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1996,(R (R Z7533 u40 40) u94 94),Z1996,Z1996⟩,Z2883,(R (R Z4214 u79 79) u96 96)⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R (R Z6598 u64 64) u94 94),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u107 Z2234 107),(R Z7791 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3208 u94 94) u110 110),(R (R (R Z4927 u76 76) u79 79) u96 96)⟩,⟨⟨(R Z1381 u28 28),(R Z6981 u64 64),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2508 113),Z3506,(R (R (R Z5248 u79 79) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5561 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1874,(R (R Z7365 u16 16) u94 94),Z1874,Z1874⟩,(R Z2759 u22 22),Z3817⟩,⟨⟨(R u43 Z531 43),Z5802,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z2077,Z7608,Z2077,Z2077⟩,Z2949,(R (R Z4360 u22 22) u124 124)⟩,⟨⟨(R u84 Z1028 84),Z6735,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u107 Z2273 107),(R (R Z7822 u40 40) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u127 Z3292 127),(R (R (R Z4972 u23 23) u76 76) u87 87)⟩,⟨⟨Z1492,(R (R Z7059 u16 16) u94 94),Z1492,Z1492⟩,(R u49 Z2526 49),Z3589,(R (R Z5275 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5655 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u45 Z1904 45),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2783,Z3863⟩,⟨⟨(R u109 Z664 109),(R Z6007 u40 40),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7663,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2999,(R Z4514 u96 96)⟩,⟨⟨(R Z1091 u87 87),(R Z6800 u40 40),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3357,(R Z5007 u76 76)⟩,⟨⟨Z1575,(R (R Z7144 u64 64) u94 94),Z1575,Z1575⟩,(R u49 Z2576 49),Z3649,(R (R (R Z5423 u22 22) u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19099 ok19099)
