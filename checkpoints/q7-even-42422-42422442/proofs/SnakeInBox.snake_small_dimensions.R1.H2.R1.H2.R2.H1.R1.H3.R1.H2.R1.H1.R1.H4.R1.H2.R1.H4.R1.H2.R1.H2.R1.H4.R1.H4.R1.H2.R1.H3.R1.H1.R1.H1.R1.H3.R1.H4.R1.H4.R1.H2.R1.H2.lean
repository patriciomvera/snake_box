import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s20213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954849988058529820) (lf 57349) (lf 57349)) (node (lf 925713) (lf 1728672) (lf 925713) (lf 925713)) (node (lf 15101272265) (lf 127555966140476) (lf 15101272265) (lf 15101272265)) (lf 9335178535360133824700)) (node (node (lf 11611021453) (lf 7600833264370896437278) (lf 11611021453) (lf 11611021453)) (node (lf 12819341467) (lf 107761266884616) (lf 12819341467) (lf 12819341467)) (lf 1892547) (lf 3424599)) (node (node (lf 12416458901) (lf 1135023662652096552) (lf 12416458901) (lf 12416458901)) (node (lf 5302198343) (lf 90169885884436) (lf 5302198343) (lf 5302198343)) (lf 13429734148749317144620) (lf 89620801191966)) (node (node (lf 126455045701766) (lf 9150539936938691559502) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206735) (lf 9002776810074652622884) (lf 15101206735) (lf 15101206735)) (lf 139104933028021) (lf 1117024662070427760))) (node (node (node (lf 4630618117) (lf 900814488306286620) (lf 4630618117) (lf 4630618117)) (node (lf 29140480991253) (lf 14966636582) (lf 29140480991253) (lf 29140480991253)) (lf 1810635) (lf 3227913)) (node (node (lf 927828394321764486) (lf 8265042151815214858270) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1126004372394033306) (lf 6936714439023520940044) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 6778560549) (lf 3285391)) (node (node (lf 1269907) (lf 9150485875051465343020) (lf 1269907) (lf 1269907)) (node (lf 128106595131529) (lf 134150351650836) (lf 128106595131529) (lf 128106595131529)) (lf 1957999) (lf 1134996726899245086)) (node (node (lf 1400875) (lf 9298240000213807661152) (lf 1400875) (lf 1400875)) (node (lf 1745107) (lf 107763145932836) (lf 1745107) (lf 1745107)) (lf 1040503) (lf 6346391609265000529936))) (node (node (node (lf 1006706695) (lf 1008916274136809500) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025331) (lf 14966816828) (lf 134702591025331) (lf 134702591025331)) (lf 1843421) (lf 3227941)) (node (node (lf 114909770817677) (lf 9150593953745941037086) (lf 114909770817677) (lf 114909770817677)) (node (lf 16980091053) (lf 103363488743436) (lf 16980091053) (lf 16980091053)) (lf 15638257863) (lf 3539325)) (node (node (lf 105014166282383) (lf 9372062976718496792620) (lf 105014166282383) (lf 105014166282383)) (node (lf 15906611397) (lf 828755800662409258) (lf 15906611397) (lf 15906611397)) (lf 62129856946281) (lf 1135001675037114412)) (node (node (lf 7315234829) (lf 1004406080123928584) (lf 7315234829) (lf 7315234829)) (node (lf 729159) (lf 8707664936990316838954) (lf 729159) (lf 729159)) (lf 1121531563521933496) (lf 8264916043329066860560))) (node (node (node (lf 13490069641) (lf 1144046255204073500) (lf 13490069641) (lf 13490069641)) (node (lf 3825623079) (lf 6124949611188743929864) (lf 3825623079) (lf 3825623079)) (lf 1585320401457348696) (lf 3195205)) (node (node (lf 14295408787) (lf 1135001672419213352) (lf 14295408787) (lf 14295408787)) (node (lf 104466222612640) (lf 97866064740366) (lf 104466222612640) (lf 104466222612640)) (lf 1117024664621465828) (lf 1135014318145765392)) (node (node (lf 1400995) (lf 9150666023434607001652) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297862) (lf 12751994942) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132506990739664) (lf 1008919579315667022)) (node (node (lf 1062952877763625100) (lf 1004403881503293454) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1826967) (lf 9002839868166017318962) (lf 1826967) (lf 1826967)) (lf 2056435) (lf 9150539902853831098384)))) (node (node (node (node (lf 1597573) (lf 1134993975837704220) (lf 1597573) (lf 1597573)) (node (lf 1369155862324903952) (lf 1004403882979688484) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 1777865) (lf 127556100358206) (lf 1777865) (lf 1777865)) (lf 14093884496544902398014)) (node (node (lf 43432789811215) (lf 9150359766565317345310) (lf 43432789811215) (lf 43432789811215)) (node (lf 16845873331) (lf 6789068428839538032652) (lf 16845873331) (lf 16845873331)) (lf 1990851) (lf 3408225)) (node (node (lf 14564139145) (lf 1135030259721961512) (lf 14564139145) (lf 14564139145)) (node (lf 15503843527) (lf 6789203541226405904404) (lf 15503843527) (lf 15503843527)) (lf 16980484331) (lf 810737553727979550)) (node (node (lf 2751782921) (lf 9298276019115222040654) (lf 2751782921) (lf 2751782921)) (node (lf 132505178595473) (lf 9002812838871671652388) (lf 132505178595473) (lf 132505178595473)) (lf 139104664461525) (lf 1144052856904466556))) (node (node (node (lf 9463472261) (lf 1080958476085461020) (lf 9463472261) (lf 9463472261)) (node (lf 33538930286613) (lf 1062972119552196658) (lf 33538930286613) (lf 33538930286613)) (lf 1826971) (lf 3375389)) (node (node (lf 1140973577) (lf 9371846796239801221150) (lf 1140973577) (lf 1140973577)) (node (lf 68723570810909) (lf 90169349013516) (lf 68723570810909) (lf 68723570810909)) (lf 15638241445) (lf 3252619)) (node (node (lf 10478020865789331144716) (lf 9371873825534146887724) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7969930299079227113608) (lf 828752502127525924) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523735119) (lf 94568939094056)) (node (node (lf 1417261) (lf 9372081019704308629600) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 9003074047650059616292) (lf 1744981) (lf 1744981)) (lf 17114783987) (lf 8855148803294062952464))) (node (node (node (lf 10134610055) (lf 1080977167783411740) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573461) (lf 14161576004) (lf 134702322573461) (lf 134702322573461)) (lf 2072797) (lf 3244337)) (node (node (lf 936836693155233928) (lf 9298239963929923944478) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8523341855) (lf 127552744914956) (lf 8523341855) (lf 8523341855)) (lf 15503777959) (lf 3441023)) (node (node (lf 8191210140627843072142) (lf 9298059832039456702516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 990906280788394124) (lf 1098971778305130538) (lf 990906280788394124) (lf 990906280788394124)) (lf 7584211025) (lf 927848737702264884)) (node (node (lf 130303739125925) (lf 1004380791624548364) (lf 130303739125925) (lf 130303739125925)) (node (lf 778263) (lf 8560136020396645777450) (lf 778263) (lf 778263)) (lf 1121530463204868280) (lf 7600869285471334072336))) (node (node (node (lf 11476770955) (lf 774706000279437342) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544570589206) (lf 81372987424776) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 8302034753247350751392) (lf 3342661)) (node (node (lf 954862087049461892) (lf 1008905279020367912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 565315) (lf 130851414065166) (lf 565315) (lf 565315)) (lf 1117024664621449416) (lf 13086556188)) (node (node (lf 88255274414894044227608610) (lf 9372062981116543303732) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8781650092016033906830) (lf 15973220462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515) (lf 1008922875703066708)) (node (node (lf 909355) (lf 1071979316391034894) (lf 909355) (lf 909355)) (node (lf 9076798002143725928598) (lf 129754318340146) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14020088513050675347548) (lf 9150593946049359642640)))) (node (node (node (node (lf 1204363) (lf 109955994943516) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 1071979317867429924) (lf 1482805) (lf 1482805)) (node (lf 761883) (lf 127557308317776) (lf 761883) (lf 761883)) (lf 140204310388927)) (node (node (lf 113809185431691) (lf 7600869293167915466782) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819194011) (lf 765699906978791436) (lf 12819194011) (lf 12819194011)) (lf 7315726437) (lf 3514795)) (node (node (lf 972878684649324680) (lf 1144046255204073512) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 57729259987013) (lf 8707691946493453205524) (lf 57729259987013) (lf 57729259987013)) (lf 132507057823917) (lf 927848736225869854)) (node (node (lf 2751766537) (lf 9371954912317672259668) (lf 2751766537) (lf 2751766537)) (node (lf 16175079633) (lf 8707691955289546227748) (lf 16175079633) (lf 16175079633)) (lf 9298276040563618513076) (lf 810727101253779472))) (node (node (node (lf 10000375941) (lf 927840484519739420) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864341) (lf 1044957721445335096) (lf 64325255864341) (lf 64325255864341)) (lf 9224371956932425629850) (lf 3522845)) (node (node (lf 5435957257) (lf 9298086841542593069086) (lf 5435957257) (lf 5435957257)) (node (lf 1548469) (lf 93467883945996) (lf 1548469) (lf 1548469)) (lf 16443547845) (lf 3449251)) (node (node (lf 85837127663780156267462668) (lf 9298113870836938735660) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1925323) (lf 1062939682751217700) (lf 1925323) (lf 1925323)) (lf 140203907735759) (lf 131952334995496)) (node (node (lf 7315234859) (lf 9372081032898448162936) (lf 7315234859) (lf 7315234859)) (node (lf 102762974726248130400632852) (lf 6936741474914936373286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543863466164312) (lf 774698303698042896))) (node (node (node (lf 1122313) (lf 1135023662652096540) (lf 1122313) (lf 1122313)) (node (lf 103915996881045) (lf 1071984269629177960) (lf 103915996881045) (lf 103915996881045)) (lf 778271) (lf 3522869)) (node (node (lf 12013707411) (lf 9372080983420424912926) (lf 12013707411) (lf 12013707411)) (node (lf 17114325151) (lf 81373390077966) (lf 17114325151) (lf 17114325151)) (lf 62129453998121) (lf 107212047613968)) (node (node (lf 15100813471) (lf 8265096207105371308084) (lf 15100813471) (lf 15100813471)) (node (lf 1062970472298741900) (lf 1098976176351641650) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 13577312605488510992464) (lf 1116999922052169780)) (node (node (lf 103915460010125) (lf 1004406080392364044) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038938879508502) (lf 107763548586026) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523833451) (lf 9150395787665754980368))) (node (node (node (lf 13624500363) (lf 954849988058611742) (lf 13624500363) (lf 13624500363)) (node (lf 8120639529) (lf 6125057697579801018376) (lf 8120639529) (lf 8120639529)) (lf 106994141370981130044981282) (lf 3457359)) (node (node (lf 1302679) (lf 1008916274136809512) (lf 1302679) (lf 1302679)) (node (lf 1613893) (lf 801728704534691860) (lf 1613893) (lf 1613893)) (lf 15906726091) (lf 113262784528412)) (node (node (lf 810742502000967812) (lf 9150539933640156676168) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535523123217) (lf 6936723459416915230756) (lf 44535523123217) (lf 44535523123217)) (lf 68727597867061) (lf 1144030864524427348)) (node (node (lf 516111) (lf 1062972117538930708) (lf 516111) (lf 516111)) (node (lf 8120901717) (lf 104465953177656) (lf 8120901717) (lf 8120901717)) (lf 14020088509751603462204) (lf 9298239956233342550032)))) (node (node (node (node (lf 872488965) (lf 136347495235612) (lf 872488965) (lf 872488965)) (node (lf 64325255864371) (lf 1004396186532397094) (lf 64325255864371) (lf 64325255864371)) (node (lf 614427) (lf 134156257230956) (lf 614427) (lf 614427)) (lf 1148553160883421374)) (node (node (lf 711647915559436422) (lf 9150395795362336374814) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1126004373065187498) (lf 10738565132) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 7315693637) (lf 3309929)) (node (node (lf 2080612379) (lf 7822230229749414133804) (lf 2080612379) (lf 2080612379)) (node (lf 57729796874249) (lf 103364025614356) (lf 57729796874249) (lf 57729796874249)) (lf 16980484325) (lf 1080953531370700830)) (node (node (lf 57727112224777) (lf 9298276022413756923988) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353681) (lf 8560136017098110894116) (lf 132506252353681) (lf 132506252353681)) (lf 9298276040562678857908) (lf 1116971880478375952))) (node (node (node (lf 13221666949) (lf 1116991671687872540) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 1044957721713770556) (lf 64324987297813) (lf 64324987297813)) (lf 8389369941) (lf 3473695)) (node (node (lf 88520417992841) (lf 9150539910550412492830) (lf 88520417992841) (lf 88520417992841)) (node (lf 16980091061) (lf 9002839847275296391180) (lf 16980091061) (lf 16980091061)) (lf 7047274535) (lf 3391869)) (node (node (lf 10551960982613777399830) (lf 9298167914032467279916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15906463885) (lf 1062940782262845478) (lf 15906463885) (lf 15906463885)) (lf 1144046262788374734) (lf 139648916504616)) (node (node (lf 3020201997) (lf 1004392885984198664) (lf 3020201997) (lf 3020201997)) (node (lf 8117540287063797563540) (lf 101166210285606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872496543862660726840) (lf 1080943082922639376))) (node (node (node (lf 9740205152083120300036) (lf 1135030259721961500) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 9002857885867424759972) (lf 15839518828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1826975) (lf 3522871)) (node (node (lf 46731190509573) (lf 954857684640038952) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819308705) (lf 10738581518) (lf 12819308705) (lf 12819308705)) (lf 136905372803303) (lf 878288798419763216)) (node (node (lf 15100813457) (lf 8855446060660679245876) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 12349341752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057856721) (lf 1117002671837872200)) (node (node (lf 846771849111306380) (lf 1004392886386851854) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 2023641) (lf 129753781469226) (lf 2023641) (lf 2023641)) (lf 2072827) (lf 9298059812248247402512))) (node (node (node (lf 95117487743115) (lf 1134993975837786142) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622837) (lf 91268592222216) (lf 16711622837) (lf 16711622837)) (lf 1876163) (lf 3424597)) (node (node (lf 12416376981) (lf 1080977167783411752) (lf 12416376981) (lf 12416376981)) (node (lf 117111478853765) (lf 10738630676) (lf 117111478853765) (lf 117111478853765)) (lf 15772246187) (lf 131954482479132)) (node (node (lf 8412526040113556504708) (lf 9150666034429723279432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750363153) (lf 6789167521225479897124) (lf 53331750363153) (lf 53331750363153)) (lf 136905641320661) (lf 1117015865977405536)) (node (node (lf 368657) (lf 122607493185586) (lf 368657) (lf 368657)) (node (lf 15101272277) (lf 104466221613116) (lf 15101272277) (lf 15101272277)) (lf 1139548161054703836) (lf 9372080975723843518480))))) (node (node (node (node (node (lf 1106053) (lf 1008893184392282140) (lf 1106053) (lf 1106053)) (node (lf 3020234769) (lf 1826976) (lf 3020234769) (lf 3020234769)) (node (lf 16711950553) (lf 129754989428796) (lf 16711950553) (lf 16711950553)) (lf 1139544861982818492)) (node (node (lf 774698310208405636) (lf 7822194193255813709854) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16845889725) (lf 134149546344456) (lf 16845889725) (lf 16845889725)) (lf 1990891) (lf 3359067)) (node (node (lf 12416360585) (lf 1144030862041055272) (lf 12416360585) (lf 12416360585)) (node (lf 13893181639) (lf 91269397528596) (lf 13893181639) (lf 13893181639)) (lf 139104396091627) (lf 107212987236382)) (node (node (lf 2751782949) (lf 9298113889528636407886) (lf 2751782949) (lf 2751782949)) (node (lf 16174948559) (lf 93469494558756) (lf 16174948559) (lf 16174948559)) (lf 136905641205973) (lf 1144046259834699888))) (node (node (node (lf 2483200005) (lf 927836086473162780) (lf 2483200005) (lf 2483200005)) (node (lf 64324987412517) (lf 1004410480452206634) (lf 64324987412517) (lf 64324987412517)) (lf 2056413) (lf 3293449)) (node (node (lf 927828394254614662) (lf 8855337962174994251806) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1548349) (lf 8560027917512914272268) (lf 1548349) (lf 1548349)) (lf 15906709733) (lf 3457393)) (node (node (lf 1269899) (lf 9298059827641410191404) (lf 1269899) (lf 1269899)) (node (lf 128107132035209) (lf 747687708834709540) (lf 128107132035209) (lf 128107132035209)) (lf 69826572574799) (lf 1135014319085289502)) (node (node (lf 15772000427) (lf 9372026976508780085344) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 114360215797796) (lf 1728707) (lf 1728707)) (lf 16712130803) (lf 6641539514444890226704))) (node (node (node (lf 2617319431) (lf 1080973869248479260) (lf 2617319431) (lf 2617319431)) (node (lf 103915996995749) (lf 14161526846) (lf 103915996995749) (lf 103915996995749)) (lf 16980386013) (lf 3309861)) (node (node (lf 720655664502898824) (lf 9298167906335885885470) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1564735) (lf 104463000387596) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 3359103)) (node (node (lf 8191075032088930599054) (lf 9372080991117006307372) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15906414733) (lf 846770199171924010) (lf 15906414733) (lf 15906414733)) (lf 7584211053) (lf 1135014320024813612)) (node (node (lf 59926403915789) (lf 1062972116733624328) (lf 59926403915789) (lf 59926403915789)) (node (lf 974937) (lf 97867943788586) (lf 974937) (lf 974937)) (lf 1121531563521802424) (lf 9150359758868735950864))) (node (node (node (lf 900799099506311300) (lf 1135043453861691420) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228325415) (lf 8559919828922833928200) (lf 4228325415) (lf 4228325415)) (lf 1585320401457348688) (lf 3227973)) (node (node (lf 12147925125) (lf 1144008871808172072) (lf 12147925125) (lf 12147925125)) (node (lf 12752224416) (lf 103363622961166) (lf 12752224416) (lf 12752224416)) (lf 1080992019110461640) (lf 1144021517400522768)) (node (node (lf 1466531) (lf 9298239976024551850036) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 13959954512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 111830139851395719213236274) (lf 1117005970372755534)) (node (node (lf 352295) (lf 1004407180038225934) (lf 352295) (lf 352295)) (node (lf 2023623) (lf 101167015591986) (lf 2023623) (lf 2023623)) (lf 2056427) (lf 9298113855443775946768)))) (node (node (node (node (lf 1138823) (lf 1144001175226662940) (lf 1138823) (lf 1138823)) (node (lf 12148170899) (lf 1004406082002976804) (lf 12148170899) (lf 12148170899)) (node (lf 2040025) (lf 129755123646526) (lf 2040025) (lf 2040025)) (lf 14093884496544365527102)) (node (node (lf 5301739535) (lf 9297933719155262193694) (lf 5301739535) (lf 5301739535)) (node (lf 12684976283) (lf 9002677717688710758412) (lf 12684976283) (lf 12684976283)) (lf 1990819) (lf 3440993)) (node (node (lf 828750302433935496) (lf 1144037459110920232) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 13893165191) (lf 8707664924895688933396) (lf 13893165191) (lf 13893165191)) (lf 15906726061) (lf 810734798842003486)) (node (node (lf 7046766631) (lf 8855446078252865290324) (lf 7046766631) (lf 7046766631)) (node (lf 15101206729) (lf 97867541135396) (lf 15101206729) (lf 15101206729)) (lf 139104664330421) (lf 711647907975233552))) (node (node (node (lf 10000343173) (lf 1116987273641295900) (lf 10000343173) (lf 10000343173)) (node (lf 64325524332597) (lf 14161428530) (lf 64325524332597) (lf 64325524332597)) (lf 1728715) (lf 3391773)) (node (node (lf 1140957193) (lf 7822347315643144585246) (lf 1140957193) (lf 1140957193)) (node (lf 68723570745373) (lf 8560036924712169029644) (lf 68723570745373) (lf 68723570745373)) (lf 16443613413) (lf 3375481)) (node (node (lf 10478164980977407000588) (lf 8265096202707324796972) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8560262138234951729288) (lf 846766900637040676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203907735787) (lf 107213926793256)) (node (node (lf 3020251173) (lf 9298276037806919712880) (lf 3020251173) (lf 3020251173)) (node (lf 64327135043605) (lf 129753378816036) (lf 64327135043605) (lf 64327135043605)) (lf 17114783975) (lf 9150296708473952649232))) (node (node (node (lf 11208351879) (lf 1008922871206674460) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447589) (lf 1062972121565462608) (lf 103916265447589) (lf 103916265447589)) (lf 794719) (lf 3260721)) (node (node (lf 936836693155217544) (lf 9372026940224896368670) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8523341855) (lf 129751768203276) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 3473791)) (node (node (lf 10805829777) (lf 8265069185507607035956) (lf 10805829777) (lf 10805829777)) (node (lf 1062963874826322060) (lf 11409817642) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 7584194665) (lf 954870335466537012)) (node (node (lf 103915460059277) (lf 122606285062156) (lf 103915460059277) (lf 103915460059277)) (node (lf 974919) (lf 8707709972986590625834) (lf 974919) (lf 974919)) (lf 2056315) (lf 7822230214356251344912))) (node (node (node (lf 13624254603) (lf 810734797835272222) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 738678308946083848) (lf 1515577) (lf 1515577)) (lf 1013431976714764448) (lf 3424585)) (node (node (lf 1237015) (lf 1080962874132037672) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 134149948997646) (lf 1614019) (lf 1614019)) (lf 7449976939) (lf 94568939094044)) (node (node (lf 88255274378863047984037892) (lf 9372080995515052818484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712209) (lf 16375873652) (lf 1712209) (lf 1712209)) (lf 16577880243) (lf 1008922877850550356)) (node (node (lf 516135) (lf 14966439950) (lf 516135) (lf 516135)) (node (lf 1777753) (lf 130853829984306) (lf 1777753) (lf 1777753)) (lf 14020088513050675347516) (lf 9298167898639304491024)))) (node (node (node (node (lf 1597579) (lf 116553870016540) (lf 1597579) (lf 1597579)) (node (lf 33538930286643) (lf 1099000915631702052) (lf 33538930286643) (lf 33538930286643)) (node (lf 680011) (lf 129757942218856) (lf 680011) (lf 680011)) (lf 1148555360443678942)) (node (node (lf 87420906365063) (lf 7822230222052832739358) (lf 87420906365063) (lf 87420906365063)) (node (lf 16845889707) (lf 801728703997820940) (lf 16845889707) (lf 16845889707)) (lf 7047258181) (lf 3228003)) (node (node (lf 972878685320429704) (lf 1135043453861691432) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 57729796874309) (lf 9002839851673342902292) (lf 57729796874309) (lf 57729796874309)) (lf 16980517101) (lf 954852741804097566)) (node (node (lf 7046766629) (lf 9150666041026793046100) (lf 7046766629) (lf 7046766629)) (node (lf 15101206673) (lf 9002839860469435924516) (lf 15101206673) (lf 15101206673)) (lf 9298276040563618382004) (lf 954842291477118992))) (node (node (node (lf 11074117765) (lf 954862082686615580) (lf 11074117765) (lf 11074117765)) (node (lf 33538661720085) (lf 1062972119954849848) (lf 33538661720085) (lf 33538661720085)) (lf 6510321749) (lf 3359007)) (node (node (lf 79724190736521) (lf 9371873817837565493278) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548461) (lf 6789203536828359393292) (lf 1548461) (lf 1548461)) (lf 16443547813) (lf 3506553)) (node (node (lf 10478164998020038557708) (lf 9371900847131911159852) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1663115) (lf 1098968479770247204) (lf 1663115) (lf 1663115)) (lf 9372026984762366017742) (lf 131954482479144)) (node (node (lf 24741897609229) (lf 1004379691844468744) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007206549) (lf 93469628776486) (lf 134705007206549) (lf 134705007206549)) (lf 13872496543863466164280) (lf 810727101253877776))) (node (node (node (lf 9740061023700435124228) (lf 1144030862041055260) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134702859460773) (lf 15571083368) (lf 134702859460773) (lf 134702859460773)) (lf 1843423) (lf 3359031)) (node (node (lf 12013756563) (lf 810742494416699432) (lf 12013756563) (lf 12013756563)) (node (lf 17114325151) (lf 747685508603494414) (lf 17114325151) (lf 17114325151)) (lf 66527500509225) (lf 711647908310794256)) (node (node (lf 1319057) (lf 8855392017465150701620) (lf 1319057) (lf 1319057)) (node (lf 61028331806735) (lf 11946688562) (lf 61028331806735) (lf 61028331806735)) (lf 132507192107241) (lf 1135014320561684532)) (node (node (lf 130304812884133) (lf 1071979316256817164) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777875) (lf 114360618450986) (lf 1777875) (lf 1777875)) (lf 17114833147) (lf 9297969740255699828752))) (node (node (node (lf 1155085) (lf 1008893184392364062) (lf 1155085) (lf 1155085)) (node (lf 66524279119913) (lf 8560027915313891016712) (lf 66524279119913) (lf 66524279119913)) (lf 1892581) (lf 3539279)) (node (node (lf 1237127) (lf 1135017065582231592) (lf 1237127) (lf 1237127)) (node (lf 11953940559313576148996) (lf 828750302298963988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15906726059) (lf 116559171977244)) (node (node (lf 1026919682631049378) (lf 9298113886230101524552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 62128917192783) (lf 8560036937906308562980) (lf 62128917192783) (lf 62128917192783)) (lf 66528305913909) (lf 1144030866671910996)) (node (node (lf 909375) (lf 14161182740) (lf 909375) (lf 909375)) (node (lf 6510288969) (lf 9003074058645175894072) (lf 6510288969) (lf 6510288969)) (lf 139105067245757) (lf 9372026932528314974224)))) (node (node (node (node (lf 2483101701) (lf 138546786926620) (lf 2483101701) (lf 2483101701)) (node (lf 33538661834789) (lf 1004403883113906214) (lf 33538661834789) (lf 33538661834789)) (node (lf 1007643) (lf 134156391448686) (lf 1007643) (lf 1007643)) (lf 9408965512754617893054)) (node (node (lf 7600770206283894702214) (lf 9297969747952281223198) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1126004373065187482) (lf 6272631652368769122316) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 7315693605) (lf 3342697)) (node (node (lf 10671579283) (lf 8264952087519248678956) (lf 10671579283) (lf 10671579283)) (node (lf 99135754527527676485877828) (lf 9003074038853966594068) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906676909) (lf 1080971123556745246)) (node (node (lf 3825541129) (lf 9372062998708729348180) (lf 3825541129) (lf 3825541129)) (node (lf 8855446076609906933904) (lf 8707709969688055742500) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023543) (lf 1134986279256293392))) (node (node (node (lf 13221798021) (lf 1135006070465789980) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593222676) (lf 1062972120223285308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6241820701) (lf 3490079)) (node (node (lf 114908697059465) (lf 9298113863140357341214) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091053) (lf 101164465455116) (lf 16980091053) (lf 16980091053)) (lf 7449927751) (lf 3416479)) (node (node (lf 10551960982613777399822) (lf 9371954890327439704108) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14027366541) (lf 1071947981517602854) (lf 14027366541) (lf 14027366541)) (lf 1144046262788341966) (lf 139651063988264)) (node (node (lf 7315234853) (lf 1004393985495842824) (lf 7315234853) (lf 7315234853)) (node (lf 9003002018649834406036) (lf 103365233573926) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496542763149099064) (lf 1116971880478474256))) (node (node (node (lf 9731907719) (lf 1144037459110920220) (lf 9731907719) (lf 9731907719)) (node (lf 9002857885867424759956) (lf 15973736558) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1843297) (lf 3277117)) (node (node (lf 46732801187861) (lf 1008900880973791272) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685090977) (lf 90169483231246) (lf 12685090977) (lf 12685090977)) (lf 136904835915977) (lf 1008913528579162128)) (node (node (lf 303139) (lf 9150593965840568942644) (lf 303139) (lf 303139)) (node (lf 100949364644900102929432590) (lf 1062952876890751036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507124990184) (lf 1135017070347386952)) (node (node (lf 1062952877763674276) (lf 1004393985898496014) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1777815) (lf 130853293113386) (lf 1777815) (lf 1777815)) (lf 17114816755) (lf 8855364976076177129488))) (node (node (node (lf 9731940491) (lf 1144001175226744862) (lf 9731940491) (lf 9731940491)) (node (lf 2039993) (lf 101164197019656) (lf 2039993) (lf 2039993)) (lf 1876131) (lf 3490133)) (node (node (lf 10805764233) (lf 1135020364117164072) (lf 10805764233) (lf 10805764233)) (node (lf 15369674949) (lf 6567779561946705330196) (lf 15369674949) (lf 15369674949)) (lf 9224444023324234301610) (lf 136352529055772)) (node (node (lf 335911) (lf 9372026963314640552008) (lf 335911) (lf 335911)) (node (lf 62127843385361) (lf 6936741473815424745508) (lf 62127843385361) (lf 62127843385361)) (lf 139104664576213) (lf 1135030264486920288)) (node (node (lf 925741) (lf 122607895838776) (lf 925741) (lf 925741)) (node (lf 14564368585) (lf 107764756545596) (lf 14564368585) (lf 14564368585)) (lf 1139548161054703804) (lf 86864103194652))))) (node (node (node (node (node (lf 1138821) (lf 1080950779503951900) (lf 1138821) (lf 1138821)) (node (lf 7583670313) (lf 1004393987374891044) (lf 7583670313) (lf 7583670313)) (node (lf 1843417) (lf 130854501072956) (lf 1843417) (lf 1843417)) (lf 2089087)) (node (node (lf 1171471) (lf 8264916051025648255006) (lf 1171471) (lf 1171471)) (node (lf 12685041835) (lf 78074720927756) (lf 12685041835) (lf 12685041835)) (lf 1925315) (lf 3318163)) (node (node (lf 14564139157) (lf 1080987063388209192) (lf 14564139157) (lf 14564139157)) (node (lf 15503794375) (lf 8707628896098669903892) (lf 15503794375) (lf 15503794375)) (lf 16175177963) (lf 774708756708950046)) (node (node (lf 31338833174565) (lf 9371900865823608832078) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027448465) (lf 6789203550022498926628) (lf 14027448465) (lf 14027448465)) (lf 136905641205941) (lf 1135043458626453624))) (node (node (node (lf 4630683653) (lf 954857684640038940) (lf 4630683653) (lf 4630683653)) (node (lf 64324987412501) (lf 1071979318270083114) (lf 64324987412501) (lf 64324987412501)) (lf 1810587) (lf 3326217)) (node (node (lf 1187857) (lf 9150485867354883948574) (lf 1187857) (lf 1187857)) (node (lf 33538661785629) (lf 8707601870102859120652) (lf 33538661785629) (lf 33538661785629)) (lf 16443580645) (lf 3482023)) (node (node (lf 33537051025421) (lf 9371846803936382615596) (lf 33537051025421) (lf 33537051025421)) (node (lf 128107668906121) (lf 765702107344224292) (lf 128107668906121) (lf 128107668906121)) (lf 8523751535) (lf 1144003926154002462)) (node (node (lf 15771984011) (lf 9298276029010826690656) (lf 15771984011) (lf 15771984011)) (node (lf 1990867) (lf 8707908128071660404772) (lf 1990867) (lf 1990867)) (lf 17114800375) (lf 7822131135164449013776))) (node (node (node (lf 9597689991) (lf 1117002666804314140) (lf 9597689991) (lf 9597689991)) (node (lf 99517816152213) (lf 14966833214) (lf 99517816152213) (lf 99517816152213)) (lf 1810645) (lf 3326245)) (node (node (lf 936828446616682632) (lf 9371954882630858309662) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516127) (lf 107761535320076) (lf 516127) (lf 516127)) (lf 16040911015) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 8855337974269622157364) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15906611341) (lf 882798996190953514) (lf 15906611341) (lf 15906611341)) (lf 62129856913489) (lf 1144021519279570988)) (node (node (lf 103915460059301) (lf 1071979315988381704) (lf 103915460059301) (lf 103915460059301)) (node (lf 729111) (lf 8707691958588081111082) (lf 729111) (lf 729111)) (lf 9187586568371679461560) (lf 9297933711458680799248))) (node (node (node (lf 9597722763) (lf 1144050653250650140) (lf 9597722763) (lf 9597722763)) (node (lf 4228276263) (lf 76974940848136) (lf 4228276263) (lf 4228276263)) (lf 1585320401457315920) (lf 3260741)) (node (node (lf 14295408773) (lf 900818886352863272) (lf 14295408773) (lf 14295408773)) (node (lf 12752191648) (lf 9002866869972572291086) (lf 12752191648) (lf 12752191648)) (lf 1117020816129425608) (lf 107212987154460)) (node (node (lf 29140078370853) (lf 9372026952319524274228) (lf 29140078370853) (lf 29140078370853)) (node (lf 8781650092566125297806) (lf 15570567272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577896691) (lf 1135020368882270286)) (node (node (lf 516139) (lf 1004417075643023374) (lf 516139) (lf 516139)) (node (lf 1630359) (lf 103366038880306) (lf 1630359) (lf 1630359)) (lf 2072701) (lf 9371900831738748370960)))) (node (node (node (node (lf 1204359) (lf 94560953106460) (lf 1204359) (lf 1204359)) (node (lf 16308920467) (lf 1044957720103157796) (lf 16308920467) (lf 16308920467)) (node (lf 761931) (lf 134153170223166) (lf 761931) (lf 761931)) (lf 14093884494345342271550)) (node (node (lf 5301854223) (lf 9371720695450234617886) (lf 5301854223) (lf 5301854223)) (node (lf 16845873323) (lf 81373255860236) (lf 16845873323) (lf 16845873323)) (lf 1597603) (lf 3473761)) (node (node (lf 972865490509791368) (lf 1117024657037197352) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8486430125394151096454) (lf 9002812830075578630164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104396091621) (lf 878300893987373086)) (node (node (lf 57727112241161) (lf 9150593983432754987092) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948553) (lf 7010591500505180471332) (lf 16174948553) (lf 16174948553)) (lf 134705544077493) (lf 79167521783824))) (node (node (node (lf 11074084997) (lf 1135001672419213340) (lf 11074084997) (lf 11074084997)) (node (lf 31339638464533) (lf 14966734898) (lf 31339638464533) (lf 31339638464533)) (lf 2056395) (lf 3440925)) (node (node (lf 44531361882121) (lf 8855364983772758523934) (lf 44531361882121) (lf 44531361882121)) (node (lf 1423171020843745308) (lf 6936741460621285212172) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 15906676933) (lf 3408249)) (node (node (lf 10478164998020038606868) (lf 8855392013067104190508) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663051) (lf 855774099891798052) (lf 1663051) (lf 1663051)) (lf 140203907735783) (lf 98966985670696)) (node (node (lf 4094009387) (lf 9372063014101892137072) (lf 4094009387) (lf 4094009387)) (node (lf 102762974726248130400632900) (lf 130852890460196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1144050661371822310) (lf 9297870661063897497616))) (node (node (node (lf 13355835527) (lf 1080980466318344220) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 1071979320820219984) (lf 101716973625493) (lf 101716973625493)) (lf 778319) (lf 3309873)) (node (node (lf 3422724115) (lf 9298275992726942973982) (lf 3422724115) (lf 3422724115)) (node (lf 1564831) (lf 130851279847436) (lf 1564831) (lf 1564831)) (lf 66528037642313) (lf 3506559)) (node (node (lf 1319071) (lf 8855364995867386429492) (lf 1319071) (lf 1319071)) (node (lf 1062970472298791052) (lf 828760198708920370) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 7584194641) (lf 1008905283517022260)) (node (node (lf 130304812884139) (lf 1004392886252634124) (lf 130304812884139) (lf 130304812884139)) (node (lf 581655) (lf 103365502009386) (lf 581655) (lf 581655)) (lf 8523849851) (lf 8264952072126085890064))) (node (node (node (lf 10403045515) (lf 900806791724859422) (lf 10403045515) (lf 10403045515)) (node (lf 3825639465) (lf 828750301493657608) (lf 3825639465) (lf 3825639465)) (lf 1013431976714698912) (lf 3359055)) (node (node (lf 253975) (lf 1116991671687872552) (lf 253975) (lf 253975)) (node (lf 1630403) (lf 738678309751390228) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 107213926793244)) (node (node (lf 88255274414891845003001860) (lf 9150512912042392404040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 53331750412361) (lf 6272640672762163413028) (lf 53331750412361) (lf 53331750412361)) (lf 2007157) (lf 1117009268907638868)) (node (node (lf 319503) (lf 1004392886789505044) (lf 319503) (lf 319503)) (node (lf 6510288981) (lf 134152364916786) (lf 6510288981) (lf 6510288981)) (lf 14020088513050675216444) (lf 9371954874934276915216)))) (node (node (node (node (lf 1597587) (lf 123151745089564) (lf 1597587) (lf 1597587)) (node (lf 31339638579237) (lf 14161313828) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007699) (lf 134155988795496) (lf 1007699) (lf 1007699)) (lf 1148555360443547838)) (node (node (lf 113809185431687) (lf 8264952079822667284510) (lf 113809185431687) (lf 113809185431687)) (node (lf 16845791403) (lf 1062937482385784844) (lf 16845791403) (lf 16845791403)) (lf 7047258149) (lf 3309923)) (node (node (lf 972878685320413320) (lf 1144050653250650152) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 44535120437257) (lf 101165002326036) (lf 44535120437257) (lf 44535120437257)) (lf 139104396091565) (lf 954870333990141982)) (node (node (lf 31338833158153) (lf 9298239993616737894484) (lf 31338833158153) (lf 31338833158153)) (node (lf 16174948497) (lf 101166076067876) (lf 16174948497) (lf 16174948497)) (lf 9150688575524852891828) (lf 1008885487810871312))) (node (node (node (lf 13221601413) (lf 1008905279020367900) (lf 13221601413) (lf 13221601413)) (node (lf 64325524299813) (lf 14966784056) (lf 64325524299813) (lf 64325524299813)) (lf 8389402717) (lf 3408159)) (node (node (lf 88520417992845) (lf 8265096195010743402526) (lf 88520417992845) (lf 88520417992845)) (node (lf 2072765) (lf 9002812825677532119052) (lf 2072765) (lf 2072765)) (lf 15369543845) (lf 3219847)) (node (node (lf 1302559) (lf 8855446056262632734764) (lf 1302559) (lf 1302559)) (node (lf 15906513099) (lf 11007164452) (lf 15906513099) (lf 15906513099)) (lf 1144046262788374758) (lf 136350381572136)) (node (node (lf 59926403964965) (lf 1004380791356112904) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470204565) (lf 97867675353126) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466033208) (lf 954842291477217296))) (node (node (node (lf 79791760605864921497911300) (lf 1080987063388209180) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702322458773) (lf 1071986468652433516) (lf 134702322458773) (lf 134702322458773)) (lf 1827023) (lf 3424567)) (node (node (lf 7748434236364146507923) (lf 900814488306286632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341497) (lf 855771899660582926) (lf 12819341497) (lf 12819341497)) (lf 108807751488355205487820840) (lf 734173610343907344)) (node (node (lf 15100813457) (lf 9298113875234985246772) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465414) (lf 846777895753318456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192107217) (lf 1144021519816441908)) (node (node (lf 130303739076749) (lf 14161117196) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827033) (lf 127554758180906) (lf 1827033) (lf 1827033)) (lf 16980599027) (lf 9371756716550672252944))) (node (node (node (lf 15944059559941) (lf 1080950779504033822) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515701) (lf 90169080578056) (lf 1515701) (lf 1515701)) (lf 1925349) (lf 3375445)) (node (node (lf 10671546515) (lf 1144024264971190312) (lf 10671546515) (lf 10671546515)) (node (lf 11953940565910645915652) (lf 846764700808478740) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846282987) (lf 116561319460892)) (node (node (lf 1026915284114751620) (lf 9371900862525073948744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750412305) (lf 91270471270436) (lf 53331750412305) (lf 53331750412305)) (lf 68727329169461) (lf 1080987063388209187)) (node (node (lf 909327) (lf 14966489108) (lf 909327) (lf 909327)) (node (lf 8120967257) (lf 129754720993336) (lf 8120967257) (lf 8120967257)) (lf 139104664527037) (lf 9298275985030361579536)))) (node (node (node (node (lf 4630585349) (lf 139646432772124) (lf 4630585349) (lf 4630585349)) (node (lf 33538661834773) (lf 1004406082137194534) (lf 33538661834773) (lf 33538661834773)) (lf 104576584825608356753915930) (lf 3252619)) (node (node (lf 927820697673220230) (lf 9371756724247253647390) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1126004373065121946) (lf 6567779557548658819084) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 7852564549) (lf 3195245)) (node (node (lf 10671579275) (lf 9150395803058917769260) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877768) (lf 129752305074196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16980484269) (lf 1116982328389730334)) (node (node (lf 7046897705) (lf 9372081013107238862932) (lf 7046897705) (lf 7046897705)) (node (lf 696403) (lf 103365099356196) (lf 696403) (lf 696403)) (lf 8523817079) (lf 1143993478645252112))) (node (node (node (lf 7231862348606289805445) (lf 1144013269854748700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740197) (lf 1099000917242314812) (lf 101716973740197) (lf 101716973740197)) (lf 8389369885) (lf 3522847)) (node (node (lf 88520417976457) (lf 9371900839435329765406) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685058221) (lf 8560136003903971360780) (lf 12685058221) (lf 12685058221)) (lf 16040927463) (lf 3441021)) (node (node (lf 10551960982613777367054) (lf 9298239971626505338924) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15906611409) (lf 11141382182) (lf 15906611409) (lf 15906611409)) (lf 1144045712696983758) (lf 1008913530458210348)) (node (node (lf 4094009357) (lf 1004396184519131144) (lf 4094009357) (lf 4094009357)) (node (lf 9002984002601856041108) (lf 104464745218086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905775554793) (lf 1134986279256391696))) (node (node (node (lf 13490004103) (lf 1117024657037197340) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424645268) (lf 16376291444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 10182981059645083369476) (lf 1080958476085461032) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 104466222612640) (lf 6936723447322287325198) (lf 104466222612640) (lf 104466222612640)) (lf 136905372803301) (lf 1080971122617221136)) (node (node (lf 1351843) (lf 9298167918430513791028) (lf 1351843) (lf 1351843)) (node (lf 100949364644899552838074382) (lf 1098981673909780540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507124990160) (lf 1144024269602144328)) (node (node (lf 1062944631225090188) (lf 1004396184921784334) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2023635) (lf 134151828045866) (lf 2023635) (lf 2023635)) (lf 17114816747) (lf 9298086833846011674640))) (node (node (node (lf 95117487743109) (lf 6641602572536254922782) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819341491) (lf 103363220307976) (lf 12819341491) (lf 12819341491)) (lf 1925351) (lf 3539285)) (node (node (lf 12416376969) (lf 1144027563506122792) (lf 12416376969) (lf 12416376969)) (node (lf 14295801989) (lf 6789140490831622602772) (lf 14295801989) (lf 14295801989)) (lf 1941613) (lf 138551552344092)) (node (node (lf 11208507526) (lf 9372062992111659581512) (lf 11208507526) (lf 11208507526)) (node (lf 62128917192721) (lf 8560054952304818077732) (lf 62128917192721) (lf 62128917192721)) (lf 139104933028069) (lf 1144037461594194016)) (node (node (lf 335889) (lf 122608164274236) (lf 335889) (lf 335889)) (node (lf 16711885013) (lf 114361826410556) (lf 16711885013) (lf 16711885013)) (lf 1139548161054572732) (lf 774706000279355420))))) (node (node (node (node (node (lf 1204357) (lf 1116979577059786780) (lf 1204357) (lf 1204357)) (node (lf 7583670289) (lf 1004396186398179364) (lf 7583670289) (lf 7583670289)) (node (lf 16711885001) (lf 134153036005436) (lf 16711885001) (lf 16711885001)) (lf 14093884496544902529118)) (node (node (lf 2080514063) (lf 8855211861385427648542) (lf 2080514063) (lf 2080514063)) (node (lf 12685041819) (lf 6567707499954620760076) (lf 12685041819) (lf 12685041819)) (lf 1925283) (lf 3375457)) (node (node (lf 12416458889) (lf 1117015860944044072) (lf 12416458889) (lf 12416458889)) (node (lf 13490512007) (lf 93468420816916) (lf 13490512007) (lf 13490512007)) (lf 132507057873069) (lf 810734797835231262)) (node (node (lf 3825541159) (lf 9372026966613175435342) (lf 3825541159) (lf 3825541159)) (node (lf 132505178595529) (lf 8707664933691781955620) (lf 132505178595529) (lf 132505178595529)) (lf 136905641074869) (lf 1144050657881211000))) (node (node (node (lf 4630814725) (lf 1008900880973791260) (lf 4630814725) (lf 4630814725)) (node (lf 33538930286629) (lf 14966669354) (lf 33538930286629) (lf 33538930286629)) (lf 2056415) (lf 3277077)) (node (node (lf 1140973581) (lf 9298059819944828796958) (lf 1140973581) (lf 1140973581)) (node (lf 68723570810925) (lf 9002749775282748817420) (lf 68723570810925) (lf 68723570810925)) (lf 15638241477) (lf 3424627)) (node (node (lf 33537050976269) (lf 9298086849239174463532) (lf 33537050976269) (lf 33537050976269)) (node (lf 8560262142083443769540) (lf 801730904363253796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584211023) (lf 1144021518340046878)) (node (node (lf 1053936882281627786) (lf 9372063005305799114848) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728659) (lf 127554355527716) (lf 1728659) (lf 1728659)) (lf 16712130791) (lf 8264852992934283558928))) (node (node (node (lf 11208302727) (lf 954876376337989660) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573477) (lf 1062972120760156228) (lf 134702322573477) (lf 134702322573477)) (lf 16980353237) (lf 3211569)) (node (node (lf 936836693155233932) (lf 9150666011339979096094) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1040447) (lf 114358605185036) (lf 1040447) (lf 1040447)) (lf 16577781927) (lf 3408255)) (node (node (lf 8191210140627843104910) (lf 9150485879449511854132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1062970472298791108) (lf 1062942981286101034) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 7584211049) (lf 900827139937992756)) (node (node (lf 95119232770189) (lf 14966390792) (lf 95119232770189) (lf 95119232770189)) (node (lf 974931) (lf 101166478721066) (lf 974931) (lf 974931)) (lf 1121531562716496056) (lf 9371720687753653223440))) (node (node (node (lf 10403029131) (lf 1144052852273938460) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544570687510) (lf 78074452492296) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 1013431976714764496) (lf 3293509)) (node (node (lf 14295670933) (lf 954862082686615592) (lf 14295670933) (lf 14295670933)) (node (lf 12617973920) (lf 104463134605326) (lf 12617973920) (lf 12617973920)) (lf 1117024664621465800) (lf 10939072540)) (node (node (lf 88253503491431971867082756) (lf 9298276004821570879540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092566125265038) (lf 15839002732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846332147) (lf 1144027568137027662)) (node (node (lf 352271) (lf 1044957718626762766) (lf 352271) (lf 352271)) (node (lf 2023575) (lf 9003074055346641010738) (lf 2023575) (lf 2023575)) (lf 68727329366077) (lf 8855446040869469945872)))) (node (node (node (node (lf 1597575) (lf 98959536488476) (lf 1597575) (lf 1597575)) (node (lf 1089970077883973778) (lf 1062972118612672548) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1007709) (lf 130855037943876) (lf 1007709) (lf 1007709)) (lf 115457101795695841518534718)) (node (node (lf 87420906365067) (lf 7379508364282998194206) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819259563) (lf 738678309214519308) (lf 12819259563) (lf 12819259563)) (lf 8929278100447367282850) (lf 3490145)) (node (node (lf 972878685320429716) (lf 1135039055815114792) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1646665) (lf 97866467393556) (lf 1646665) (lf 1646665)) (lf 16175177957) (lf 900827138461597726)) (node (node (lf 3825541157) (lf 9298167936022699835476) (lf 3825541157) (lf 3825541157)) (node (lf 14027399313) (lf 8560118002699601379364) (lf 14027399313) (lf 14027399313)) (lf 9298276040563618513108) (lf 774698303697944592))) (node (node (node (lf 13221568645) (lf 1144008871808172060) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864357) (lf 1004406083345154104) (lf 64325255864357) (lf 64325255864357)) (lf 2056347) (lf 3490077)) (node (node (lf 5435957261) (lf 9150512888952648220702) (lf 5435957261) (lf 5435957261)) (node (lf 1423205656064065580) (lf 8707628891700623392780) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 15906676901) (lf 3424633)) (node (node (lf 10478164998020038606860) (lf 9150539918246993887276) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1695947) (lf 1044925284241702948) (lf 1695947) (lf 1695947)) (lf 132507192058063) (lf 123156241842216)) (node (node (lf 3020251149) (lf 9372081028500401651824) (lf 3020251149) (lf 3020251149)) (node (lf 102762089264516544363790356) (lf 134151425392676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2039929) (lf 9371657637358869921808))) (node (node (node (lf 11208417415) (lf 1117009263874179100) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025317) (lf 1062977070374420584) (lf 134702591025317) (lf 134702591025317)) (lf 1040479) (lf 3326257)) (node (node (lf 10403094675) (lf 9372062969021915398174) (lf 10403094675) (lf 10403094675)) (node (lf 2089151) (lf 134149814779916) (lf 2089151) (lf 2089151)) (lf 66528037642281) (lf 3539327)) (node (node (lf 15100813471) (lf 9298086853637220974644) (lf 15100813471) (lf 15100813471)) (node (lf 1062970471896088716) (lf 846774597218435122) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 7584161873) (lf 1008913530995081268)) (node (node (lf 130303739125901) (lf 1004393985764278284) (lf 130303739125901) (lf 130303739125901)) (node (lf 974871) (lf 104465013653546) (lf 974871) (lf 974871)) (lf 8523833459) (lf 8855247882485865283600))) (node (node (node (lf 11476787339) (lf 927828389891735582) (lf 11476787339) (lf 11476787339)) (node (lf 8120639541) (lf 1044923083607834632) (lf 8120639541) (lf 8120639541)) (lf 1013431976446263456) (lf 3440975)) (node (node (lf 1237139) (lf 1144013269854748712) (lf 1237139) (lf 1237139)) (node (lf 1663171) (lf 765699907515662356) (lf 1663171) (lf 1663171)) (lf 16846266603) (lf 109964249595932)) (node (node (lf 125905692565637) (lf 8265096218100487585864) (lf 125905692565637) (lf 125905692565637)) (node (lf 62127843434569) (lf 6789149506826970382372) (lf 62127843434569) (lf 62127843434569)) (lf 68727597867093) (lf 1135023667417153620)) (node (node (lf 909351) (lf 1004406080929234964) (lf 909351) (lf 909351)) (node (lf 5973385289) (lf 103366441533496) (lf 5973385289) (lf 5973385289)) (lf 14020088513050138345532) (lf 9150666003643397701648)))) (node (node (node (node (lf 7158066364012550996100) (lf 131948911853596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638579221) (lf 14966620196) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007691) (lf 130857722298476) (lf 1007691) (lf 1007691)) (lf 1148555359906676926)) (node (node (lf 113810124972175) (lf 8855247890182446678046) (lf 113810124972175) (lf 113810124972175)) (node (lf 855787295240175770) (lf 1098966279404814348) (lf 855787295240175770) (lf 855787295240175770)) (lf 7852630117) (lf 3211625)) (node (node (lf 1269787) (lf 1144052852273938472) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 9002857866071852417044) (lf 57729259970569) (lf 57729259970569)) (lf 16175177901) (lf 1008913529518686238)) (node (node (lf 57728185999397) (lf 9372026969911710318676) (lf 57728185999397) (lf 57728185999397)) (node (lf 132505178546321) (lf 7010609514903689986084) (lf 132505178546321) (lf 132505178546321)) (lf 9298262528114529304756) (lf 1080943082922541072))) (node (node (node (lf 11074183301) (lf 1080962874132037660) (lf 11074183301) (lf 11074183301)) (node (lf 64325524299797) (lf 1004410481660166204) (lf 64325524299797) (lf 64325524299797)) (lf 6510321693) (lf 3440927)) (node (node (lf 114908697059469) (lf 8855392005370522796062) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685058221) (lf 97865930522636) (lf 12685058221) (lf 12685058221)) (lf 7449944167) (lf 3375485)) (node (node (lf 10551960965571011592206) (lf 9150593961442522431532) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15906463941) (lf 828753601639153702) (lf 15906463941) (lf 15906463941)) (lf 1080995317913796814) (lf 138549404860456)) (node (node (lf 4094009381) (lf 122606285029384) (lf 4094009381) (lf 4094009381)) (node (lf 9003002018649834406084) (lf 8560118003799113007142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 113643491687329514818043960) (lf 1008885487810969616))) (node (node (node (lf 9740205152083120300038) (lf 1117015860944044060) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 6936804533563976614036) (lf 1099008066416705644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2089183) (lf 3506487)) (node (node (lf 1220629) (lf 927836086473162792) (lf 1220629) (lf 1220629)) (node (lf 12819341473) (lf 1071944681774759950) (lf 12819341473) (lf 12819341473)) (lf 108807456308923179341512744) (lf 711647910458277904)) (node (node (lf 1843361) (lf 9371900851529957670964) (lf 1843361) (lf 1843361)) (node (lf 100948774286038799349235726) (lf 1098979474886524984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192074449) (lf 954873085252239432)) (node (node (lf 130304812884109) (lf 14966423564) (lf 130304812884109) (lf 130304812884109)) (node (lf 1777863) (lf 9003074050948594499626) (lf 1777863) (lf 1777863)) (lf 16980599019) (lf 8855337954478412857360))) (node (node (node (lf 24740957921293) (lf 1116979577059868702) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 8560036922513145774088) (lf 16711622837) (lf 16711622837)) (lf 1990885) (lf 3391829)) (node (node (lf 10671546503) (lf 1008919572671741992) (lf 10671546503) (lf 10671546503)) (node (lf 14295834821) (lf 1098966279941685268) (lf 14295834821) (lf 14295834821)) (lf 16040943787) (lf 123158389325852)) (node (node (lf 1026919682161262724) (lf 9371954905720602493000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62128917192777) (lf 6567806592340562624548) (lf 62128917192777) (lf 62128917192777)) (lf 139104933028083) (lf 1080987068958376032)) (node (node (lf 368681) (lf 122606553661476) (lf 368681) (lf 368681)) (node (lf 8120901705) (lf 134152767569976) (lf 8120901705) (lf 8120901705)) (lf 139104127525053) (lf 9372062961325334003728)))) (node (node (node (node (lf 2483134469) (lf 810742494416699420) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299827) (lf 1044957720237375526) (lf 64325524299827) (lf 64325524299827)) (lf 1827037) (lf 3285391)) (node (node (lf 927828394321764490) (lf 7822320294045380313118) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1126003272882405530) (lf 6789140486433576091660) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 7852564517) (lf 3244397)) (node (node (lf 1302683) (lf 9371756731943835041836) (lf 1302683) (lf 1302683)) (node (lf 128107132035269) (lf 130851816718356) (lf 128107132035269) (lf 128107132035269)) (lf 9298240007368016167084) (lf 1116999920575774750)) (node (node (lf 7046766601) (lf 9150666047623862812768) (lf 7046766601) (lf 7046766601)) (node (lf 942163) (lf 104464611000356) (lf 942163) (lf 942163)) (lf 991351) (lf 711647908646338576))) (node (node (node (lf 1105927) (lf 954873077803057180) (lf 1105927) (lf 1105927)) (node (lf 101716973740181) (lf 14161510460) (lf 101716973740181) (lf 101716973740181)) (lf 15101305045) (lf 3195173)) (node (node (lf 114908697043081) (lf 8855446048566051340318) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091061) (lf 8707709956493916209164) (lf 16980091061) (lf 16980091061)) (lf 16577798375) (lf 3506557)) (node (node (lf 86441664369572064459407374) (lf 9298276000423524368428) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15906513037) (lf 801734202898137130) (lf 15906513037) (lf 15906513037)) (lf 1974385) (lf 1116999921515298860)) (node (node (lf 7315365933) (lf 1004403881100640264) (lf 7315365933) (lf 7315365933)) (node (lf 9003002017000365523092) (lf 134151559610406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521933528) (lf 1143993478645350416))) (node (node (node (lf 9731907717) (lf 1135039055815114780) (lf 9731907717) (lf 9731907717)) (node (lf 4228325427) (lf 16376389748) (lf 4228325427) (lf 4228325427)) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 12147925139) (lf 1116987273641295912) (lf 12147925139) (lf 12147925139)) (node (lf 12752224440) (lf 6936741461720796839950) (lf 12752224440) (lf 12752224440)) (lf 136905372803273) (lf 1116999919636250640)) (node (node (lf 1368227) (lf 9371954894725486215220) (lf 1368227) (lf 1368227)) (node (lf 131405666967695) (lf 12617777212) (lf 131405666967695) (lf 131405666967695)) (lf 132507124957392) (lf 954876383787122766)) (node (node (lf 1062952877763674252) (lf 1004400582968360974) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 2023647) (lf 8707691962986127622194) (lf 2023647) (lf 2023647)) (lf 2089211) (lf 8265096187314162008080))) (node (node (node (lf 9731940485) (lf 7379472335485979164702) (lf 9731940485) (lf 9731940485)) (node (lf 12819341483) (lf 104462731952136) (lf 12819341483) (lf 12819341483)) (lf 1990887) (lf 3359063)) (node (node (lf 10805747849) (lf 1008922871206674472) (lf 10805747849) (lf 10805747849)) (node (lf 8412670170696942895236) (lf 9002749779680795328532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68727060930605) (lf 139651063988252)) (node (node (lf 15436406946) (lf 8265096221399022469198) (lf 15436406946) (lf 15436406946)) (node (lf 14027448521) (lf 8707628904894762926116) (lf 14027448521) (lf 14027448521)) (lf 139104933028053) (lf 1144037463741677664)) (node (node (lf 925737) (lf 130856850292846) (lf 925737) (lf 925737)) (node (lf 1777877) (lf 8707908141265799938108) (lf 1777877) (lf 1777877)) (lf 1139548160517701820) (lf 810734797835190300))))))
set_option maxRecDepth 524288 in
private def p20213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd4671c43708c21a1c362863319c30b146104cdf84ea042a66ec2bf04ea0b9a66dc3f5086e118264ec4531939336620288da99af182465a846099ab0e642364c7188b231c2169c0f105a5309607887b085a711641698c24998f039c1dd4cc587ee329e26685b8990b113c1658ca688bb0fcc1bb845c984f0e9421848e38b9a32aa470c44911bb0ad466245038a06175c2fc48d5895205ca3d8c45919a90d4e4068c8911c6113c66b8869059204641a988e10e5317346638c2086a7203466b886902320d4c13d8c8911c60b242e0844f184218cc36286870e52055c0a988db0f6210dc39588d509be23741be84628e570fcc1bc845e8e533224471844f101a335c434811906a609ec20585c305920f7c61086330d8a18a42d185c1097e0f9c394872b021e321406b88db086e04b41518c2699af0d4c13d840b0b86053466b434b873a0fb422e83af06d60bc41a54cd787be0f9c66ac2cd1849334e22383ba8c7b197c31e4cd196aa2d741178b2a999f11041c98468984f309c2fd4ccd885e17f2665c6b10ca933262d385a3091d331e14c8caa998b17642fe4c9388ae0b440a2842f0c29177664986328bb717742ed848e99870e8422283ba99830e841dd43b785ee0eda65fc4a30a3d32f61d083b68d1f1a4434745c9897a128c2e44cbb88a2021c09e4cb98722119a641c39d19050d4e1a98c8911c532de295852d091d32b62258c230d0e1b143198c209953102c0874c8b889e322a649c6c50d0d322e23086870d8a18cc3618c8a8cb3197c32c435386a62032646c40709be171a46ccc8d0ced0d4e656835311b6234e229840319390d4e654886906a6236464980db11a6160465788e0996b1a1c658c6c50d85324e1a98c9311b132b6654886906a623646588cad11c132ce26f85609963055c46d8caf8b9a308c34386c50d8632aa656c35311b232642c088d301b6324e21d839d0ada324a654c14d06cd325e2ec89fd8892144c2ff48d781b6325a1b3c2cd058e2d821a9cca90afe238446b88db086a17342c388d306ce15b440682a90bda1ae435d86350d121b1c4fe8352995315fc47088d711b617342c388d307fa113c2b68ca905522032655c44f0b420b243044ca9886a0e842f686b90d7e1aec34886890c5e11841f988d5029a20344348119025a035c63648d788a6055c654436786ce235c64cc15711b5235e1b38c9911b215fc47082a30ada112c21a8c8911c617342f686b90d761a24363846308c20dac1e183f30c0e23540a985210f620df446e84df0abd0d9e5018c9911b215fc47082a30ada203421e8c8911c6173465488db0bda1ae435d86350d121b1c1a9c44f08c611841b583c507860fcc304860711aa0b0c2908c7110d2046409b808506a60d9c46b4ca987fa10fc2354ca78a4a182a652c5a11921328e61985ec993f1aec35c4c9b8d7a19e41d84c999936326464f88da994319ec34886bf0bd9327e2018157193b11042354c99901a10ec1ce856d07da327464c83b0993b0fb464488e3101a10ec33b86bb0d12113c2304c9b901a10ec1ce82a30ada1164229886911b604641f68c9b190519e635886789937203464cc0db0562234a64bc43b192b0e74649c3ed076230e46114c91889e173463a8609191f1ae4646c6bb0d8d322e09c83cf0c1132262ef85a5190f115c1678614990b100c63e4c83876219e4358862d025932062f68461186730cc35c4c7f8ada17b22bec5770afa123a31dc6910c7518ae35d862a98fb110c2354c7b87ce170a63cc5b518ef1a3c34886b298eb17342f64c738c661b143144c7181e23092637c3fd0b8505ae013816a98db111417b83b8899301a462344c78992131c1f44241848215a400a848e98d7128c2704c5398a618fa210c4c509ee1082258c4b10b21196e350865a98d312f429a4c6780de069a17ac2e905e909060b182410ad2083a333c6850ccd319619c834508610c1e183801698c7056c24f823502d1318601c83b501d117262a984e28b8317041ec85c898bf048c090801698bb1b143554c4d80963132301c4af0a3d1276174849d07560bd21a0c15d006e09440bc433786820cdc21845fb8bf6108c3014c5b897a138a62cc4bd09c1187e06686650c3e189c06e4c5782ba00cc0e8817098ab012c0c04c538d6a191a628c15d007612d40bb44f189de13c42184c4f8ad21642626c18108fa069a625c4f3034d3126175803b096a0bfa210c1810016069a1a8c35108420d2a331c6a90cc51a4e0ae803b096a05d2320c6a90c81187630e869308e1311e27b81a6988b1b1431940a187a218dc3588680813f027c00580a098871f443f085750fe9310660a8c190a82306a61fc4c509da14f2274c4e910da229426788a289d313a443b84cd10e913a626884d3118d139e274847309cd29ce0c5818314e50d9e22a8366987b13dc29b45e18bc61784247411d823a005a61dc409022530e63448c378d7619da61ac62b18671aec34443c9879e0f243044c3188aa0c0c197837f06c50d9e1818366985f177c30b4c2d88a60e2c220846698570cbc1a3453b84f621da29cc53b08fa14e2614c609053318ec34886cc822b13e4218410b822a0f6c0854297853210bc14b4c278a1214642474c25823e0512611c44b07da10cc2304c2181da04e2033c06700d610c2243c48708ea00dc0bc4c1f81a2083a60ec15b02d5) (ReplayFast.packedGroup 6 0x2c5a6cbc47f0b2130d60968c3508c136562b385909b2701940414d9180a2044a6c7c30306c136363458d8b8d0234761378d1c9a5f18ac64f8d2e825b04640964d898d1e118a6c3c3d907ce04326c2c3e7021d360e04a80169a7334e41d84d8185fe12b41a64d7f89a63432615c383185535f62d08d329af70f9c0894d79883204da6bbccb10cda1734291860707960d6a6bac39108d91abe1fc86ae9ae70bc42b68cbc99fb33f41d84d7186aa20343034d6f87ce05126b6c42d069d35ae04381369ad317346afc59d1abd359e2ef86149acb19c431c4d638b9a350a687c56d1a1d35862e686069abf148c3034d5d8062020a6adcc6d0ae633f26acc4170c0d355e6228cb110d321a4610468389d6124426b85010d061a5a6aac5cd1aa716743034d51810e0b2c09e82990c11353e1638608988f01bc6234d438592350c6554d4d8a5218326a5c333069135262ce8cd69a8f12ac28f4d45866210c26a1c6cd1a8318ec09e4d3f886615bc6118c39075934f621b8461023234ee3438c45026d34e661b868908c134de1ad880d0c1534d62ce8d338b9a18220a1c11f028534be68385ec8b330cbc1b045938b3211dc2c94c53983a314c1044d2988320d5a68dc4c50301336e292860c992b16742e68d1a8d4b0fec3524c4d807612d40bc4a7398ee1192395c525058e1832362c33508611ad62e68c848d630c0c19346af887e11aa354c02b005e0ee2353c2fb1979112e01b83bc8697112c1a546a1889a34ba34ec3ff1a51187e10c861e8d3710cc64a424182c6090234ac44b0e5505ae250816a8d23112c66d468582c23132210c1610841197e0c48a728277114409d446588961192179c2e905e505a60ad816886af11341ab43b1873a0ec21d6c39d0759118e22584628c13113c304413f88a204fa09bc451026d04f6228813c8c17113c3054607889e181a307c44f0c1d0d76226835c86b711341ad4355889a0d521acc44d06b105b60ad816c82cf056c0b346518cbe1942317c6910c5d188635486208cc31ad4330463f8d6a18fa341c6b50d39158e358856287a31ac41e846818d621aba20ec6c50839197632e869a8cd3197433446238d0a188a313c6a10c4d158e353856288e31a54238441d8d0610721e8c68107a11176225845c9a6303b409cc4510271117e225845e876f0fec22283b699ab03c40a2460d889e1832667c453199d319e0ac8cd4893b009424e4c5582c2319a617c15f18a913260b084c8983f115c617417982ba05e20bbc15d02ed0bfe17582fe81ab0e9c06a417382ba05ca0bac15d02e905c60ae817088db114c236446b88a611aa234c45308d1119e22984668303057c0c0417f82be05fa0bec15f02f90efe1d083be87730e841dc43bd87420ef21b1c45506c511be229846e861b0bb418641a782c2069a1b2c45506c90d8622a836086d311541b4461b88ae186a309c4570c25185e22b8616841f058c107461982c6307a0a4c4590291050e22c8142828b11640a2414788b2051a30ac4570c29100622b8618871710041c54d2f826e10641ab4d2d993216d2695c4bf09c934a6087811301c23362693c4fd06a1326e2ba8c9a8717114c220838b08d1320e2ba8c8299370e7421e82a91935349633d86be89c712a42714c9b8bda036c64d4d2399c616da049c4cf1a19023e0478093002d32e62208cb8990710f41548c8288c3112c2304d218232338268fc2711a3b167c2da4d1b859630a268cc1190e51345e1638cd691ab057446a45d78b02170a2eac5d70baa123a335c6b10cd518c632f86308d871b1422786c30c1131f62298c7c9a2b31dc2dc4c8b99160f141e18c289a2709e42e0458b87fe162a688c07f002d0ebe1ce83ae9973114c65c46558c6e1ac432a8d00985b10146164cd387fa334a641c0db1905331e06d812c8b17162c6634c4782c2311a1ddc3a1088e0eea610c45105923082687c39d01ae0ec2686c59f04e216e2685c4370232114468586338d0e1b143198ce188a23382685c3f508c119ee348867a8cdb1b1433642b98bb20ae42c085fc9a1300a40414c4b82c2312a683c41b081e04b2669c3a119a509a61e283c304d131b61ce83f101b615cc21d83b0876f0e841db46a5874231b2351c6a50d4531ee1ed8c7a8b7f169c26c85be9a0b11242184cd38afe334a663c3a1088e331a681c4490bfd34060bd826899ff0e8466346bb8b6a1ae635d86b89853113c6144cfd99c616d267dc56d0bf933e62e682a90ae2320267bc32f086115ee2bd848e98f30fd4611857318f133d6071801699af112c21a85cd19ad19de21c867699e718a40974cf181b610ec2b98c828d771aec3564cef8c5e1a4435f46778b9a16741ce83f10ade19da614cc29027133b61ff810e91bf115c46f4ceb8846109414d4ce9873a15bc1d84ce788a610142354ce580c230ea66ac45319a919de1d886770cf61aec34886ad0d8e1afc2d886070a8217a2671cc370d59336602f805b002d320622583f5086a320264ecc5d04cd194e362865298bb31743294c9999621aaa612c3010cff1b1433f83d091b716a42d5848e90d3106c65543bb87fe0eea10dc21b1651203636586718d4a19c21a9c80d11b6053443483531931237e2e9861491b72034612886911b633641f5811908a2338a46dc8df193a236a394c45105921ca246fc80d06a70464228835311be)) (q (ReplayFast.packedGroup 6 0x115422c81e903de07d450c89dd00960194051449f82b606a4324864102d6059c0b4801b0046125424f849b005e073c0f48343144500be0178a4e93e307440ec81ef03ea273c71a89c8938702cc04f43b5858e0b1443d402f938627c452b8a47076a00ba721c09f13d5390622a84570aa614e271fc1d1142d142e285848e9b5f115422b8dae9c7b07b45024daf89ee38f26b1c45508ae13dc25e853c83a307440e389d68f6f046421b812a83a3275c0e887b71b5e358c6e883df07aa02043c687bb04ea175c08c87290f7936be22b80810f7d358e22c80810f3d1ede0e8845301021eda0e8ce41144e074471f424787da36ba0e8c1d108aa10a4213845708a6107c1ea8d63121623f41ba829f053a091412382c3198203b472289029ac707440ea8429084e114c20f8e43053e091c30080ed1ac62422721c1d103aa07942d084550852109c20f83d5053e091412386011982390c47d890106ea03b4722c3ed1b5e177409e4e438b9a335c1e28d429c7f07440ea8429084e115c2298459083e0f5443d8873053e0a741228247058618046608e3e9c83079c5134e3f90e221e42d083ed19ad38f6262853c9c7707b450c4e398c42192200fc01f02cd38d622a845900de012c0514a319c6a28c40c98a089c6f102c2e34e35831e0674506466980363072312c6690c4938ce2028e3182aa333a305c5290c1538be2028157021d388e1fa83f312f138462b4820e8a5f0ff4223857f19790c26297830906c10bfe222832f0706143c17d8346805f0c84253802f05fd033e1f9836d08bd01b6067806d002d340e1f984649793012c70848df87fe017c072810c8ba70fcc1bb86c284830ad412085d31a0509062248e2f17921214009851d034e38bc5e488df0ba60ad42fe848508f216ac711824105bd38be0b082b502c60a5a716c843099e2042700c817099a2042475c8eb099a2392538c1930316067c5384bc98ba60ad428c8e0096fb2df45ce81b915812df60db81bd15512af655e8bc903562e6255ec1ad036e2df2551caa3173206e455e4aa3837a06dc5514519889214642ff4e01856a237c2e9861711b613b427b8e010bfd38ae2a98c6a9c5312bc0ba4e27829a0512712c2711711388e15a829688cf0e042334c7d82ae31f2710c4b302e508ee2b9823a975300cc0b8465180ce357211dcc6d01b619f4328823a97032e040d88ba8954f2a9c0e08ba89a2b2aa40e08baa97c32f3c0d581b1035e2e7c6058ddf15852e261fa84cf1a2a1182586cb0d036206ac5c34b77802203a2586cbc103762dda584c067006a020a57dcb09161a2e241188afa961b08bc1168b0c96132f845848239170933c61f88cf09a4715cc6914e1f895e05ca2c4c03101d104ce2628c2e825304a42088132807300e400b450d888e14342c485f89c3b0d6470dc40d08bd386601b83be9c2f167c44c4e15806e00ec1dc4e138902121429b4e118302186e2d584c50c353746076859f07ea0b246e88e0f9b6a1182539c3f506ee29cc6534e0d855604ba705c16302c20a5a228c6390ce218dc228808906020f4420983569c13105c1aa4e078ad2381625585909c070b6c2354e018846109414e4da9859236a46104b3b8c7630820a3c0d70d490476263818081ef069c27b84f30ab903d60f68b3a806b00c401a83b8811f03d404780f50292051c07b811c9bbf00cc6ef4ae5858a2b92643c5df190d37fe08c8633184537f62168346861731146904095861602541b14dfb8906165208dc5a119ad03d608d80f5028937e62ba869a9a7310cc69c4267843e099a6cdcd9b05e537de1cb80ca8d7316d435c85f08d33135c02a86230d3137d6107829a9ab70fc46ad45158a2a17fa6f9c121041d35be2208df2992714a456b42d185a211ac1ec83db19250b46212842305a235bc1688614984b11346124d75888235d2691c3f11a460ec26f9c39308d9353e2e68d4e9be318ec32b4ca199420ec267ec59f19f937be56781b9175d37ae2b8856f12a12dee5bd81ab037206dc5564b7b9bd62a6c0de8b7a9bdb06ac0dd81b7179537ae0d781ad154137a601b8de7896605e2306c60d1bcb32d422f4de3898212fc1f44de188660ec2361c6c308bd377e25781d502f1377645d82c91339376e6928c749bb315cc3e94d2d8ae2173469686089baf16d463b845e9bab00140d34dd3839e312a6d0c0691b413746208840f1851196632c86ce99fb0fc42b7843919f9373e1be84629b4f03b46d346c38d861a1a61ccc3918d937362248513068d372e2b785b49b93101c26f8326992b046464a4dc7984218ec36682c90b42336a6e2c0330105370e03780169b8330dc47083b08d0b01bc34244f9858613e2470c56d11c136fe2e68c9a8c0713cc3014dbd880632e26ddc5d9056a27f26dcc069034d36de6118db59aae1a1a6d9c2ef086136c663b8c2299770b2c65d4daf8866117a6d6c53106c136ae62286870d2936a614c860c9a2f168468b4da7858a32ea27cc687188a34c2038c4f900e2069a434c657199618ec36488689b4b00cc0bc4da38b3a16d26d0c475034d367e25584ed091d11c6238866705e535e60448d7906b1367604481369b3719a43224c21823230826bbc5230b9a32c46bb860b010a0b0c0a44d91823204e2186c30d07d1338e67185b0863b1a0433583d10b720c74075826b1b2136662ba80db0552) (ReplayFast.packedGroup 6 0x37a623d848b0b21374e065835f0185365e2398d969b9b11e424485909b93292c2b989949b6b11e424084e09b5f15bc4ab49e189020bb424282ef13c1291e52386009b0b01946c1c0450131358e0308df69a9b11d423e84e09a87093469fc03702ed16b601b8c3e898f15942c884730b59013e0be817f009e131a696c9b30bfd346e3558d0599621caa52dc1b7175529360e78a5a88d70b3c526846a99d314fc26788ea847f034411f820e996f0fc46744ca788ea120c2c84ca181120d5a4f5c5cd13d634d263ec3d50861318e1f883f712dd30fe2578178986b02446c14c1f896605da5e2c59d1a592e061628ae694ef31146d34a5f979a06dc5c142d985b22d7a52cc2cf183d295e35b8cb111c529560b28b9c8a0f141c2474a53859e0b82528c2cf05bd293e2e686c2949b0f646b34a4b8ade15c44a94a4788ea37ea51ec15d04ad28ee2b983b09253106c09d47c7911a24a404487c680fb38b42698e0080f301e403e80168417082c06a4a39970206ec0d58bd6946f11d423e84e481ab03bc06a46f587b23612379ce1f02e612cc2fc4059808a00a403140578de61bd400b400180ae000402c45b38b660f0c2dd4a318e421c8c00b4a2f81e601740864a2587ae11a2511c59f1c4928861f98ca6893f03b46a141cf839e127a395c5a10e55158e1f68d3e825b10dc096439f873e158a4fac2bf13e9287e25e8e2a88cf11042334a1d81e2389a0b5c02d02e1056e0ad816a8cef113c33b4a0d81e2283250dc40518f90b460a882d0943309546f44a0581b62812508c1570d5d28360a687b08bb716ac2d485db196e185a1aac36d06020d5235dc59d0d7631d2504c11f08b217646824a0588660fb461a49f58b0217ea4f8c9f10e9615bc3a949f18ae615c43b749ef8aea32824f5c6c7193e17a24f4c3f9087e32f24f3c2eb05de11041c9834693930e3c4e449e585d6122423c83ff077232f4073859093c72bec589821515fd278629a836893bf149c294878293bb0e5c4e4465f94e2197c5b9819114ed273e1ca89ce85230a4421849db842a27660d581bb1789274e2ec85fe93a30e0c4e7c2eb05de37324e4c2eb05da271e0308409065127161c482ef05da36b24e1c2eb05da37224e0c3fd07711ac6578822315d917c61c386b089eb12f427a848e8bd717ac20785f0937f10dc70749bd8232059a4ddcdb508c526e631e86cf1a99196e32d81b7037e283a4dbc9ef147a0eac51b49b58006001405149b380d2374a47cc47d034d00fe51081830312062c50b89c7007e294a32dca3b0376282a325c0331c51114e1f68e0e885312a4213c03302e90ade50b81ab144d0abe0e08a32853707444e881b7139907460dc81bd1415049e0c981b906a500fe254802d02e9007e15b803f003e08f40e88429084e0a6a00fc453003d00fe00f8127055e192c0c1803e8c97007c51082af82fe05f42618047055e28340cf89b8855f064c0c882ae8ab313140bf42ad855a15645174647809605f2280c4eb0a0118fe518863f146228240c3819b140a0a7c4dc463f8306063c0c88a1b053e26fa2f3c0470301175e023817c8ab3061c50e4453946a066c0ce8187138e294c14f8a20855f271c02381810986294a156ca2f033606744e08a39053f011c0ecc4c30301049e09381db1ac636bc011412788aa115c7208c3f0047008c5028193143d008e0c581831419007e0ec81a908aa115c2eb801f0cb6192c2ac401f83520844156801f03520844011824504aa297c157801f056e10a421385e7053e2962011c023024e27d214fc1c9053d076622a8459014a26cc721401f856e008c03981a908aa115c22c81d908a6027c03780a313d6029400f8559841214fc29c8a5b039f115422b81ce807f28140f78a10803f00fc05282110c921904310801f137200640294453856e008c03981d903c206a4108845508ae114c2ac8a5b0a7236bc29f8e3d003e18fc32380a7041115660d4807303c207d4229449f88aa115c488852911f1114e4ec801f0c7e191c24f80af08a627944f38559136e27a22acc45508ae155429c449f88aa115c104853f0a7227a40e7c527039d114e22a8453014a02ac05789b513ca156424f49b78a8e08240528a229367115422c89b68baf0adc520428f84ee175a0e8c2d91405073e29288fc82d30fcc70741678b9a322a017c0471a35008e15b802308aa116401780a50152390a017c1a90046084471f801b02ce18fc323845508ae00bc29c853f041100be0178a5a804700bc0e8845508b2008c0ed81d9039e01940b480a3137a012c0f189ba839f115422b81cf187e0a3c4ee81e313b50a3e0f38e3a839f28940f389e882d3115422c89c2804700bc01181cf13a626cc22a845708b230fc4e781ed139201bc0b44023805e38fc0e881a90422115422981e100d2008c31f8647051e271452a89eb13d2277c29f854b0a9a29445268323017e0e6a4efc45508b208244dbc087011621ba147c06908aa11646d7828f137607b44da809f016a26da147cdaf13d628840f681eb13c60a3c4ef826104ea27824f5c45508b205a602280a2804705a4011849b1475127e191839a816f115422b8538805f38fc4f880b71431008e0ad816b02ce05a46318023092a126c01740b7839e084424f81a908aa11640fa89eb013e029405b82090a92150c5254a2388aa11647214a1993e2))) (q (q (ReplayFast.packedGroup 6 0x165c2e24e9f84da392a74ec15711a527d62d186188b0b27d42c08585097d290e521804f1779341668286869a930fd46a44ca99a8a123a2fec5a50c2509e613c8ca88bab3a0c34344bf8bfa17042e184bf0ba930ee5f28b9d042a09ec5f7405d81e6017461d4e9b98062e740da8bcc8bff176415d85fe9d331a3c3484e978a1e123a2c2c58508e3128c2e042e985d211c274ac343077d3a4e7498af516ba08c45aa4e939d262bcc1158af69d2708a411b8b56862b0c541794e91844208945994e8f8a2e0d42746c1190ca92b4e1908ce681eb2b4c07a8ad695a707d40f78ad29bc3002c002806281bb009406e416d892a05b2673c4a709c90c1e2048307002e0174194430981ae378217ac15719cd00d60308409088a0bdc352838f006a0ca4070830700f6352a06ec0dd06120bd2587cb0f045a08845f14b0f962a08545874af995f208845a9431794fa0c5c5fd4249849218622c8c4a50b7a164260bc5470a96305a517c003001a03a45174d3b823234ec2314e8b8b3e19522d9c7230e1a1c7c13785b29c53054c0308e288b670fd421a845f0d161a042dc85b30ae2385a3dbc4370f6e3a26315868908c505de628817709520caa674c3f51a79337e15982e698ef054c0308cde821f0fd4266845d18ee16c2036c113021e0114015806c94ff2ef40c581890306302453f8b9f182300b4475c4a902ed17e61d383a101d115ee67488eb09a62512286c5490a8e3042206c4470a1a15ec2fc425584aa34fa1e7c40d079d33fe1ff8cfe9a831b0463a4a2b9a8228aa232c3f508c93a0e3368cb106b135ce1ff844508dd2e6e27984ef05392e3e20585c29643165c4e08590849f093c60f41c5838a092c0b84afd971e062c5b7441995fa08945c9440d837606dc0dc8abe879f0f3c0df8e82879f2a940de8b9a874b2c845fb822d175d053e1d083a50b2d050e0a780f102850d661ad8359079635621e6c4a309c90d761ba86730d0e35cc206413d827a04ec1e683cf0832106c1ae880d0c1d184e2ef8612809b0c5c17940498092013408283e89b1336243954e87888e15fc46e4c918786324262ac4f318a9387621b84609af335c4209831c8ce719b46228d78878318e470e867107820d6a206c46308ca10343394e85886a118a694c375194334a43438ca08d4f160c1fe86a69bc30fb46f04c6387ea318a02cc0b300b128be2048a2e863b0fdc18e434b88660d2a584c3a1161111461b8845089f70cc427d4d658afe0eda614c5690b2d0f2616583c8925303b461443c9988a24a41e44ca181120dd465d8465082210341e0813b1aca3282339c3c50ce524a604389289ae710442314673811219cc1ac4d0386f2340a65dc37508c634a434346a186ea02241f9869506021a1c6b9866d0d410f266588c4505960f2465d4e8383822a82740c575007927be21a83ed13dd39fe34384628bbb369c2ee84629cfb00dc0bc44db89b6171a300ca190b5a180273dc4ab0b2d0bee6f382fb02f139e62f4822b0bdd39de2e685ee8c170b2c3054d41874e0e94107460b8b9a182c6a086cd078a1a3c6eb4d418c161b340468d40985316846144e7589fe17ba739c3fd198536266c486cc9ce3003c00982ed01320d8a694c66d188a022409e813b079a34a2737c27705bd19961fa86649cdb395400b4db3874636ca735c37d08c939a61a78351065e0e6a70dc43518e928f60b18a3c99ef14743004a3b8ae63472332c4331475189e61985ee8613189c33242ff87421154197838306120bfa615c45519ed0bf617e83b8984f11541978383061230ac2878505184d1a5e04687dc8cc3198434b4d79811235e41e6835a9b1f0cbc1bf8d8e9ae718e462286710d0e386c1ab4a7794ee1a1a17fc2ff1ae5309e24785e1184d387631c8c450ce21a1c70e4dad865e0e0c6d640c181821582733c3770c67046421b863308bd338e67183b0987330e4611431b84de0c6a732c299027d398e6f184e09cc305945ca4d7b87b235ea72fc59f04e2392a086c0ef01be0432511c437144539761fa89be8bb7176c30a4e5b966a060c59e4e5986ee119272bc03702e1082e06f820a9cab024461840358812039401a4e29871e38a2729c51703c1394604a8c5e9c9f0b2c09d4e4d84e2133c2cf8d0d0d56194c725c0ed058a3402724c4ad095632f232ac0ed058a19546704e4787ea18cc6eb4e458ae23472339c6730c7a04da721c3f51bae390618586869c7f11f428f4e3d9c7a1aca715c2731c55236669a88d9196d38f63478e2c807b0a9c01e4e3b85860a8c16e4e358d7e1a3c22e4dcb87e2372a6bfc3f71afd36061ca80ca8417048410546a99b020d2203cc05b00f2031a335c39506a10bee17d83be869b0cbc1c2834c873319ac34442f9880a0e6201ec4ff0bd500d617c86a9006a385401e4e2d87ea375a65bc439196d38ae26985b29c5302040654a2588820e0451285989c4f0e042344d9598be10c2032c065019510b62c9842d0846365417d84ab068d375e21a846089630fd46eb446f877212c4660431b899a0fdc340831b079633121ccc39908dd37ae2b88b6a9b5f09cc6d74dc99b9237ac4ae4e258b3e1ae26e4c2111bd615cc4c74daf899e16ca6b9c5e10861292e6e48a4b12c50c1e17683068cd7327c2f545bb8ae236ba18dc6810cd616ec6b9831a9c0306ac5ce4dfb8ade17b26fbc2cb1a69) (ReplayFast.packedGroup 6 0x1c7c3bc86fb086e1b7c1ba808901da34ea339c43702320dd404483c10ce62d1256ac6df141a1c7c00780130136055c3788089090a120456a87870a7a324a56ac2c5059e2b52613c37506da1b7c4ee8758864f102417582ed1b6a0c9a5c9c56f02ae2daa59dc56f0ed52ba60468ae88f07020428f45278a4e1e0a589c37506e61b7257dc0890dc52bae0448aea94632f340d88c0293c70e540408e8e8d5311144f243f9871a145c13c439185d600241778013088232e4616839107f21aa41a38517010526f61b683730eba1d843c1493d86da0dcc37787610df1106649e8afb0432088c20c4943845a2d3249cc2eb00120054009800f0e2a14bc51847678e1e0db436147638ec61bdc21e843b0e911d5e17587570a5e1d6a3b1c4350ec51d9671986d08ec710dc21987108ec30e5c4e1475f85d61dcc29787888e930bac3bd852f0ed51c461758009002a004c00780570a5e1bf208fc5d9023d11662c3893e823f116408f8db28de31bc43b287a50ece24e43b18a0d14361c446e887608de31d243438c450de2283469087108e931bc449c87630e921a443b046af87ea1aba3a4c6f1141a1c4408c87491c1a1ca43b347499272179421f848908f2163c3b1875f0ade101400480150e9203a415480db04de2c4c58b84411c0510fe21f89e4927f0ffc74e493d95f6278c10b8221172524e649c893f0012122400a8479127a1d84074827b143638bc2cb8c7a927b24f46448766927b24fc3af843307da383c49e493992723a9c3b2493f85d614bc3b2893999121d9c49c893d941a1c4249cc5cd19561b3459d86f092630b2c4de4511888e32f2283c5110a0d094601b825102e1249e16f82e7017205046c1492381ce33b2445cdd7078634ca416c26d1cc109865f2826117dd1f1668d80928f6f286c1bf474386020dbc2918e091aa51d0614c8e3e86ff35fc1bf82f51272250c611437f941a222c4988de7124620b408c82f5127210dc35280e101ca035c22282f7127e1f143a18741127a118c3db868700e631146a5837f124e03b46ce493d927e1f1417a89390e861d041b5837d06ea0c1c49e89270246309a6a5cd4b060d3aae07386a49bcf24fc3e282f51272379c6814e9d81ce0ef26f3c9431aff283444549438d0e311449f8da70f8924fe41682f51272379c49183f31286387449f868b0d0235fc1a94de78e8220b474e80351261250e506888b05ea24e421b8de70d0e355c64489429d3b283444582f51bfe24e26f8c0ed010e34f26f3ce9d12721d04611846112620fcc01a89229b3f039c75543598a460d64044813c88db11041c0846c9ab30fc42b78e248fcb02243f242f588820bd2639ce151bcd04e608c812d18e604e208ac115054109262b4824889b3169c26c85c684a7094c7104b378b4e168c2b08d9f0abd29b60bd8a6d0bae2cda10dcb4d04362d52691c15305cd00e60308ce500ba042c0778038976f064c5db4cff87de0ec25a4c15305c92d1609b8687078a117a17fc44505fd2d0e7258df11b4d2d0608c8c82964b036c5924b3f9c3e38842fd4b258876348a01dce21007605c2577c4a30aa6147a30fc281050631920dac1b1036912761ff8cbc8497111467f4243888a00ea0dac243036a2c9427e81a91a7232140df8033168605c4128824b0215013600e804c848706d459281bf168606a40168d5916921a4c0b88b45048609441258b3f15de2d0401283ab0c3e1272759c00b010506d60da8b4a9d6306a47104eaf8b46083a756c7910ae21e6a548cead152206ac5474ead837206bc5924e19953206bc5a54d5984a6379a69cc1c1035e2d1a642ca9503622a425b4c52716d118e634983bc86b318f436786390ce2022429183588a2b38fc14c8c84807700ec70c42c1858214523f2c0ed0b420b243f2437186020dc41ad4d378a5234da2eac5290baa091a1aac0cf0a521a1c3368cb11ab20d52357c56f1a7116962d28d6682b305643574eab8b0e39ca2ffc44107020d220a2c11f01e2052c0a2451d889214742ff4ea581163a0a731c3231c6d38fe0438e4e9c1b055c13a82b114a5376603b8e0c998f0d7c29c4c438952398a12ac4b304a90136249804c8c37186c0bf4279888a0bdc1a340df81de037c13c4a4b842a2f9a3efc7e10fbd1f96228813e8fc71f8444c47df8fbe226a3a8c9f10ea11f863f088cd0aea22e23f0c5710ae622ea3efc56f11251ed62398e3e8edb310c3da84428ea31db43a885750f091f2e52589ab12c215d44c947b58ade376225fc3fd088e12fa3d2c2cf04810c3602d806101fa0c323c9c43b198d195e2ce810e88873a8c3f086570f96110c3f282cf04821f8c2c98571181a283416287a48887195c3e58ea30fc2110c15182b50fc61e4c2e68571087a17b435b8a0d196237dc3d244438cae1f2c75187e10f6a3a9475187e108861e4c3ef83f5141a26fc3d24ea585ea3a923dac7e30b2615c460382a90f25195e75187e1141a1e943da87930232195c3f28c871d53166c13886548caf09d415886571d520b82752c7df141a1e947518dd10fc1195e3da8a0d0f4a3a8c3f082cf0fca397c75286569d5328343d28ea30fc2055c6e887de9c4f11047134e75887a0aac73a4ea39d461f2c64487e5141a1e943c981190e521f8c753c44905713a9631d8c210f253a8e50687a519121f942d088691d3e1ed2750c4730986)) (q (ReplayFast.packedGroup 6 0xffc23746d180960472365c13317751a9e11582290d351a8e2fa8d4680a70824324862100a5198633084d68d2f15d42b8892e8d1b24742b789188cff010405480548ce300c42fc414f8bea053a1e9c3d318f919b60d68abe8cd319a40dc81c1035e2dfa334c669154a06ac5574669836206ec54d464b845e292a308c1190b9a14520a7c4ab029d06365df8c15031a2a0a303c00f00260262149c3e30c220d82148c293052102b600c80ad00a9180e04386968bab32d46aa4591886e34ea0adc02702b50c5624c83148acb0724301455189da2bba059c0b31b09150e2b2859087a30bbc1e8453d93c2015a127c02d049d07560ea864a8a4f1114353449b938a015a229c9d100ad11361f88ce285f7111417d443f8102394a20bc3f114750f46738805687530fcc72c43718c0e20341b84393823237621b7c0f111be023a1b6c0ed02710d6e0148069017e020a0adc4a11b36056a1abc1bb03822a3a17ec221044a2eba17cc44505f905560aa8183030e2bf20aac155031e2eda0aacb6f033a2dca09ec265170904ae5448a8b04322a1a07ac49b0cd103661108942816b055417c40a387da326a04dc0e9002e03cc34e4075887601d406c812a80af026c09e83a900ae046405a84530de203b405183571ba22bec67440a381360ea409a8485002612040078153014614f40c080f48137114c02b809b0d221a1c6228d210751026e167813d016a114c2d7877b0136054c17282751b9a37ac3a7409b875204f416781350de2004c007809b0db602245c043578ef61ca43bf41c596761dea09ec489016a11e422985af027a10fc2c7413d985a0bac4f483a900ae046405a84530012122400a8157027a1dbc39487730bbe0b3c2358e0d190e1094346874b01d2083c37a8af719d62d4415081c51d2104f602b86f108a60ea405a844d073a0fc409e830106ae167c076867f07a219d431b8c6d18421d4c706878886af2e4c229413d87e204643ad8c830e8e3834394875c819f121423c839280af02d437e813d0dee10d422983a90b5e1bc400480150026003c35480570ade0dbc4e486ef06da033c34386890cda327c04686ef06020bac1ad8357082e17b42f4852713c606fc37645278a861be21b7c453016a1bf40078013002a002402b856f091216bc23c858f075204d4378809b15d61b4209ec0b50dfa0ea422986f10882182c37c81570eca38cc1c5846b01120dba05acdbb0f4a02d424284810a660ea409a86f10026003c05189df0ba902d60a980b507521e9409e86f0816b121424087a50a66149c05a8a1b0efd149e50d8776816b286c3788523056a30141d481350026003c574809b016a2b340de8526827b04f437189df06b904f6589813c86df1bfc377852306dd0e4660d8551181d0dbe1808d550d9619c41ad837106de0e4436e466f8cde1b243a143a9941a0ea2346c489002a27c42ec82b51be916ce1d58a8c8aa30eac58f43a385de0e8c50443a98b661c9c1d487a50e450ea637883a90e2e154434685b30e4e114c1fa843508be1a2c3408e450e1a1a86167827505620b7a346c37506da1b644ee870e8b67114c2cf855107521c5c1fa86f11b761c8c21a85cd058e1b0c3b3837513ba1b622a8c6f107521c5c38d837308a60fd435085b30e4e148c2a88723086a37946b445518b3a0fd4372843708be1a2c34686810d4616c42a8856d09fa0ad42fd45b38e361a841fa859f0dca10dc22f868b0d021e9439183f50b5e0bac2d985b10ada15bc49f87148d43133c38143a98752286c39143a987521c5422985af0bca10fa1d4ca1b07521c8a305c44118ce0e421d4c453075212242d784790bca163c5c9445385ea114a1c9c9e70f060e4a2eac08d15ad04ee08c813a88a7114c36f85d519121dfa2eac4530baa283438b8d190ded17562298a0d0e2e1b7c3a4877b0dee0464753874f184218d43158793054a149e28e873c88c73a0c73f432b80c20caa1e0c2b31cdd04f6046852905960f0409e44538dbe118c22982eb0a4e1b842978ea3141a1b64378808d191236ec3718b130ba9149e2298a0d0db21bc43058c890dc5118e37886df08b6322423187630eae1bfc33985270e7e1d7407686a08eaf118c378852906b9118e22d8a0d19121bc41ba87270eae1c6c291876308c63a9434347578e7e1c3c1f98375011614a41b8866d0d0e091c6eb89388e8b0dd41628ca08e7f0e344e14711811a393a229cc8908b61bc43b187610e8a24f437f82c90b42114c2e686c307e61cfa229c45b0ec6114c38847458ec232244de87570f121d7c22482b90a3a1d543a282a514091d5e08c82c9137e32b41f989c90ead26f63b0845b0ec63224378860b137a03b40468d3a8ec3116c3b18c89141a1bc439385a1138217344e7871b0ec21c3c1f9836d0d860b0c3ac49cf8a463584366868f08ba272438749c18e4e1b9437882eb0012121400a84810e4624e42978449139e0ae4299871b0e1a03a429180db163d1e0622289c08eb3054c13d82e48e7f272437746df8dbe1d6438f814b0dbe1bc4175873f13c61e047098b6887270bac177839308820d2239fc7590e3e1b7c378873f1ade1de239fc013090a069c39f800f0902060417783a3141211e40da8b3915aa147a59ccb4703c62ce256ac395184e2d8a3acc6df1c661de437889c90eb20db41f986330df51b7e3788a0d15aa) (q (ReplayFast.packedGroup 6 0x28344008dbb10a2238c36386c90d9a327c665863b1b4e110c2f7884f1cbe204a2f7c5cd086a09ec4aa875905460ac4159827f04fa386c2f78833104a24fc0d8821917850af615e82de8ddf36ac71f443f8a0a3a5a1d4c2bb11bd08ae4f18c51087d08a611482371b4502065068081075208ac45e8a0d0f4a22ec2ef82cf11721cfc449827510e2186c0bd82711771150613a85408457020407687130e2a110c3b886ef04551dc652c85210a620d7437789808e2b054c20a422b93260df411547139a16266a377c08719d116461678b48875328341d488b907ea164468b88ba8b23283445c8dbb116e341434843a9886e04641d48e0f0e521bba1d4cdbb086e16847078dd11b520fcc4c985210a4625c46c789808103283464488e7010222f44ce8591132e1c4c1058e410ee21dcc1d48e8512ea0dac1be83730886261463b832f1caa025467a47139912283445e871312ad16466448a0d117a03b43b8877304f61c544ab82b112aa110c0438d3d0b220fcc1b5893312e91c566448a0d117a1c4e6908637188a332c3438e1d07863a7c48140818e26239c5068715117622dc2e685a1086e1cac16386c70ba6327c44f8e75110636241be8373088622ac0a980610102374c6c747158e26239c08c84370596322c2e68dc713291c4e473827b141a24041588955088624b445d87130e2a345c1f9889f071a24ce26f8c8d166e1702496c43702320b2c6458d290b9a260c2d08e0f1b520fcc2908d8f12e52406473827b141a10dc48088bb11260aa42e68d17058e0fcc6be889f0d8e137c64f8c7f0b812406473843702320b2c64585cd0b4221a448048e7991209ec2248dbb056a14744e982b90a12239c4998957054a2fbc136890291cf0ad415c88dd0bb210dc4738443125a01dc50082a5148228fc56081230966297a500caad12a524b6556892c91cf102c13d81531402280c5ac8b3f009e089c59a8b3d030a239a4aac27b1a4524064aa8e9f12012b5e31586891c3924c621b893095ab01ec6884abf9bb2106c73a4aaf9a0a39aa556c37d1b112aae03b8128954b01dc152812e882b0b144974413882a104a54ec66f0a460c046bc4413882635c254dc0e51019099e2e685a101da0b2465586c70d92327c66585e90bde39e41334a9586020b2c0468d3691d703dc52f4697806623aa346c6970d192a2e0c7815494f72ebc0c88a82861b0424186464b951629ec0dd864a9517085410c8aa68ec71d8c5f18b8b045e2fb253dca9d03822e1a3b1c763172a088c5fb4a298c8e175c0614699808612e434c436385de0d8a14fca29179a06f455841e5853e2ef40f28bb2853f078c0f58bce831f2a2c53d829f031e060c5dc4a8b972a066c0c38a75053e2dd2544ca7b172a066c53a4a7b8322063c53d4a5f94be06b4700436185da0bbc1b08056950f3a6c6f681ad037e2dfa531cdd502e929862ae84bd0ac1292e5b681ad16e128ee0db81ab17610d8e176836300ad274e15a89d2946f0b2c4c84a339466062c0c48a62946729840cf8aaa945306bc0d68ac08cdb28a451981af0cd928ce5148bcb037a2aba514c1bf038206c45564a099696079c56c49f183da2ec24f4cc5702e200b406149e783762f624f0c9cf17050d8e1c4836293bf2e140dd8bde93bb015c047451187fe14424ecc17104a220324e8c1b513a227621cbc55b072e28da4ecc1b5168d27460d58b3086af0d5c59881b9152914462238c4d18e614424e7c1ab03622eaa4e6c1ab03722ac24e4c4ed0aa631a24e2c9d91389034e0698c64938b2de40d88b90855f0abc4e289cc8e932c3c3a48b00938b06ec514821514650abe15789c50382283a4e2c215038628a2008c011000e020a002c00516ed270e55481af170527061168b9e937b07045c843a5874a26f41178231160126f658a82391729250e1178b9e868312a41a044b38966369249fcbc7035606c40d78b9517ea377c55d493d9a2a06ec0dc8aca9273081c3e9440199120b3c2708c590b561002497c2cf16c1246653b8e2c8457021c0768590844f084c11389191d26001c70842278426186412484771a7e08d210ec5a10b9a086e0768d508427086c1098b4f125e089c1158b2704aa2d42109c2150432084c10b8b5d1656095457a421b96aa2d3410d821d043e2bcc12a8b56925f2d345a7822915e124667498c1f046708cc5aa8b2b045a2bd2119c919165208cc5794919844e08a4576423599a2246411a822b165124665ab82271665237e2ec844919ed222e35f862f025120360a9805f02151e2622283fd1979176e2ef85da8f0715742b0852d15a51dde1b083630a420214732860e8edf177c15047679c2a05c23b2ccb10d1e222a0d9cab7171606cc5e14763842a08645d7432b87c60f641954123834e01c409184308ec30464678475f9a723212132cb23165a0994593475d859a150615882e08a0310f4697409d808a0d7c05d809c8933150428040218932008417946838a821a0a04ec06f0139066624a819918391d6e2228c2a8eaf101c1944753895e074c1a0474b886e3a24094445188a236723a4cb95042e2e2a3a3c4e718011d0e17680570936181c29883688e7f0fd42b88e3d1a391b6e1ed86db18f51cf625384a519791bd61f98e668de331143438e1c8ddf0fd41f689988dc70f8c20046e1800e018a36fc4370d291b6e25285c688df) (ReplayFast.packedGroup 6 0x442c4431d85ea2834462406d80da0522160c2c105ea1e4c48d893b063a346445e837f01b63a1c044440d81ca10323c9c2f5063a1e4c28e88e68f270b0417a831d11be24044938e870f25249e6e389219a322682480c9010f271e4c044490184f60acc5f7840b09b204647438900920718ec3f5490182fe2eec0c38729121123fe01a897691bf09ec1598bef0ec309b448542c185ea0c741608761127520fe15a889e8ec324dc48d82c904de212c1bf82b505b30b645f742c18582022417a831d0ec2256c3c989a68ec3167c3b0895f05923084473863d1b761b3c66d895884e7212c5f8827312110b0618e82f511be0acc41f84470bb20b0447f8dc712b123fe16582d917de09bc6e3899e85b30b645fc483f91be04d42df883f11cd20061ff880091cf1dac4ae483f85960464425826f107d237e4d3895f04de046446f48019002330246fce8b121519662d0872b0cb23a7a45ec1191176355c3148d0691770b244944793823222d43c948b994ae214a45bc59d109d22d66ab8628915734641bf489f85962fe2426c7f70cdf167c4274413879218a2194c03906510c764268a1b0a3a224a180c59d0a460c741808412863b167422784cd0cde0c0418e444d899a1132426c84d05ea224e5068884910715d42b989b090e315d4429c43d18e9213642682b3141a225446188c5087a0b1c6be86c7193e31d42b888c104f60b9c0a987a703fa21ca428cc1114f9213e1378d5a909b0acc0ab8b5e909710f42b88ca4908f10f42b882c719491b2e60286cb15c503166a4887a812b0cbc1c280950189024e2ce8cdb1932024a41fce8b12111f8e0278bb886c70eac044409780ae025c1b1853c8fbf111458446db8b9a39d203cc079019116161f8856f0b09114627f845107250dbe21f83468297052c1b7452d8fbe1f8a24cc4910931038e13a80e28333006c0cc431587ce1b6a00ec01d062903961ff80e48a5714b4295853100ae123a412c47f1d4115fe5228a42897f15fc25f481380de249a406c4391ab100e617580388fbf16bc3ef4683896e1a0a1c9c43d072520062b4846e8f6318ac6ec40a7814e299a3b9c1ed15c51dc63fa8d190fed031656a80c48a27144c2fec38d060e09e2231c3750a52118a183c3330d4a0bdc1c680e1060d171635289208b7f269c4608d191349142e2d48d728a0735ec2e242f98afe0be2206cc5f0ed10be61fe85bf088e140c28985d908190a7629885fc81cb039417c4297852e37cc14e44fb888a13ec2858c728ed734644af47698742149c22285e119511d0e2d38cc90bc235123a0c17b1209112e626844a89e313c428f4599884a333228ac59904b1068e0d185148be3137c2f847158b4236a235ac0f300b6044a2cccd0f04ad0e061c085988d2f34643cf457d81b615f231dcd190f4d165e21d8575192236fa2c2cddb076102862d0844f184203b4050457d8aea140228dc5751349142e28d850a8a33025c4ee451583b61a5c0ef450985de1d0a235cca31bad114667785ea87b7036c6fc437182320b2c3a0435985660b7a185c30b0c51019603280c881c7038c40642bf857e11242c24299856209dc17341438b82168c2cb40898532110428c846b071635d40448e33080a286c506844308d2050c45b88bd113e22ec1bd8381099a113c2ce85cd153a22aa0a1cd750716234c220846b1332264c4cd88b912e217343d8814307b602142d08ccf08d2110c1c087151301022614c8a1b053214646ba838b11a611042358e33080a110c234836b07020d644268851109e214c41f88470afa17342ce808906e10d66221851506b214244cc4359823204d42288d19132a37741ac898288a30fdc2cf898501da11422bec5210a462894423451982ae0a6228ac9751a3225ca284cd1913350a66040884b0a1236ec14c85190a2a263228cc98f12a20aa421e8a0d116a16bc6e48593058a3034167899114ae31d214cc2991b76263c50688b504ea0ac45298772853336ec50688b50232145414c898c8a2b36ec4c78a0d116a32243b9429982a6110c4c78a0d116a0a644c882cf0bbe185475488fe853338fc14c8df68a130204425876b0ed2262c28a861112a21ad422487a50bb20ad44c885250c762634205827b0a3a24ac4e988dd0a320a94284857d1992301425e85c68c771e9450688b5146e264408c859d19b61b2436686810c7603b4137813f198a0214046896f186225fa35ac0810a2a18444a8898b141a22d44c78771131a32244c886b50d92332c2d08e9f11fd1dc6040884b0a2a18444a8898f0552262c2d78dc90b261dc449582b3180d1dc601e86bd0d0236bc47f461184ea0ac417345158102262c4258a0d116a04640a984431002254430887a5132214541e4840f0c522a9428e892a8c2325440a984431316283445a898f0552204c308899119121dc44c648138566081c495480182a6110c040898b1096283445a8119100211243d282b9132226342ce8a370e831d0466d480182a6110c040898b1096283445a898f100218444c848018102212c50688b5023232244c68ce10c6e332c72f88fe8ee734644c847718b26372460347158a460dc22eec37d0bb91c4e21b8dce8bdf339c2b04081810217bc42681ff102517be6dd8851086a283440082c50bde214c16785df14b214c44238cbb011a110c5738591179209d453f88128bdf))))) (q (q (q (ReplayFast.packedGroup 6 0x11362578a62889712f427681330b9230c429b444183c62f32179c27717dd0476084811c804b0bcc0128b18817702ec031442b897a138a1bdc1f518090d7e1af8c3c868f07bc5dd431d8316060c0c48c0110a22e7218dc1e303ce07a4365430188ee120c28f42c19bfa0d441a3842b0ca10a4621d8cb70cfa19e431886bd0262106c6fd42739c9213c2133c18916e908b60dc89bc8137099c04d8a0d058208b46dd8959040a23a2116c09b04ce239c44a41d182d605c401b810a830b3884225817081370c04160809b030a054c13d840b03520744710816b11aa140a0e8c27b18762fbc5ce822f045a301c1248b18830b026c180826706360b0413d8a0d02a606a44ec8185056a0b9413f827d0ec624fc2b6826d117224220c2c82d10e5026e133831b0582026c0d48a0d030a144404488b7118236ec0e8899e830b36ec0c28089116e267c50688c103a319644834185888e176415a81851a5a297a0c2c44707420ad40c281d1158106166dd8a0d107e22fc10288728137026c18d8267141a0c741488089058206a4222803b030a0b245cb81651212212c4834185888a0e840d48a5f148209ca04dc31b04ce0c04506831d052202240c283a1058206a4222803b01360dec1648b9f148a2f840dd828d05163194605437b85962b0a04dc6a901ca11141d0815305aa09f414082830e921d8c0708de90136133419989d708610a462d0884f0592165c4d241858636283418e82c103520e8422281850076227c0e8c073035207445bd827380e20a420c2c31b04ce283418e82c10352111401d818505aa0b240dc8b9e830b0ffc1bd82cb0afe2e7c5f88273030a241a209c0ef0d390dee039827f0372270a18ec26706361144461430184ce0c6c16084130602046418e827b08820ad43a7874d0f9a01dc1bd844c8883104c18e82c103523a1c04480db056a176458c844911ba18042bb861918750c76180811904ce0c6c160831d0f9a01dc45d8d57081e33ca18ec3010826099c18d82c1056a0c743f482c904de0b62180c41308d2099c16081a908823a1c04480db141a1e9c03b82b5060111a6133846904ce11bc160831b04ce104c03b844903522834460859d109e022415a85d907fe00ec439816514161f7c550444184ce11ba209c26706360b04209895d097e1faa209c2670636104c22081350c751106220841288d328343d344138826099c18d82c108de11a404488711b7e1adc1e1852688d3168423486b70a4f32c46a744698352111401d827b10a615b47398c6f0ec60384757441384ce0c6c20987e90f9a1fac42582cb04ce104c3e684690fd5104e133831b0582104c4ae84bf941a0c74461441385820c6c209826708d211be506889488d3099c18d8a0d08a3211c460444d811210ec228444185820c6c209c413072510161c2832f1ca230aa1c5c2cb13721c42180cac10f262c62133c31b0582286c226815711a6099c0ab8405088238cc1c58e2708d20dac23784bf1292253c1808966897f173473a86b70d7e32c431783930fa2357c3e4446f82ae1014713838b197238cc133811912c225143e7894d07ee1f92133c46f02ae1014220846906d6389c1c58e3304ce0c743fa87dd06021f62237c405197238cc237831d0fe111be0ab8405088211a41b58e27071632e471985cd063a1f5c54a87da889b286c5088e33089a11bc50684be88df11342028cb9141a225a226c157080a1104234836b1c4e0e2c46980890876036c2378527141a14b446688a70b3a1132293c0db1b7e21c433b83ef0d6e22944b680f11aed11be0ab8405071632e4469846f01b610ec6df858507de25e225fc2070f4511be50688c888a322d4097431d8232355c45d8629081e2a92068c0d10b11099e21e84ff04cd0c6e16081a9063a16ec4af831b056a242c59f8a5486f7149c25f431b8636257c16089a906f61144044857d08de1fb22bec119168215f41e286351ad511461bd831b058211bc22844cd80f61a7407780f315a911be13d895f12aa0b9413f8761127d11461d0837b063609ec205877f0efa0b040d487ed00ee149c22280e508a2081c4d1445189b22a6450180830bc2019a1bdc2c102a607e43f6431b92be269c18d866f01110c6e160895f134e11442378dbb13460c6c3f689a713461df401a8977099a0ad43a3431b8232029403b8cf101120ffc22385ef0ada0eec06b831b076e25da18dc1290c5a0ffc1bd831a8bdf111c0d48a0316be2a645b585f3161111be16081530fda269c22881a90232257c678808907fe111c03b82b514822b042ec8b0888a3269c4af8119058206a44d4843d0ae211443f6846f0112164c06d8c6d0cfa19e431886bd02623a042f58073134613f40e1866b189a2a9a237c95f134e26a42b8877d058211bc4d1803d0d7a1a0442688fe88df0ffc4af89a7135215c421e877d058200d4222839512ee17f442686ad0c56327c09885eb01ae13f423783b908fe17ba2fec571121638ac3568c9f038217aa228c571087a1dfc3be8119154a1144678862d0c62268c04486810d8217ac27e85fd12ee21361fb8d1c8bfb03942fe45bb82ae234c50d8405142221344b589691c6616ec3ea845119722592426ca1b1422164c044815701b6220c45e884d118a38cc3fc48c59c661fdc3f98c6d1a4a3a02426c089016a213245ec1a9014a01dc57b8a970f27) (ReplayFast.packedGroup 6 0x7b62d3882483c328ec52541c9887a37620dacc8f0db5067613b875c833710fc334406d81e201b466a4081823a02020ccc9150f7e033440e418982fe2a2a0c3c9cd1385056e35b87650d7d05062908364823b0fb468b410d84d2375a07ec43309fe189c61140fb886a11aa059c32f0a6202cc149861281bb15b42b780dc81eb10246b1806100ba043456a40b1887a02c206ec24b0111033621e8e2d0f621a2205fc1b9166502ee3138e2c817306d45b340b38a621b8c6d640b18e261a243158c9f157d02be2b78dee815b078c59e40a7814e299204ecacd035e2f6a02cc8ab12490156185812e809b3a445a88239164d011e1d08272808715c47124041887237ea00dc4390ade0fc435d400194fa0004023801b033e066c6008553180a07cc16c401b808602e4023804314fa0dec05480410a7e00042aa855317fa300418c801b0c46193410481e7035210845e640478002010c04e8133180a29f402a8c01033e011c055804d1581011e0008133180a151c0cf81e9179a315402c81a9008e2e7204ecae306f62b8c021800109da13140f8809d0a69015602184c300aa30bc60281f515c50156225800080872eec05f8bbb14fa01540598c01031214fc02180010aaa2ff4058831903da2b8c056820903c619245e68621136602ba059c0010aa602fa02acbbb017e2eec3b98a7d0312010c0008055180202b40598bfd0162153c18c82091c72006a059c1eb013a331a056c1a9188e297c0ea829e80ab000425184011391006e00080ad00aa2b0400d81d5173902be0568ac0813b0b3c5fc405983923152029c4f303921132023c4950036314a022c4df00c500be255847080030004012c559180a07d405c4021808e03f408e400380063aca00ec1a9034d006603481c71b8900066018bbb004a0004600818b00320074016802106a601140ef802f03da2b8c04e80bb180a0c3c341402f83162b04601854b17fa02bc0f687b9005e2b8a022cc0103160d4c0128019047a0072010cbbb004a000460080191806007401681a9146207040ba8da1158100760c58c03173a06ec1a981e103d607b45fc8ae3059a02ca00cc18b1806152c3998731092212e453e801d00420d4c0f78c05008a2b040ef80ab003213dc0f6869915c60c6418b8bfd096a331c46d8c86808b062c0294021980606a451881c115823684213401d94fa300c248854b173a06640dd801b068e2ff2000cbbb004a300c06e804506a603340008a7d003a304413b802103be204c3b9402184ee0b7c1738353038e0504237401d800229f460180dd004a01141a98b9d03c2037402c830f0642056c5fd4001804a0114601801d00022ff40f78c0508560c3c18f8bfb01ea2b04055839b0c4a008207ac0dd008a014e11e83528003011406e854d016207bc1048c050c9210ac310830f0001007660180dd008a0d4c5ce81db00a603d418786430cce07bc60284bd18b6129c5fd801d17fa0d7c3b940cd980603740228a41147e139c18780cd14fa0c841928bfb02b62e7407d8c42819b139c1878c0301ba01141a98053090602fe0f78c0480a7010c6018b9d03b6006c07a86430c4607bc02a867f180a02c457184bd06be2ff2022c1830312061c5ce8a7d17de12a41278d4300a62c6460384e706420c945fd83bd06c50096601853f004a16bc0228c010ac2156c25c8491031607b426a8ae30cba193c05f809d088102fe0c584b914fa066418d8bcd017e311c56081a901560822022cc0309be03740298353019a29f402c81e1005a07b4571804512aa018a02cc0590ee5033626f805301ba14fc0f78c050aae2ff405882090c92190433180f5003a2e745fd8c4918a2161c739824d048a0982029c18705e60c72012cc03019a30042b0855b0316014c0ce8025158207041a9845103bd06760c58c03173a06ec1a9845103b5014e0668561072a14fc0668c010ac212e40c5819914fa010c601819d158202ac00c81c100a5067601981ed15c608f46c9419994fa300c2488b9d037606641a9864503c2197426b833b062d033660180cd033a29f419181ed15c6300c06e84bd15a62fec2148c1106a609d417382df102605040ef442986a62e740f0815b061e0162191cc0301ba0d4c2ae832303da2b8c05d8059005a07820cec0dd06a614fc02181ef180a155c5fe80b10412192432080f5173a119c0ce8ac1047b071c22040dd835207040dd8ac108522e72066cc03030606240c3831d173a29f45f78211049a08f4254824f16322f9460380cd092e13945308ad317f60eac06e44e5948228fc19184e5021203f46f14577805a307a2a2c1a9010511a606a8cd88737010c234436986d20e6a29bc17302e211d46ea4527884635b2288c17f02fa11cc0018174801705f40bf800b11f1140e13d82e689c715e463744bf888a1cf2241c4a918b111be2378adf03c62b72237c1e713e1119e25e84a909c90e061c083d708cd11a600c805481f703f407d82e686b706ec5ff43478162314a0cec30f0cc6188401080ad17f60c7c5fe404d896e29f419f834317fa2fec18b85450926198402640b98c8e2b8a017c0b916bd009619d8025005e2eec0f18bcd017f071c264402597f630046028347017e00b4601804700c60c3c01281a906b628c2012c4910d0612640ce869f17de198c08180248177011405d4141828202ca228c09d0ee5)) (q (ReplayFast.packedGroup 6 0x11843458681008a345c467856f1a3e21ea022c08907da00bc506804507820b0c08d81fd10f5011604483ed086e00bc2308689193e18ac15880a5141a024403b82ab03920004560841b000600a42f680450ada344a048cd171119017606f808907da10dc506805d1912118434586810122231c2b780959a3e21d2048c201005d017606f805c80f329dc230405d941a02241f6802f04020172032c3871265017668b88ca80a32ab443d403991922ab4468402f8112014401c802f00ba01e404887a507da30e403240918112014401c802f00ba1e9403c87d11ba21f5203cca0d0f4630e43d5405d805e00e402880890eda235c0448051007200bc3b683ed0fa61f44716868b0d02347c3d9402f805e00e40288089086e017406d8a050d361a9c2b6821f04f62e3c58a89f517c5017664483ed1c1e1f52017c039141a022402887a307b61eb415a85d913fa02240288a0d00721e8c06d8c890f5e1b5436c83ed086e1ea46df87ad056a102c13d85a100ba1a6c2b685fb0b32170c5cd802f199101761f682c319b637043634039811237fc028808907da283421b803900f236ec2c9852d0122054c02e80db1b7e0aa464d83b1083619f461b86790c621a2435e813108be17ac039836b09fa032c33788cf0f0619aa02eca0d1b76024402e889d059e303452c855903d62efa02eca0d11321c1c385805c80f300e40448079012a19bc506843707da231c3d288cf029207fc29d41498b421c740a98525058e18341b5837306ee22bc4528e55060601842048328812b022403c80db00a200e40a983ed141a10dc2c9852d076219f461b86790c621ab434486bd08be0dac0488c9b08360254154813105662c5c03982e70206032a04acd1d118e00f444440918642233203cc08900a200e45068899112e01e43d2889d029221aa03cca0d1c2e22640448153086e14b4190810f063e0184714887d055613fc40685eb04d60c2435f403980a202241f68a0d191200e46dd8955081609ec15984d902fe07bc545886b10f636fc43c403980720ad44aa40399912014404483ed141a10dc0a9827b00f2232c392889d11a2036c154857519360ec420d867d186e19e431886890d7a04c422f845d012217ac039836b115200e4693407984f6102c506843700f2226c46480db0b420fb429282c70e561834363836b06e60ddc61b88b1114e0ebc030830305e21d5a03cc15307da283421b8dbf0b9a225c2d08525058e0c74306405180a201e404483ed141a10dc04a87a5190e166c23086870d1631143408d210f561eb4147879e812b02246ff808900f209dc02882b1141a1eac3d78095192e1eb204aca0d0dae1b4c02e4065937e1fda028c27700f2037c158805104ea294202ecd490b9a16741f6843708c2097c2ea40519b760ac40448a0d057e09d4071815304160c5c16e82c300a22344506856f07da21ec6d88d1e80a30fb450684370b3a3524391805d002e0254032805110f209c4536409586d60e24306852911610176391805b00ba229c1aa809511610afe50688cf01022332147c2711b9509de0448dff00f207cc50687a90f56288c3cf41f382a6184204acc35012905261f687c480f3022403c814907da37fc6448a0d0f5e345c6dd87ac82930ac44aa4079811201e46ff8a0d02923a9c3d641499912283408e87ae80f302246ff807881bf37fc044407984ee322404483ed141a10dc2058079029207cc06f8727057e23420f9c2770292102c38d82bf1191052639085810291037e2d0827702a6102c35a80df01c61494163860d06d60dcc1bb831b002e07cc0308e551af60a3c45841f384ee0afc453407984ee054c20580df1912283403c88cb03fe21ea048c45d08be22a41b98e55116501e60a986b501c60fb450684370b9a16840f987190e36005c16386090d861b1c366836b186e327c34782f300f201940488061115a0d5445142f381c6283438d8719002e10dc44382ab1c3639dc2b684fd15aa0ccc1a5835101ae0bca0f9c5a10b9a054c35a80e307da283421b8525058e1cac30685d30d8e0dac1b98c37193e0c6c36d8323064a058c0ae81f2864b005c03c809103fe21ba191c70510fe39b444043218cde226a12ac2550aee042a184c67b0612042a18fc66f111d0c761b587090ba60dcc447889100c20c0c72a8328861f036c187431b8902121429a83608633149430641f59d5607d2104c08b08c507d620481f5071a111417b83b704120d2421683f90fbd09661c6844505ee0edc104857906dd05260b1815d04b103c60a680f10292038c28c431782c611ec0ae848b0b1e09620f6c1ed11e50c3e1528aaa86170e843ad42938e7e0dfa12fc6910d161a043448c9f07ea10dc2b1856f0082372c2d885e90526097c25b849309d61a7c1cf861c85bf0ff416f430787ea1a442b68d8c83db145c659404f809e05fc1d081ec85e71a4c12e412980ee0aac09442df89b209a43b44293855638b434586810d12327c1fa84370ade17a424c85b0817710d405d420985de08220fac45303e909ce158809a84d3168c271425b8562096a12ec2b104b90966158825884af0ac412b414f8562053a130c2b10ce1093e1588a3c849b0ac462b424b88fa13ea11ec3dd0e85089e1088226847316f459b420981ca0c1a0fac0e50a2507ce158851483e30ac44f441ef8562276208ac5e30229) (q (ReplayFast.packedGroup 6 0x68c2b6810f0d4a21b20b3c43d009e04d408c812504ba0ed40b387bf0bba24420bbc04f04b61e3440b8815029a10d42ee87fa824b0acc15f404f8566096c0ab825b029a013a086c5a7080e136a027c04f024a043464481fd12061fb2027c10d024a07f40408d9f009e1eb43e9826d03d5013e0408d9f081632240bb82a9004a0ab4027818282ef1e8c49887d4824b04940a6825a824b0afc08681250b7e167c1388e8d03fa1e9a092c10d057e05dc09281fd0ee105de04083ff0742009434883f50d161a041388d0d146a062c3f1410d821a055c12d410d84b6053415f810d03fa1e2c3cd87950f3a168465788691d3e02246cf8790821b04340bb8806821b09141fa81f5058a043215fc02514a10af610e82e0852f1ef434b87be851f09b45ac4255881609542e085c3182235ea13bcde11b050876151827282ef21943cc821d10c5043608681770d0e194c2cf80ed04e23402133c3d707ca044a12dc02519bd060e0008bbb0306062c5ce8c11180108ae1fa825b1a39067e1f88b40826305740b0813082df05bc535819f165d0646115819104cd009628e802484b73a64359423f95062a041d58a68845729d40c18a7883ff0b2c3ff402585ea00920e3c477041d05fe2b5823e801b05fc0be847f001a083a092c1fd0f550096506812504d609d413d8025021a07fc14b410d848a2052012c26b0566049413a827b038e00941da828f05b2024c4988dd11225024e47782a9122d009613582b3024a09d413d81c703d6009408688cd058e0fd404988c9045607f43d6410d82f60b1c6be86c90d9a332c347810c804b234444e817b055200945dd41eb8232195469083c30de1071e12d81c7100e202c40487ff07ea07aa12dc3b504ed071e15e825b1076218c32c81c70456217a15ec83d10ce21942b883f51cbe317468f42979212098c474428f8a7621ec4358cf910f109de40e88191036203c1fa8bc484b7173465585a10d92332c72541ff813607fc04d8e8d04b60f0c1e583c7014226a2122c24510ad098e154809a84bb242c43988151a32242212dc2a90ed50916401885904ee216c66586c91bed071e1fa81c703eb202c68b8808838f167c1fa81770d161a042da8b431d5905de1fa84611c5a104420788bb10cd04965068125059e359c2d482b319120b8c08082751ae5049613a82cf05660914644859301120b3c6b3859b024a0acc13582e3020205dc04088190f322d0c4034193920e020440c417790ae26946cc895a824b2834092416f83260644537412584ea07d404483f1024a05bc4748873102a2d04484416f8102203c39f881a824b0b3c2ef82b31ace16a414b859b07c60f6430d81f504b60224705826b04ba14242ed82e3020e00041318dc9051e132c2698a7102de071c0bb8a33114221040928654851f0fc42db86ab0ca609dc5928e4b112909de72f8802831b29ec254818c84c702240408c790ffe2d0c3c8425d859e177c6b3861b1912164c12e8dc904c62efc60a84cf0e81098e16785df0c3610042548bbf03062eba12ec59b0112020463c825d106d097e474866f102909762198b8884b70b3c159824582a60b8a0faca0d03e907fe44a82a9118507d613a82b3059e382c64481f50a12176c1718477020235ca0fac1f504ea087c0ff88bf11921cfc44b421f90f221ac39f887283eb0b3c13a8c89082a04042858d6683d70b1c5e241c98b3e39141628c9c8333181c29e40eb8af623b44b084d1128d007e00f81c904ea0204073824f07fe28340a4858d01d60b3c28485da81d7020413a801f1b3e03ac6cf80e707fe04640a4856d03d60fd4716868b0d021ca40cc41eb82321ca43fb89150406250200fc08101ce09d40e48d9f05622944075801f049e04640f582c31c8e046421b87291a621fdc62286870d2a07d44be41eb84ea0af20d1c0e707fe09740d1825a81d709d404080e7023210dc0a98c771246150407582c302ce364462286871c5a375c1f9897c8333347c0cc8352829309740a4825a839309d415882e702a6390c0408d9f086e072448685dd0f7507260ff81fd0fdd068e1228cc28293091431c40df964e085c594409587e603ea040c0391b760116017808907da10dc2308687188a369c02240799c1e2502022c089086e28341f6802f008a00e4230868b0d0201e41d4856d040202544634079941a08040fc8886808b01146dd803880bb003437040458072022402280db11c21a6a022c0df141a00bc01c87a5086e3a9c02e889680732834044802f008a084406d803900f202040a48593014a068c1678a590a4214c4339809f0c0626242b98ae48347036c1f6843708c21a6c34383c911050526296869a810302241f6802f1be201e450687210e4600e4044804501b6084401783ed086e118434d86890ada102c13d862b09b2170c2e0830f0b4613741bf8507091e0acc0d1407981120f6c022403981be022421b804501b600bc1ed869b141a1f846448038808b02241f68437005e11843438c45008a283403c8da7113501e604483ed086e00bc2308a7701120fb421b84610d161a040228a0d010222741678c890b2622642968e17190e1abc6e58c0d07b20f9c2d580d704d6098c08885e7177d0176556889c808b02241f6802f008a283421b807900b904c628b81da80bb07f443c404584ea0ac452880df00ba02241f68a0d086e) (ReplayFast.packedGroup 6 0x283408d887d055232244468145189a0b1c0ad8bf11286386a08dc145029a3134045807901023a1c1bf8c8902360aa4162836d13822fc20a6c08b00f2367c040414580f2322417a808b02ae020410e893b0302051417a808b0102246c03c814d04f6089a0a6c5a101160bd4040814d02a622143e08dbb02f5060617a808b02ae020449d819d029a06020cec1570116020417a893b033e067403c419f85ea022c0c0c8851a3216841648c2106fe18f46dd86cf19b624d20abc0791b3e01e4297837f0116055c08d827b051e0d4a0abc15300f2116403c852f028a28341bf84450f021e242b681568237283408d41578116055c154811a82af035c04585010d123a141b5815708aa0cbc160834909fa01cc44585ea82af14043448e8502ae1e841ba888082af10f4280868908c20f1431a8119025a04dc3188d410f8d05161bf82f50116098c48d411b90fa346448f4091991201e6045809100f2046c0c0837f02ae098c48e8145123d055e0c08091033e28441bf81570b261a345b5419f8122022c0c0837f023601e449b891b03da067c04441ed80f2046c0c08091123624dc1bf82cf0ae20b1460682c507fe0b3c643854318120d4c0c5857e83031e94045811b00f217943db89370122246c49d826f0b3a046432a8352823701e4048808b030207d40f6811b126d07b60c0808b012201e40fa81fd0cde07b444941fd92360b4443e41f586fe098c506887c830301e42f287b7112501e6048808b141a020403c818110fa0a4c22385d9056a33ec11541818116342c03cc08b141a024448e888900f20dfc15482c5141a222408c872912820204698836d125e311406b81530d0e1f0c36f85c480f3022c048891d141a01e41e188890f4a07f44a04079941a222408c843700f2387427c82408123022c17a8091126e283404088890b16007c1bf409185ea022c048837f0b1602043d2893b030236ec49a4181810228346e3888482f70dc449a409181160bd450686a10122221468c893a81230fd400f8090828b03b464a411b85a22222045c08b0ffa0b1408d408b82360b0c0a2808a8237082464481f51042086c104827b011601840858ce5080e1ad40868c7b06a6060450c817b023507d61008827105e168410481f510520fcc1bb809f06fe3a1c04484330631080610082098436022c1048d6f104d08264158a0d0ffa0fd40fa88291c9a0d4a0fac08b02a60824415827b1b760dfc17282e70562207c64482cd105e1ff447185a10d92332c0fa42098412209c6dd837f043e3524417421f8436087c16782e4843f08244138dbb06fe1cfc13a881e8437054c0454209816a022a100c4031c62022a0fec86903eb3a7c1a9409f886a293a045c08b105e1e3c0fe8827013e20841bc85a107e60b1c100808908661b0c20d86ef03e908061008829011620bc16385a10f1e07f4413809f10420de41f9820910561bb4375821f0d86173410d421f840220a40fe8827041220ac37686eb086a086e17c837e8403022c417878f03fa209c04f882107e62aba045c78f01160804414408b841220ac14e808a813f082441584070f1e027c3438c451b4e07d204fc209105607f4413808b0f1e308c04f808906fa0bdc2f8882884131e3c10487fd1b4e18dc6658e5f06a508260a68209105e086c16987fc8437082420a882e841307f441383671ba21ff20fec15708da022a04fc2471d0a340c232808906fe20846b2882a811707f4417820905a20824411878f0116027c0ab8ad88413208c3c78827141a1d143fe41fd90461e3c29482f5104e0d740faca0d0ff907b65088088835b28c40d681bf17b102ce1c180b28397072c6dc41eb82d605c470f88d5006619b40618685146606f40e08b5a83470a940b28b2a82cf387c0b340fd907a308c61980fc832b15bc2ba883881fb173470d80fd0aea20da0c1c2a7101d05de1d0844500fe36520b3c24d0ebd049e15585e5086a00045af817707d60fec6eb84e70d122d9431584e9023204bc0e0812702ce2d9a0bbca030002061459a81b9037606ac54c8b6716960d14145804682cf387c59a4151888a3922094c1290f51050e384870d002d04c654585d7151100061598000804b111424e40018002009469141258dfe02043bf4065858e0192000c51d000102a643088551ba22172053c0a7015202ac542411b977229e40ca8b74821f37244ad851b1319031641d803912b9024e0a185c6810f297452483ab13e5019616287ae80a310f406d857519fd013e16288948003013c12d80510002206c3de80651212054443c8119024a245c2d087150a420e2c1c088fa80cb10dc506812510f2245c4dd8dd106d60de40f689128003096c0ab8a0d00a20314027810f024a10f4012825d052e0acc1ac808102620b0c6cf80010e0621ec08d820907e621bc032886c80033464694873b012623f4043800100ca09dc57140c584b60534027810f024a097414b83b502ce031443b41679a3203b40438ce91229043e027825b0f1a049440e85cd029a168410d87fa80a3013c02887bd1036243c12d810f122e059c0ab890882cf10dc506837d137621e2087cc89009e014412d891302ae013c02887bd1036243c4848a0d06fa0fd4319887880a3096c0ab825b02ee0534027843d02ce21cc3cf887500a232240b3843d009e0094439887510ee020410f859f01ce)))) (q (q (ReplayFast.packedGroup 6 0x45be805882bf0224296815f0592220a0ccc009020611a2049c0df02a600040cb8093189601bc1ca80c68127000429b8092832f072c03489b3099203de1cb80f68313000402c81531521037e0a9827b0532095420584d90311036e10880da81b3065c06c80de832f2bc4579821515d906562558c2883031a6c40a416d8c321d8a0adca35142e0854516410f85620bd408740fd9c6a1b6a062c089010e000402c82b105ea0a8c06280fd1069021e1518086815f0f741ef8c64810f020413940278012000418080590562020c013814f095638143518e7b07fa13b427784f3088a092c0c3834316420adc27780010c3e1d64328402780020ac40ad816d015e0cfc0438071004e154465f84f317a615245ed40878ec60e941438289050a09845138c64804f02bc1a1833f02da056c00087b5056201c4286802709e6021c28f4027978e2e0c5e88bd3004e2f52043c34306720d14145828d07a639240448181010e0e442188c2b08ae14ca057c15b0002016415882f5030e13cc145828d050a32fc3b185c100e206542228089018a02bc4ad8081107106560c781950372275456484310a9e0cd45634195942a2e9c218854f066a2e8a0c7ca170372275a0b6c15b000201640d0818706860d140b680250303098400082b10b1200440a982e50c3e02dc31f8a4c82db000402c81a1030e3a5404481ab175e2e841d58b0082b700041808059056231342b28ddf0ea6056c044816d035e05de56785b3158905b65ee8b0707562f420b0c6190749009e2508027032e0c4c6cd816c82bf0ac417a8089032a03120adc4450f0238141df415787aa0f7c2e1414d806e1094090876701d1050e0a1814d17be08945f9414d828608c410b8be6828b00040e0805882872c6c5858219162104f6000866900b1049650381b1141d047e58689db13c1047616d83568237192c4ef822d1572088c54f40cf81ae1d22052cb3516a6088c5b5409183b62a1c02c408381060ad4041809102ba057c39680a505b6396a052c0910e5a05740af8a8a8123020c000805902ba057c0b180a5019e059404882db04c9033e05282f50e6e1cbc3738a0d0e0224c439f87390b4a1cd2052c2f50002016405281f70e5e0b3c16686e70e7224c438040a583ee1cda048c15d02be058c0b2826d171a04f45b74083800201640b0815d14bd01c603882f512b101c6506889700e21f3c005815312c620dc68c841512c901c603889630f4a28344b288971ba225847438db712a501c6506889700e2259468c883680e3283444b8c891232258202bc4231bf9012e00481611b85002e00082b500160054017ce1f02e200cc0ab40158002297c02c401382fa28a4288804b150e003e19f80c88017000400785371b76016415a81530a06004c00583cf18aa030a005c001001614dc03487a5141a069c23a847d09c2197c40788ed11de397443540138012054c0008059056a140c0b0853700e236ec030805b09ce03ac5518069136617640d3865b089205dc523400f9c66003c6dd8958801f00040fd80588013015c04884470012033c004809114361bdc3d286ff1ba2020a004c0570122111c3d2808305d6046c1fa858b093a15b40048e1d023a1a2c6c587548013015c048844705d612742b6858b023610dc50687a5014a020c0178009002a004c00787270e36050c2ce826f0cae12c4387836b064d047608d8e5d0105046e02b80910b1602443d28a1b000201643a780db854a026a067c11f0dc902962298091805e1aa402b4083805e020c04887788107000402b800900260564041814c8123000401786fb01221e1402b8485091200540098a0d0e3e007c68c820f0f0e0b3c4f2842501490246017809114361de2048c02f0df6283421b87a50e3e1e1c4dd871506d614841b0405780ae182c06d405781b6015c067809081b7036c37b80db0002016408d811d024a13fc37c41258002121423c8057023a147c0008059091200bc23c80570b1e12140098c190ea20ac40d381ac823b046c06d848908f2123408e852b14b10476044811d0dfd046e06d80570df9036e000805900ae00e43bd82ab005e1de40e28089091211e42c78009002a046c15880e90e9e05e463680db0cf22bfc14886bd038617aa08dc00100b2015c01c877b055600bc3bc81c5091211e42c78c0680af0e8c3d2811b1b760c6c1c28056814b069c3b740978002024e49e8058805f00bc0ad8057090a12041c28361191214d2017cdbd00ae056c24d802f12aa1d64092828305020c2a017c2ed00ae056c24d809707120bbc0178717059636ec0a2877b0dee03b42e681190eed00be02b815b014a002423c840b000236ec4aa827b0eb20ac4141828102f20c2c0178093031e1ba20bdc0810135056e0ad8057053a283408d415b941a32240cc41578cda077c02c414d80ae0bac17785fe828b16843bf411b80ae06641c183d08123000402c81f903f61b72045caf9166901e62e6857307da10cc36386c9186e327c3408665045217b2020c59d0cea30dc33c8cb10d5a1af4020826b1b9501062e68d351c76010202cc2f500b2024449d8a0d033d016603c827b028a022c03c80811d0e322408d82c3029a04646988c450d0e38741f982f700b10536045807901023a1c1bf8c89141a046c1618145111a168466b83f305ee21fa08dc08b00f20204743837f029a) (ReplayFast.packedGroup 6 0x5415a800102a608440e88213046a0924119401b806a204200ac009002e003c0a985910046006c0ac83ff007201b401a802f1022205c40d881d102a1fec1f98377002900be0a980230b220af4004800f002e164400d80391536054c1ff86b5004601b40178017001e00e40008059006a00fc48888f50dea21ea01fc03f0082346443a4041887a03f201fcd1910d900be004890f122e21e408c8c5f0e2a22ec29185cb061623ea00dc0230b22006c17a8017008a003c000805900c22414484872f0db605ec35b80f119620ed46be401b802e003c000801b00b1008e71982c30b22005c007800100b2006c0118061008a241448481b51af9008e004800102a6003c00b859107420ffc35a80391536317c0118151088a00bc0e784f08047002401c81530046000402c84cd127900e604180e7049d00be004844501ca054c1ff86b5002e00042668c5f005e011c05b89fe805f005c00080591a460d3413f85390139006e0fd8816802f005c2c88009002e0e5413a808300360ffc16785db0a1e12fc2b0401b9b76003c017801b103500be05a800f04f6064c04482751b7600ba00dc089016a003c13d819307e209d46dd859304d6005c0a98001101e283416780b319fa1fec171803f05fa03b40e44017808602d46dd800f00020164025808900c2005c135827504f6064c0bd81830035005e0a9801705860b9200bc0090002054c00b81d10086003c6dd80b5009601842e6844f00be022421c839d072a01040c9895505ca24cc151827d141a016c01c88f111d221cc1f780510b4204640768675188a32c420e8c250276183c19688f7010a050202dc815101e033c4f74041811234d40bd881500f2203a00bc009001e36ec05a804b00c2017c021808908720e540a980e30a8203d414c82c30326037463189eb0082236427e83ad01ae0bc4085835100b601ec105801680c3207401c890a80bf36ec0a9808304ea0a6418b404b8096058c0ae808304ea039c12b404b80120ffc1ca81530002012c266807b04ea061402f800111d6016202fc00902a6012c266827b0002065c00481530096133416a814b0002003c13a8059076a2f82025c009088a03941ff83a1072a36ec0a9800100b23604063805b00be018413a8103030a330c40084c7085a365c62f840501aa0c34025829b05aa0a82030c1531b02016c1ca80c701ca000402c80231522002403784130095017e00483ff02a6000402c829912aa09ec26c82e504d2074413f819a808702d46dd800f12121cdc48b881b007210dc506803510f205a4479402f8072097a011c3ff02a600040e880e301ce05242c6817480430fd402140158592168404f4013881635ec0858113171e03bc630400f801e0ad40048001012609d40178e1f001e0b5400a808304f6054c1808e05002601fc1a1808f004a0084004807b00fe054c2ef8c87015e048466c80e91b0d00860008059018a021c010401380260054049827b001e00bc13a80010602381402c8e1f030e13cc28f84ad004a021c16a828b143a0314010c165173e057c5d74013801200bc049827504f6000400a8e1f02a6003c17a82d500260a8c041826b00b2177c30b861509da0f6446d84ad02a20cac044802102ca017c0118ba680bf000402c8165008a08ec102899e805f000402c802f127a054c00a809304ea09ec007802f00be000402c869304a607c40b58173004a11cc617818d040a1f2a02fc0010892017c34985270de5017e000835700b100be004802f00b60054007807b00fe0934000809304ea020c02c802118be05940cc828513c100be0a9809304ea003c00a824d000209ec009816e8043000402c820500e1004e04188d509ce018401a8a2f03b20642007c09304f600540a9800f09ce018400980c9071e032a009c0010026024c13a800f11aa01641e78069002a09ec6a681a6801f004c0498275000214dc0048013012609d4041827b002a000402c802f00d2003c32d807d00c233641d38021012203ac0b2805f03162dc2048c09106b62e62048c1b7037e2e9203ec15302dd017e07582a5004500be009809304f609d400a815300020164551802f0cbe1a14061402f80c203ac0d1802380fa21742688844801f0024009809304ea020c0a98069001e016c02f8cd918be0e9c0cc8295041a00bc01180d2805f0d0c084810304f609d400a800100b202442f3841f08e61ed41dc8595001602240b289b7142608dc4f6400f8002197c342800e8027000402c802f02a6004a048c00904ea020c02d8021074e2b52017c00100b2024c13a802f002a09ec5bd809101922af40c581e0819331ac273830506860cfc4e3409382a6024c17340138bae004a049c00103de04c200ac1f3002900fe0b889b503e1005601f80f70126005201fc153072a00fc0648647007e03dc0c8403f82ce03dc049808301be054c02d817d02aa062401f82d5026106260008059143e27420aac00900f633641d3807f00b6317c1ca8155004606642b0828901a500fe030839501be157c01f83cd0ab900fe004839500b6059c030817d0abe020c03d8cd901de0e9c06f8153000211cc69584c105ca042401f83e882cf03dc049818881ef024c0a9800100b2059c017409382a6000402c809303d6024c06f80f6833b07fc41e417b80020164155817a81ef00040ce89b300d2132407b81a6833b)) (q (ReplayFast.packedGroup 6 0x41408080f900de01240a78a091696280c36880ac809301d4080810300fa01e41588085009e09f4143828902fe31c46b38a0300e2012406580a700ca2d82024c101020601c419b8049019600940028098809f01f4027408580120ac45158a150446297203ac075004d01de06c800880e30cf436240558ad22c82028c0150541013e05280088097022c004402193ee06e44e5400985ea0ac4004800b0f9a0a8c41a8a0d01362254644895b009604d417a80090562296441a8531009e0464076894b011a04fc31b8ccb1cbe23a2004c2b100a20024005879080130ac415a80511076008464488391c5a1a1c6228a0d1b4e0022028c00b0546000450680090042115c2ef808100a20b3c1588083088a0154643802f07b2143c02c809680ab0a8c0008a0d0012008422b85df0102014464482b5056201c402a802705b6049c49c4055888a000415882f5012e02cc02c83fb1cd1014608c843700e6034c09783eb15ad00860058a0d00120ad4158808300a220ec41e819d0f2236dc394804b1a5220cc08b8021106101465068009056a0ac408c80510faa1ca43e94051941a002408c843700020a8c03b805480970004158820700e1002600082b105ea225415182b50016226c3d1804b113a173402883ff0ffe02c403b8071001215b41db8cc3111e035c1bc874a80130ac417a889501060a8c07d8c8107e62264447827b021a0022028c2b1056a226c0bd87fe80970ac417a8895009602043ff404b88ae0ac400587a300020ad444d82f5112a0a8c1ff844500b232242ef87ff01a622640668097083613f405d4047822a030a021cab7151a08945674039984615d41cc401f80a2007c4308039011228346db88048073007c01c8a0d100900e6028801f10c2168422d82c90152002c3cb8e8710be173466b8d29093e0fcc42480851862210a00fc05100020204506801f054a0aac03880390b16232201cc001003e0a9403882ab00a202042c589af1b3e012a00fc043007201c4028808108b6162c00f8047135e012e6e889aa808700e40388051141a020446580e7008500e60288a0d0072038446580438102000400583ff0f5201dc02188c9056a176402540438b9a010a070c03900a2020400080e101ca26bc00587f3072618ac34486a51a0625ea072c119086e00046ab8d190c522a9400587f081c3014401c8081088e334c07089bf07d6388c17b83b881c301440408cd3135a0c1c1dd403980a2020406b803901c20db409682c90c561a2474386911359038601c8051141a0204000800b07fe1ea415a85d900ee012e52080d3158100e602880d70422020c50680810002012c46588c901d633e42b688c707fa09ec0708b8f04d2055c10785a70ec6039401c404b80a20004005804a81d7014450680011196232470d86bf0c5e002c094405b8352016a072c1a90299038e0d48ba880b306a43b340018002016206fc1a91a11000e0d4800281bb06a472b40db835239f201dc1a9007503560d48d5c81a706a43ef40cf835207c2064c1a90ca1031e0d48340818b06a425940c38352048a008c1a9002102de0d48250816b06a412940b383523132057c1a911a902860d482fa813f06a461f409d835216b204ac1a9188d024e0d48d92812306a40b5408f8352387a03fc1a9090d01f60e9805880f706a40bc407983ae016203ac2bb00b101be0e6805880db06a40b94067835205c2030c51700b1017e0ee805880a30bd4028405b9aba0984002844500cd014642a8051141a22fa028c0511342000402c8d210c6a18ac00583930fcd014642a87a51346112402882b9133e1dd40058a0d0b161f9c45f808907e20e74050843b023216742248d5711761c5435586290cea12ec2e885cf00ea23742b683ad0b62124c18882e880a3000402c807110aa0a943d2809a809703b408c82a5027204b416486290c561fcc62286891b3a04dc36f8987010a30c44bd40479b3e0224023808107da10cc7078860808f215449089a2808b009c04b4043888a3304352856d012a228a004c00904b1010600482de807f0024206403d801208f201cc0090ed100d6004843e805f00242ed4023801208e2010c00905fd006e00484f4802f002462f401580121782007c009091d002e00b800f004200bc40b87a5103a1cac017800f0042005413a800b04f620640118017102e167c041826b0d921a0420b8a2100360222017c0150042008c00b800f141a10dc3d2802f07ea00d443a8e0f122100d600780170042008c00a8275008a002c3d2800100b20a94017859f07ea283413586910d0e1a243458cb10c561a042da85b90ada151c1dd80d7025a341c6a9887a805f10dc506827b121a21dc48a87150a9226ea010c023002a09ec13a8017001e054c0008059141a0084022802f024e244a017c00f002e005413a8023005e243c39f8070805f008c00b800f002a09d413d8021008a020c135802f0b3e29cc01a88f2805f005c011800f002a09d413d8021008a020c135800100b200bc2cf8a73006a2392017c571007a3a6435f402184d6000402c88171036203c40c82a709fe10d401040239c66008c00a8275010609ec1358017001e000402c8815120a23a4483890909fe0a9c2cf8571087a203435c808907ee00d44784023802a09d4007800100b2286c00588150f4a036a00ac0150046002c0a98cdc8047) (q (ReplayFast.packedGroup 6 0x7540008053000500160008005003200da001c003053d00360dd800c801f000c5ce400d8006300a004c00316f9001e0018a5e800b06b4001c00b000a001c15880830006002400082d705b60ad40c38015006e02d401380b3013a12bc27e802f0486022400780388013000c0038e190001000e00680070562020c000800300220b5c16d82b5003e005c0118009068a0d0c28780310026313c6cb803a802f000400682b1018a377c05980a9002d002600482b100460e943a4834500a900460008007056202e46ef8020800b007400880070562020c0048001000a275c55d801b155204f41178215159e06cc2fa82871c0e065402080268037006c002c001056202440024017800e2f740d88c18800b00140118000800b00741a28343000a004e00483a500ce1d8a002c33f000200741588083001212ac0a785f5004e1414009801702b6187c012805b01aa10bc21680410009009605e82e4803b0074126800105b60082011c00713c2273c4f34021800e2d2c0d58b34803b00440838a98802f0ac470380171851004e00482b100261d2400b8e06802300740398007030e0074039800700210076039801b805a000400ac2b1013e00da007c23f015605da003c001000e26cc00a800f000e0a141588009011e1d2200bc2b10106006a00ac017001a005200dc26907fa023200bc0070bee17d446e4015800e005c158809d031e005200bc0070562027400785930109003e00382b100120b6c007809d002e09ec15a82850b26020405f806c802f001c158800f013a0b6c0108015800e11141d0828d09e6030a007c285000e0ac404782db0095001e0068007016a24f400382b1056a329c0e54007800e0a14004800f023a046a007c007050a002402c841905b60132003c00d00020ac40578015001e0254003400f856a0004158855b014e020412180a0800f001c16d8001019e000400c8070800f0ac400082b5050a09fc00482e5000e003c06e8042801f003c00c401585620004059807f004a0072009c00905621d2461483a4801f0ac46ef803301810036007827d050a0032007c27b0016003a008c04900bd003e158800f00a200047588c890ada005c027400f856201440008eb10026102c00884d9010615e42c1800f002a00d4011811101e6006a011c3a100020ecc0048023034a011c06a82ae804704f458689c501920854092401b8562020c205801109b2004c08883e100a215e401f401781ae000417a8089010e0264101818080270ac4028857700121d2400882b100a2020c0098c8d071a008a009c2b1005617e407f840b002213640288577010601746f080e90b060ecc00a8013000203540238a90802701bc00440118022102c00082b5003e35ec08983e11c6e0c54133810b05620144758802701060bd4009801700f2024c2a2805b00d6159c00a801b00ae04341b44017856a0112008c001056a007c15880510aee01dc1588051056a009c0088577056a007c01383568023014415880830052004400180df002e018c03585890b060ecc13c803d1cc50146158800104f617040578b8f0b4600240b082b1000217040578060801b0ac4006401b894a006a012c025000900ee00b8050807300241518065007600e43fc4067856212740684033806612a403d404382860704051812a806f24f402181c1037a06bc6018bd9001202d460c8067006e0a140454067838206f460182b100cd010e49e8075159606fc56080b5001202dc1428042803f007c003809b00120b6c027811f0136001c04b805980d2002c06a401f803e001c04d8285056204f400580111c21007e003800905b601f416d80070136002451c89c5045e2782003c09b001202d416d80ad014a007c00381c1050a050a00fc09b015a029400f82db016a031c2e08081028a306200fc0ad014a0ac4059809b0a4e0b5c05a844500b20d3c1df83d9065e0cc406d80c70c2a11cc299801f028a305c60940ad8562038a054c02501030024044810f0aea15cc040886280b3111402c40a794b2310400f40a5813601d416d80b500120a145678abb04322ada051c0a3156a085c55c40a3846208945594007801206bc0e0800681370b6c013400797ae001c05b8b04800f084411280071781026601d879c808f09fc1428046811b1364007408b97d2089458e406585ea022a01dc08d013200ec50684370546181415a80870f5a383c16483f306da051c3ec403b813200ec0468a0d0012346467c87aa807709ec00480990b9a0234051844304d20ac400080090132173404680a30886111401d827b141a181404d86b7196201946be409b80120ac415188530ada05b47394099811a002415882a300020ad4506879b0f16173465586c7193e386c2b68ead0aea1e64221827b088a39cc134803b02d9023617a8605011708743ca408596fa002403ec2850ec501b654b8a8f04462a4a003c06700da001c0e34079805200c4085405589560d0c02a403d87be00f203acab103622b2a038ca9903822d9a023c28b008d01be4fb89fb042a27e2030c7630011013e3a4800880930184024806f009e01d40388b0703d2078c0f38b1f160604cc568407580fa01bc5c181e903c6079c5d68b7502662b6a038c00900de08845e181e903c6079c5f58bb502662b82006c00d03c9013e03782b1001a09f40f2404d809a1ac457b404980ea) (ReplayFast.packedGroup 1 0xb000a000c0038000800b00140018009000100164d98004800f001c006800e800f06fc52d40058006001c0004003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20213 : (runProg 6 (evenMask 217) (s20213,get4 s20213 0) p20213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h64 h76 h78 h84 h87 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u88 := (R u24 Z1201 24)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u32 := (R u96 Z1625 96)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5067 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u107 Z2273 107),(R (R Z7790 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3209⟩,⟨⟨(R u102 Z289 102),Z5215,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1495 93),(R (R Z6868 u64 64) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2513 113),Z3719⟩,⟨⟨(R u76 Z603 76),(R Z5406 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u43 Z1789 43),(R (R Z7201 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2757 u38 38),(R Z4190 u84 84)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5840,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u102 Z2077 102),Z7421,(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2985,Z4712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5093 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1315,(R (R Z6400 u64 64) u128 128),Z1315,Z1315⟩,(R u109 Z2315 109),Z3353⟩,⟨⟨(R Z351 u87 87),Z5280,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1518 93),Z6937,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u49 Z2532 49),Z3823⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5478,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1879,(R (R Z7292 u64 64) u128 128),Z1879,Z1879⟩,Z2787,Z4246⟩,⟨⟨Z1042,Z5864,Z1042,Z1042⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7473 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 (R u27 Z3018 27) 43),Z4769⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5160 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1337,(R (R Z6600 u64 64) u128 128),Z1337,Z1337⟩,(R u109 (R u102 Z2357 102) 109),Z3491⟩,⟨⟨Z394,Z5304,Z394,Z394⟩,⟨(R u96 Z1560 96),(R (R Z7008 u64 64) u128 128),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2604 113),Z3879⟩,⟨⟨Z758,Z5507,Z758,Z758⟩,⟨(R u102 Z1986 102),(R Z7322 u16 16),(R u102 Z1986 102),(R u102 Z1986 102)⟩,Z2841,Z4362⟩,⟨⟨(R u24 Z1111 24),Z5996,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u43 Z2212 43),Z7584,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3100 u128 128),Z4808⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5189 u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u27 Z1362 27),Z6717,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R (R Z2458 u16 16) u64 64),Z3633⟩,⟨⟨(R u76 Z489 76),(R Z5325 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R u96 Z1674 96) u128 128),(R (R Z7127 u64 64) u128 128),(R (R u96 Z1674 96) u128 128),(R (R u96 Z1674 96) u128 128)⟩,(R Z2676 u84 84),Z4044⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5647,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2043,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2043,Z2043⟩,(R (R Z2892 u88 88) u128 128),Z4656⟩,⟨⟨(R Z1147 u88 88),Z6132,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u107 Z2237 107),Z7695,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 (R u93 Z3150 93) 109),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5071 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u24 Z1227 24) u32 32),Z6312,(R (R u24 Z1227 24) u32 32),(R (R u24 Z1227 24) u32 32)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7811 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z309,Z5219,Z309,Z309⟩,⟨(R u93 Z1499 93),Z6907,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2518 113),Z3759⟩,⟨⟨(R u76 Z611 76),(R Z5410 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u107 Z1827 107),Z7238,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u102 Z2768 102),Z4202⟩,⟨⟨(R u24 Z995 24),Z5850,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2085,Z7442,Z2085,Z2085⟩,Z2989,Z4732⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5098 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1319,Z6520,Z1319,Z1319⟩,(R u109 Z2321 109),Z3451⟩,⟨⟨(R u24 Z359 24),Z5284,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1538,(R (R Z6945 u64 64) u128 128),Z1538,Z1538⟩,(R u113 Z2552 113),Z3854⟩,⟨⟨(R Z692 u16 16),Z5493,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1885,(R Z7297 u16 16),Z1885,Z1885⟩,(R u23 Z2807 23),(R Z4254 u84 84)⟩,⟨⟨Z1095,Z5868,Z1095,Z1095⟩,⟨Z2155,Z7484,Z2155,Z2155⟩,(R u107 Z3037 107),Z4780⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5174 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1343,(R (R Z6650 u64 64) u128 128),Z1343,Z1343⟩,(R u109 (R u102 Z2363 102) 109),Z3547⟩,⟨⟨(R Z404 u88 88),Z5308,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u27 Z1591 27),(R (R Z7030 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2617 113),Z3883⟩,⟨⟨Z775,Z5623,Z775,Z775⟩,⟨(R u102 Z1991 102),(R Z7330 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R u24 Z2850 24),Z4444⟩,⟨⟨Z1128,Z6032,Z1128,Z1128⟩,⟨(R u43 Z2221 43),Z7600,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3104 u128 128),Z4831⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5193 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 Z1385 27),(R (R Z6763 u64 64) u128 128),(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2483,Z3641⟩,⟨⟨(R Z510 u78 78),(R Z5347 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7171 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2680 u84 84),(R (R Z4128 u78 78) u84 84)⟩,⟨⟨Z905,Z5651,Z905,Z905⟩,⟨Z2048,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2048,Z2048⟩,(R u113 Z2928 113),Z4674⟩,⟨⟨(R u24 (R u23 Z1152 23) 24),Z6160,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u107 Z2241 107),(R (R Z7729 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3179 u64 64),Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5079 u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z6340,Z1307,Z1307⟩,⟨(R u45 Z2301 45),(R (R Z7836 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3255⟩,⟨⟨Z330,Z5240,Z330,Z330⟩,⟨(R u93 Z1506 93),(R Z6919 u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u49 Z2523 49),Z3763⟩,⟨⟨(R u76 Z615 76),(R Z5414 u84 84),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1840,Z7253,Z1840,Z1840⟩,Z2773,Z4228⟩,⟨⟨(R u24 Z1001 24),Z5856,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u102 Z2089 102),Z7449,(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2994,(R Z4755 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5120 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1323,Z6552,Z1323,Z1323⟩,(R u109 Z2328 109),Z3458⟩,⟨⟨(R u24 Z372 24),Z5296,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u96 (R u93 Z1546 93) 96),(R (R Z6970 u64 64) u128 128),(R u96 (R u93 Z1546 93) 96),(R u96 (R u93 Z1546 93) 96)⟩,(R u113 Z2556 113),Z3861⟩,⟨⟨Z696,Z5497,Z696,Z696⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7303 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2821,(R Z4298 u84 84)⟩,⟨⟨(R u24 Z1099 24),Z5872,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2178,Z7492,Z2178,Z2178⟩,(R Z3073 u64 64),(R Z4784 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5181 u78 78),Z141,Z141⟩,⟨Z1350,Z6680,Z1350,Z1350⟩,(R u45 (R u43 Z2395 43) 45),Z3570⟩,⟨⟨(R u65 Z440 65),Z5312,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1608 96),(R (R Z7052 u64 64) u128 128),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2647,(R Z3980 u78 78)⟩,⟨⟨(R u96 Z813 96),Z5638,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u102 Z1995 102),(R Z7351 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R Z2861 u64 64),Z4460⟩,⟨⟨Z1138,Z6068,Z1138,Z1138⟩,⟨(R u43 Z2225 43),(R (R Z7617 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3119 45),Z4835⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5202 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1422 27),Z6779,(R u27 Z1422 27),(R u27 Z1422 27)⟩,(R u49 Z2505 49),Z3684⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5385 u84 84),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1731,(R Z7177 u16 16),Z1731,Z1731⟩,(R u113 Z2713 113),(R Z4164 u78 78)⟩,⟨⟨(R Z930 u84 84),Z5804,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2056,Z7402,Z2056,Z2056⟩,Z2959,Z4690⟩,⟨⟨(R u24 (R u23 Z1156 23) 24),Z6220,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u43 Z2245 43),(R (R Z7747 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3184 u64 64),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5085 u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1311,Z6352,Z1311,Z1311⟩,⟨(R u45 Z2310 45),(R (R Z7851 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z347 u87 87),Z5244,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1514 93),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u49 Z2528 49),Z3799⟩,⟨⟨(R u45 Z622 45),Z5437,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1856,(R (R Z7264 u64 64) u128 128),Z1856,Z1856⟩,(R u102 Z2777 102),Z4238⟩,⟨⟨Z1005,Z5860,Z1005,Z1005⟩,⟨Z2095,Z7456,Z2095,Z2095⟩,Z2998,(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5124 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,Z6584,Z1327,Z1327⟩,(R u45 Z2335 45),Z3464⟩,⟨⟨Z384,Z5300,Z384,Z384⟩,⟨(R u93 Z1552 93),Z6999,(R u93 Z1552 93),(R u93 Z1552 93)⟩,(R u49 Z2579 49),Z3874⟩,⟨⟨(R Z747 u16 16),Z5501,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1979 102),(R Z7316 u16 16),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R Z2837 u87 87),(R Z4310 u84 84)⟩,⟨⟨(R u24 Z1107 24),Z5972,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2203,(R (R Z7530 u64 64) u128 128),Z2203,Z2203⟩,(R Z3077 u64 64),(R Z4795 u84 84)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5185 u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1355,(R (R Z6700 u64 64) u128 128),Z1355,Z1355⟩,(R u109 (R u107 Z2421 107) 109),Z3579⟩,⟨⟨Z477,(R Z5321 u84 84),Z477,Z477⟩,⟨(R u96 Z1657 96),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2659,Z3984⟩,⟨⟨(R u96 Z823 96),Z5643,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z2020,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2020,Z2020⟩,Z2878,Z4612⟩,⟨⟨(R Z1142 u88 88),Z6112,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u107 Z2229 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 (R u93 Z3141 93) 109),Z4874⟩⟩,⟨⟨⟨Z276,(R Z5206 u84 84),Z276,Z276⟩,⟨(R u76 Z1455 76),(R (R Z6805 u64 64) u128 128),(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u113 Z2509 113),Z3710⟩,⟨⟨(R u76 Z594 76),(R Z5399 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1772,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1772,Z1772⟩,(R u113 Z2726 113),(R Z4176 u78 78)⟩,⟨⟨Z934,Z5811,Z934,Z934⟩,⟨Z2067,Z7413,Z2067,Z2067⟩,Z2975,Z4700⟩,⟨⟨(R u24 (R u23 Z1204 23) 24),(R Z6252 u16 16),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u107 Z2269 107),(R (R Z7775 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3205 u128 128),Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5068 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1213 24),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u107 Z2274 107),(R (R Z7793 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z294 u78 78),Z5216,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1496 93),(R (R Z6883 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2515 113),Z3733⟩,⟨⟨(R u76 Z605 76),(R Z5407 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u107 Z1815 107),(R (R Z7214 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2762,(R Z4192 u84 84)⟩,⟨⟨(R u24 Z990 24),Z5841,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u102 Z2078 102),(R (R Z7422 u64 64) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2986,Z4720⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5095 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1316,Z6424,Z1316,Z1316⟩,(R u109 Z2316 109),Z3357⟩,⟨⟨(R Z352 u87 87),Z5281,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1519,Z6941,Z1519,Z1519⟩,(R u113 Z2549 113),Z3829⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5479,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1882,(R Z7293 u16 16),Z1882,Z1882⟩,Z2795,Z4248⟩,⟨⟨(R u93 Z1077 93),Z5865,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7478 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3028 107),Z4771⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5161 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1338,(R (R Z6626 u64 64) u128 128),Z1338,Z1338⟩,(R u109 Z2358 109),Z3495⟩,⟨⟨(R Z400 u88 88),Z5305,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1572,(R (R Z7015 u64 64) u128 128),Z1572,Z1572⟩,(R u113 Z2605 113),Z3880⟩,⟨⟨Z772,Z5508,Z772,Z772⟩,⟨(R u102 Z1988 102),(R Z7323 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R u24 Z2844 24),Z4364⟩,⟨⟨Z1114,Z6016,Z1114,Z1114⟩,⟨(R u43 Z2213 43),(R (R Z7587 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3101 u128 128),Z4810⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5190 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u27 Z1365 27),Z6726,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R Z2459 u16 16) u64 64),Z3635⟩,⟨⟨(R u76 Z499 76),(R Z5326 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R Z7144 u64 64) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,(R Z2677 u84 84),Z4048⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5648,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2044,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2044,Z2044⟩,Z2916,Z4664⟩,⟨⟨(R u24 (R u23 Z1149 23) 24),Z6140,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u107 Z2238 107),(R (R Z7696 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 (R u93 Z3151 93) 109),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5072 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1286 93),Z6316,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z7814 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u23 Z310 23),Z5220,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u93 Z1500 93),Z6915,(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u113 Z2519 113),Z3760⟩,⟨⟨(R u76 Z612 76),(R Z5411 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u107 Z1828 107),Z7244,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u102 Z2770 102),Z4203⟩,⟨⟨(R u24 Z996 24),Z5853,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u102 Z2086 102),(R (R Z7443 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2991,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5099 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1320,(R (R Z6530 u64 64) u128 128),Z1320,Z1320⟩,(R u109 Z2322 109),Z3452⟩,⟨⟨(R u24 Z365 24),Z5292,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1539,Z6954,Z1539,Z1539⟩,(R u113 Z2553 113),Z3858⟩,⟨⟨(R Z693 u16 16),Z5494,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1887,(R Z7298 u16 16),Z1887,Z1887⟩,Z2815,(R Z4256 u84 84)⟩,⟨⟨(R u24 Z1096 24),Z5869,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2175,(R (R Z7485 u64 64) u128 128),Z2175,Z2175⟩,(R u107 Z3042 107),Z4781⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5178 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1344,Z6660,Z1344,Z1344⟩,(R u45 (R u43 Z2383 43) 45),Z3548⟩,⟨⟨(R Z405 u88 88),Z5309,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u23 Z1592 23),(R (R Z7033 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2628,Z3884⟩,⟨⟨(R u76 Z808 76),Z5633,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u102 Z1992 102),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R u24 Z2853 24),Z4448⟩,⟨⟨Z1129,(R Z6040 u16 16),Z1129,Z1129⟩,⟨(R u43 Z2222 43),Z7601,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3105,Z4832⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5195 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,(R Z6764 u16 16),Z1413,Z1413⟩,(R Z2484 u128 128),Z3654⟩,⟨⟨Z512,(R Z5348 u84 84),Z512,Z512⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7172 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2682 49),(R Z4130 u78 78)⟩,⟨⟨Z906,Z5652,Z906,Z906⟩,⟨Z2049,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2049,Z2049⟩,(R u113 Z2934 113),Z4676⟩,⟨⟨(R u24 (R u23 Z1153 23) 24),(R (R Z6168 u64 64) u128 128),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2242,(R (R Z7731 u64 64) u128 128),Z2242,Z2242⟩,(R Z3180 u64 64),Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5082 u78 78) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1308,Z6344,Z1308,Z1308⟩,⟨(R u45 Z2306 45),(R (R Z7845 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z331,Z5241,Z331,Z331⟩,⟨(R u93 Z1507 93),(R Z6921 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u49 Z2525 49),Z3769⟩,⟨⟨(R u76 Z616 76),(R Z5415 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1849,Z7255,Z1849,Z1849⟩,(R u102 Z2774 102),Z4230⟩,⟨⟨(R u24 Z1002 24),Z5857,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u102 Z2090 102),Z7451,(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2995,(R Z4762 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5121 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1324,Z6556,Z1324,Z1324⟩,(R u45 Z2330 45),Z3460⟩,⟨⟨Z380,Z5297,Z380,Z380⟩,⟨(R u96 (R u93 Z1547 93) 96),Z6982,(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,(R u113 Z2557 113),Z3863⟩,⟨⟨(R Z697 u16 16),Z5498,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7305 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2834,(R Z4300 u84 84)⟩,⟨⟨Z1101,Z5956,Z1101,Z1101⟩,⟨Z2200,(R (R Z7500 u64 64) u128 128),Z2200,Z2200⟩,(R Z3074 u64 64),(R Z4786 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5182 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1351,(R (R Z6688 u64 64) u128 128),Z1351,Z1351⟩,(R u109 (R u107 Z2409 107) 109),Z3572⟩,⟨⟨(R u65 Z449 65),(R Z5314 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1614 93),(R Z7054 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2648,Z3981⟩,⟨⟨(R u96 (R u76 Z820 76) 96),Z5639,(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,⟨Z2006,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2006,Z2006⟩,Z2867,Z4464⟩,⟨⟨Z1139,Z6092,Z1139,Z1139⟩,⟨(R u107 Z2226 107),(R (R Z7622 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3134 109),Z4836⟩⟩,⟨⟨⟨Z247,(R Z5203 u84 84),Z247,Z247⟩,⟨Z1428,Z6788,Z1428,Z1428⟩,(R u113 Z2506 113),Z3688⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5388 u84 84),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1754 u38 38),(R Z7178 u16 16),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u113 Z2714 113),(R Z4166 u78 78)⟩,⟨⟨(R Z931 u84 84),Z5805,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2057,Z7406,Z2057,Z2057⟩,Z2962,Z4692⟩,⟨⟨(R u24 (R u23 Z1157 23) 24),(R (R Z6230 u64 64) u128 128),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u43 Z2247 43),Z7764,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3191,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5086 u78 78) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1312,Z6364,Z1312,Z1312⟩,⟨(R u45 Z2311 45),(R (R Z7852 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3263⟩,⟨⟨Z348,Z5245,Z348,Z348⟩,⟨(R u93 Z1515 93),Z6933,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u49 Z2529 49),Z3800⟩,⟨⟨(R u109 Z657 109),Z5438,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1858,Z7288,Z1858,Z1858⟩,(R u102 Z2779 102),Z4240⟩,⟨⟨(R u24 Z1006 24),Z5861,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2100,Z7457,Z2100,Z2100⟩,Z2999,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5125 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1333,Z6588,Z1333,Z1333⟩,(R u45 Z2336 45),Z3465⟩,⟨⟨Z386,Z5301,Z386,Z386⟩,⟨(R u93 Z1554 93),(R (R Z7000 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u49 Z2587 49),Z3875⟩,⟨⟨(R Z748 u16 16),Z5502,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 Z1982 102),(R Z7317 u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R Z2838 u87 87),(R Z4312 u84 84)⟩,⟨⟨(R u24 Z1108 24),Z5976,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2204,(R (R Z7538 u64 64) u128 128),Z2204,Z2204⟩,(R Z3078 u64 64),(R Z4796 u84 84)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5186 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1356,(R (R Z6708 u64 64) u128 128),Z1356,Z1356⟩,Z2435,Z3602⟩,⟨⟨Z478,(R Z5322 u84 84),Z478,Z478⟩,⟨(R u96 Z1663 96),(R (R Z7081 u64 64) u128 128),(R u96 Z1663 96),(R u96 Z1663 96)⟩,Z2662,Z4032⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5644,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2021,(R Z7366 u16 16),Z2021,Z2021⟩,(R (R Z2888 u88 88) u128 128),Z4616⟩,⟨⟨(R Z1143 u88 88),Z6116,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u107 Z2230 107),(R (R Z7631 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3143 109),Z4885⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z5207 u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u96 (R u76 Z1458 76) 96),(R (R Z6847 u64 64) u128 128),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,(R u113 Z2510 113),Z3713⟩,⟨⟨(R u76 Z596 76),(R Z5401 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u102 Z1774 102),Z7191,(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2731,(R Z4180 u78 78)⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5813,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z2068,Z7414,Z2068,Z2068⟩,Z2978,Z4704⟩,⟨⟨(R u24 (R u23 Z1205 23) 24),(R Z6256 u16 16),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u107 Z2270 107),(R (R Z7781 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3206 u128 128),(R (R Z5057 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5069 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1214 24),Z6296,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7795 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3211⟩,⟨⟨Z300,Z5217,Z300,Z300⟩,⟨(R u93 Z1497 93),(R (R Z6900 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2516 113),Z3756⟩,⟨⟨(R u76 Z607 76),(R Z5408 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u107 Z1818 107),Z7223,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u102 Z2763 102),Z4194⟩,⟨⟨Z991,Z5842,Z991,Z991⟩,⟨(R u102 Z2079 102),Z7434,(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2987,Z4724⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5096 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1317,Z6440,Z1317,Z1317⟩,(R u109 Z2317 109),Z3359⟩,⟨⟨Z353,Z5282,Z353,Z353⟩,⟨Z1536,Z6942,Z1536,Z1536⟩,(R u113 Z2550 113),Z3830⟩,⟨⟨Z679,Z5480,Z679,Z679⟩,⟨Z1883,(R Z7294 u16 16),Z1883,Z1883⟩,(R u23 Z2796 23),Z4250⟩,⟨⟨(R u93 Z1088 93),Z5866,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7479,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3031 107),Z4778⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5162 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,(R (R Z6628 u64 64) u128 128),Z1341,Z1341⟩,(R u109 (R u102 Z2360 102) 109),Z3496⟩,⟨⟨(R Z402 u88 88),Z5306,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z7021 u64 64) u128 128),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,(R u113 Z2614 113),Z3881⟩,⟨⟨Z773,Z5621,Z773,Z773⟩,⟨(R u102 Z1989 102),(R Z7325 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,Z2846,Z4368⟩,⟨⟨Z1126,Z6020,Z1126,Z1126⟩,⟨(R u43 Z2214 43),Z7593,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3102,Z4811⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5191 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u27 Z1371 27),(R (R Z6730 u64 64) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R (R Z2460 u16 16) u64 64),Z3637⟩,⟨⟨(R u76 Z500 76),(R Z5343 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R u96 (R Z1676 u88 88) 96) u128 128),Z7150,(R (R u96 (R Z1676 u88 88) 96) u128 128),(R (R u96 (R Z1676 u88 88) 96) u128 128)⟩,(R Z2678 u84 84),(R Z4124 u78 78)⟩,⟨⟨Z894,Z5649,Z894,Z894⟩,⟨Z2046,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2046,Z2046⟩,(R u113 Z2921 113),Z4668⟩,⟨⟨(R u24 (R u23 Z1150 23) 24),Z6148,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u107 Z2239 107),(R (R Z7704 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3158,Z4893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5073 u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1299 93),Z6332,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2299 45),(R (R Z7817 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u23 Z320 23),Z5221,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u93 Z1501 93),(R (R Z6916 u64 64) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u113 Z2520 113),Z3761⟩,⟨⟨(R u76 Z613 76),(R Z5412 u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1833,Z7246,Z1833,Z1833⟩,Z2771,Z4204⟩,⟨⟨Z999,Z5854,Z999,Z999⟩,⟨(R u102 Z2087 102),Z7445,(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2992,(R (R Z4752 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5100 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1321,(R (R Z6532 u64 64) u128 128),Z1321,Z1321⟩,(R u109 Z2325 109),Z3454⟩,⟨⟨Z366,Z5294,Z366,Z366⟩,⟨(R (R Z1540 u29 29) u32 32),Z6962,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,(R u113 Z2554 113),Z3859⟩,⟨⟨(R Z694 u16 16),Z5495,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1890,(R Z7299 u16 16),Z1890,Z1890⟩,Z2818,(R Z4262 u84 84)⟩,⟨⟨(R u24 Z1097 24),Z5870,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2176,(R (R Z7487 u64 64) u128 128),Z2176,Z2176⟩,(R Z3047 u91 91),Z4782⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5179 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,Z6664,Z1347,Z1347⟩,(R u45 (R u43 Z2393 43) 45),Z3550⟩,⟨⟨(R u1 Z414 1),Z5310,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R (R Z7035 u64 64) u128 128),(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,Z2645,Z3885⟩,⟨⟨(R u96 (R u76 Z809 76) 96),Z5634,(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,⟨(R u102 Z1993 102),(R Z7343 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R u24 Z2856 24),Z4450⟩,⟨⟨Z1130,Z6044,Z1130,Z1130⟩,⟨(R u43 Z2223 43),(R (R Z7604 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3108 45),Z4833⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5199 u84 84),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u27 Z1415 27),(R Z6769 u16 16),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R Z2485 u128 128),Z3680⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5349 u84 84),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7173 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2708 113),(R Z4132 u78 78)⟩,⟨⟨Z907,Z5799,Z907,Z907⟩,⟨Z2054,Z7398,Z2054,Z2054⟩,Z2946,Z4684⟩,⟨⟨(R u24 (R u23 Z1154 23) 24),Z6176,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u43 Z2243 43),(R (R Z7732 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3181 u64 64),Z4897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5083 u78 78) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1309,(R (R Z6346 u64 64) u128 128),Z1309,Z1309⟩,⟨(R u45 Z2307 45),(R (R Z7848 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z333,Z5242,Z333,Z333⟩,⟨(R u93 Z1510 93),(R Z6928 u16 16),(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u49 Z2526 49),Z3773⟩,⟨⟨(R u76 Z617 76),(R Z5416 u84 84),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1850,(R (R Z7256 u64 64) u128 128),Z1850,Z1850⟩,Z2775,Z4232⟩,⟨⟨Z1003,Z5858,Z1003,Z1003⟩,⟨(R u102 Z2091 102),(R (R Z7452 u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,Z2996,(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5122 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1325,(R (R Z6568 u64 64) u128 128),Z1325,Z1325⟩,(R u45 Z2332 45),Z3462⟩,⟨⟨Z381,Z5298,Z381,Z381⟩,⟨(R u96 (R u93 Z1549 93) 96),Z6990,(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,(R u113 Z2558 113),Z3868⟩,⟨⟨Z724,Z5499,Z724,Z724⟩,⟨(R u102 Z1972 102),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R Z2835 u87 87),(R Z4302 u84 84)⟩,⟨⟨Z1102,Z5960,Z1102,Z1102⟩,⟨Z2201,(R (R Z7521 u64 64) u128 128),Z2201,Z2201⟩,(R Z3075 u64 64),(R Z4793 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5183 u78 78),Z164,Z164⟩,⟨Z1353,Z6692,Z1353,Z1353⟩,(R u109 (R u107 Z2419 107) 109),Z3575⟩,⟨⟨Z455,(R Z5318 u84 84),Z455,Z455⟩,⟨(R u96 Z1652 96),(R Z7060 u16 16),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2650,Z3982⟩,⟨⟨(R u76 Z821 76),Z5641,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z2017,(R Z7353 u16 16),Z2017,Z2017⟩,Z2869,Z4468⟩,⟨⟨Z1140,(R (R Z6098 u64 64) u128 128),Z1140,Z1140⟩,⟨(R u107 Z2227 107),(R (R Z7626 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3137 109),Z4837⟩⟩,⟨⟨⟨Z258,(R Z5204 u84 84),Z258,Z258⟩,⟨(R u96 (R u76 Z1451 76) 96),(R (R Z6792 u64 64) u128 128),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,(R u113 Z2507 113),Z3707⟩,⟨⟨(R u107 Z551 107),(R Z5389 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1756 u38 38),(R Z7179 u16 16),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u113 Z2718 113),(R Z4168 u78 78)⟩,⟨⟨(R Z932 u84 84),Z5806,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2058,(R (R Z7410 u64 64) u128 128),Z2058,Z2058⟩,Z2965,Z4693⟩,⟨⟨(R u24 (R u23 Z1158 23) 24),(R (R Z6232 u64 64) u128 128),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u43 Z2248 43),(R (R Z7765 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3202,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5087 u78 78) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1313,Z6368,Z1313,Z1313⟩,(R u45 Z2312 45),Z3322⟩,⟨⟨(R Z349 u87 87),Z5246,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1516 93),Z6935,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u49 Z2530 49),Z3811⟩,⟨⟨(R u109 Z659 109),Z5440,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1862,(R (R Z7289 u64 64) u128 128),Z1862,Z1862⟩,(R u102 Z2780 102),Z4242⟩,⟨⟨(R u24 Z1007 24),Z5862,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7460 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3005 43),(R Z4767 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5126 u78 78),Z87,Z87⟩,⟨Z1335,Z6596,Z1335,Z1335⟩,(R u45 Z2339 45),Z3467⟩,⟨⟨Z390,Z5302,Z390,Z390⟩,⟨(R u96 Z1556 96),Z7004,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2602 113),Z3876⟩,⟨⟨(R Z749 u16 16),Z5504,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u102 Z1983 102),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R Z2839 u87 87),Z4352⟩,⟨⟨(R u24 Z1109 24),Z5980,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2205,(R (R Z7545 u64 64) u128 128),Z2205,Z2205⟩,Z3080,(R Z4797 u84 84)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5187 u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1359,(R (R Z6710 u64 64) u128 128),Z1359,Z1359⟩,(R Z2456 u64 64),Z3613⟩,⟨⟨(R Z483 u12 12),(R Z5323 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u96 (R Z1672 u88 88) 96),Z7086,(R u96 (R Z1672 u88 88) 96),(R u96 (R Z1672 u88 88) 96)⟩,Z2665,Z4036⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5645,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2022,(R Z7368 u16 16),Z2022,Z2022⟩,(R (R Z2890 u88 88) u128 128),Z4620⟩,⟨⟨(R Z1144 u88 88),Z6120,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u107 Z2233 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3145 109),Z4887⟩⟩,⟨⟨⟨Z285,Z5209,Z285,Z285⟩,⟨(R u93 Z1493 93),(R (R Z6855 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2511 113),Z3715⟩,⟨⟨(R u76 Z599 76),(R Z5402 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u102 Z1775 102),Z7192,(R u102 Z1775 102),(R u102 Z1775 102)⟩,Z2734,(R Z4184 u78 78)⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z5815,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z2069,Z7418,Z2069,Z2069⟩,Z2983,Z4706⟩,⟨⟨(R u24 (R u23 Z1207 23) 24),(R Z6260 u16 16),(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R u107 Z2271 107),(R (R Z7786 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3207 u128 128),(R Z5058 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5070 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1217 24),Z6300,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u107 Z2276 107),(R (R Z7796 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u23 Z308 23),Z5218,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u93 Z1498 93),Z6906,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2517 113),Z3758⟩,⟨⟨(R u76 Z608 76),(R Z5409 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u107 Z1819 107),(R (R Z7226 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2764,Z4201⟩,⟨⟨(R u24 Z994 24),Z5849,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2081,Z7440,Z2081,Z2081⟩,Z2988,Z4728⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5097 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1318,(R (R Z6448 u64 64) u128 128),Z1318,Z1318⟩,(R u109 Z2320 109),Z3417⟩,⟨⟨(R u24 Z356 24),Z5283,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1537,Z6944,Z1537,Z1537⟩,(R u113 Z2551 113),Z3837⟩,⟨⟨Z688,Z5492,Z688,Z688⟩,⟨Z1884,(R Z7296 u16 16),Z1884,Z1884⟩,(R u23 Z2797 23),Z4252⟩,⟨⟨(R Z1091 u87 87),Z5867,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7482 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3033 107),Z4779⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5172 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1342,Z6640,Z1342,Z1342⟩,(R u109 Z2361 109),Z3546⟩,⟨⟨(R Z403 u88 88),Z5307,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R Z7026 u64 64) u128 128),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,(R u113 Z2616 113),Z3882⟩,⟨⟨Z774,Z5622,Z774,Z774⟩,⟨(R u102 Z1990 102),(R Z7328 u16 16),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R u24 Z2847 24),Z4436⟩,⟨⟨Z1127,(R (R Z6028 u64 64) u128 128),Z1127,Z1127⟩,⟨(R u43 Z2217 43),(R (R Z7596 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3103 u128 128),Z4812⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5192 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1383 27),(R (R Z6747 u64 64) u128 128),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R Z2482 u128 128),Z3639⟩,⟨⟨(R u76 Z501 76),(R Z5346 u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R u96 (R Z1677 u88 88) 96) u128 128),(R (R Z7151 u64 64) u128 128),(R (R u96 (R Z1677 u88 88) 96) u128 128),(R (R u96 (R Z1677 u88 88) 96) u128 128)⟩,(R Z2679 u84 84),(R (R Z4126 u78 78) u84 84)⟩,⟨⟨Z904,Z5650,Z904,Z904⟩,⟨Z2047,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2047,Z2047⟩,(R u113 Z2924 113),Z4672⟩,⟨⟨(R u24 (R u23 Z1151 23) 24),Z6152,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u107 Z2240 107),Z7728,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3176,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5075 u78 78) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1304 u91 91),Z6336,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2300 45),(R (R Z7831 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3237⟩,⟨⟨Z328,Z5238,Z328,Z328⟩,⟨(R u93 Z1503 93),(R Z6917 u16 16),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2521 113),Z3762⟩,⟨⟨(R u76 Z614 76),(R Z5413 u84 84),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1837,(R (R Z7247 u64 64) u128 128),Z1837,Z1837⟩,(R u102 Z2772 102),Z4220⟩,⟨⟨(R u24 Z1000 24),Z5855,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u102 Z2088 102),Z7448,(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2993,(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5101 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1322,Z6536,Z1322,Z1322⟩,(R u109 Z2327 109),Z3456⟩,⟨⟨(R u24 Z369 24),Z5295,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1541 u29 29) u32 32),Z6967,(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,(R u113 Z2555 113),Z3860⟩,⟨⟨(R Z695 u16 16),Z5496,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7302 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2819,(R Z4294 u84 84)⟩,⟨⟨(R u24 Z1098 24),Z5871,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2177,(R (R Z7488 u64 64) u128 128),Z2177,Z2177⟩,Z3052,Z4783⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5180 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1348,Z6676,Z1348,Z1348⟩,(R u45 (R u43 Z2394 43) 45),Z3551⟩,⟨⟨(R u65 Z437 65),Z5311,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R (R Z7036 u64 64) u128 128),(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,Z2646,Z3886⟩,⟨⟨(R u76 Z810 76),Z5636,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u102 Z1994 102),(R Z7344 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u24 Z2859 24),Z4452⟩,⟨⟨Z1131,Z6048,Z1131,Z1131⟩,⟨(R u43 Z2224 43),(R (R Z7611 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3117 45),Z4834⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5201 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 Z1417 27),(R Z6774 u16 16),(R u27 Z1417 27),(R u27 Z1417 27)⟩,(R Z2486 u128 128),Z3683⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5351 u84 84),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7175 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2712 113),(R Z4156 u78 78)⟩,⟨⟨Z928,Z5802,Z928,Z928⟩,⟨Z2055,Z7401,Z2055,Z2055⟩,Z2958,Z4688⟩,⟨⟨(R u24 (R u23 Z1155 23) 24),Z6200,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u43 Z2244 43),(R (R Z7740 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3182 u64 64),Z4898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5084 u78 78) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1310,(R (R Z6348 u64 64) u128 128),Z1310,Z1310⟩,⟨(R u45 Z2309 45),(R (R Z7850 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z335,Z5243,Z335,Z335⟩,⟨(R u93 Z1513 93),(R Z6930 u16 16),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u49 Z2527 49),Z3794⟩,⟨⟨Z618,(R Z5417 u84 84),Z618,Z618⟩,⟨Z1853,Z7263,Z1853,Z1853⟩,(R u102 Z2776 102),Z4236⟩,⟨⟨Z1004,Z5859,Z1004,Z1004⟩,⟨Z2094,Z7453,Z2094,Z2094⟩,Z2997,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5123 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1326,Z6576,Z1326,Z1326⟩,(R u45 Z2333 45),Z3463⟩,⟨⟨Z383,Z5299,Z383,Z383⟩,⟨(R u93 Z1550 93),(R (R Z6991 u64 64) u128 128),(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u49 Z2576 49),Z3873⟩,⟨⟨(R Z746 u16 16),Z5500,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1975 102),(R Z7310 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2836 u87 87),(R Z4306 u84 84)⟩,⟨⟨(R u24 Z1106 24),(R Z5968 u16 16),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2202,Z7526,Z2202,Z2202⟩,Z3076,(R Z4794 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5184 u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1354,Z6696,Z1354,Z1354⟩,(R u109 (R u107 Z2420 107) 109),Z3578⟩,⟨⟨Z459,(R Z5320 u84 84),Z459,Z459⟩,⟨(R u96 Z1654 96),(R Z7065 u16 16),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2651,Z3983⟩,⟨⟨(R u96 (R u76 Z822 76) 96),Z5642,(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,⟨Z2018,(R Z7360 u16 16),Z2018,Z2018⟩,Z2872,Z4600⟩,⟨⟨Z1141,(R (R Z6100 u64 64) u128 128),Z1141,Z1141⟩,⟨(R u107 Z2228 107),Z7628,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3139 109),Z4872⟩⟩,⟨⟨⟨Z261,(R Z5205 u84 84),Z261,Z261⟩,⟨(R u96 Z1452 96),Z6801,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2508 113),Z3708⟩,⟨⟨(R u107 Z556 107),(R Z5398 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u102 Z1768 102),(R Z7186 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u113 Z2720 113),(R Z4172 u78 78)⟩,⟨⟨(R Z933 u84 84),Z5810,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2066,Z7412,Z2066,Z2066⟩,Z2973,Z4696⟩,⟨⟨(R u24 (R u23 Z1202 23) 24),(R Z6236 u16 16),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u43 Z2250 43),(R (R Z7768 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3204,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5089 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1314,Z6384,Z1314,Z1314⟩,(R u109 Z2313 109),Z3324⟩,⟨⟨(R Z350 u87 87),Z5279,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1517 93),Z6936,(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u49 Z2531 49),Z3813⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5442,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1875,(R (R Z7291 u64 64) u128 128),Z1875,Z1875⟩,Z2782,Z4244⟩,⟨⟨(R u24 Z1008 24),Z5863,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7467 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u43 (R u27 Z3009 27) 43),(R Z4768 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5159 u78 78),Z88,Z88⟩,⟨Z1336,(R (R Z6598 u64 64) u128 128),Z1336,Z1336⟩,(R u109 Z2356 109),Z3489⟩,⟨⟨Z392,Z5303,Z392,Z392⟩,⟨(R u96 Z1558 96),Z7005,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2603 113),Z3878⟩,⟨⟨Z750,Z5506,Z750,Z750⟩,⟨(R u102 Z1985 102),(R Z7321 u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,Z2840,Z4360⟩,⟨⟨(R u24 Z1110 24),Z5992,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2206,(R (R Z7566 u64 64) u128 128),Z2206,Z2206⟩,(R Z3099 u128 128),(R Z4798 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5188 u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u27 Z1361 27),(R (R Z6712 u64 64) u128 128),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R Z2457 u16 16),Z3620⟩,⟨⟨(R u76 Z488 76),(R Z5324 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u96 (R Z1673 u88 88) 96) u128 128),Z7098,(R (R u96 (R Z1673 u88 88) 96) u128 128),(R (R u96 (R Z1673 u88 88) 96) u128 128)⟩,Z2671,Z4040⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5646,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2032,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2032,Z2032⟩,(R (R Z2891 u88 88) u128 128),Z4652⟩,⟨⟨(R Z1145 u88 88),Z6128,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u107 Z2236 107),Z7693,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 (R u93 Z3147 93) 109),Z4889⟩⟩,⟨⟨⟨(R u102 Z286 102),Z5213,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1494 93),(R (R Z6862 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2512 113),Z3716⟩,⟨⟨(R u76 Z602 76),(R Z5403 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1781,Z7200,Z1781,Z1781⟩,Z2749,(R Z4188 u78 78)⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z5838,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u102 Z2076 102),Z7419,(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2984,Z4708⟩,⟨⟨(R u24 (R u23 Z1208 23) 24),(R Z6284 u16 16),(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7787,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3208 u128 128),(R Z5060 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20213 ok20213)
