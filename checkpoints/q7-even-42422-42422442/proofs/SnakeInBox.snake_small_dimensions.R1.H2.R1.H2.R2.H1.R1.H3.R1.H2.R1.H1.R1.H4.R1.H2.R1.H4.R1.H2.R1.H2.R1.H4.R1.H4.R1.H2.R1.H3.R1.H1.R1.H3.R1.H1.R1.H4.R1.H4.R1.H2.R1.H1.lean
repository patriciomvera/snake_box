import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s41885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662517) (lf 936836692953399310) (lf 57349)) (node (lf 119307280490633) (lf 89619861569552) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001528610995) (lf 918817891967795224) (lf 138001528610995) (lf 138001528610995)) (node (lf 1843417) (lf 8855446056262632734764) (lf 1843417) (lf 1843417))) (node (node (lf 79790579942186610048679940) (lf 115457101795695841518534718) (lf 1062950677867495480) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 927848736225869854) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 1008889887871205400) (lf 15503777927) (lf 15503777927)) (node (lf 15101272225) (lf 8855446071655795523656) (lf 15101272225) (lf 15101272225))) (node (node (lf 1171471) (lf 3326245) (lf 101166478721066) (lf 1171471)) (node (lf 10994736873683535806474) (lf 954875282128011340) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306960629957) (lf 1080976068271767580) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160193960349040712) (lf 116012436684880) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013756563) (lf 3539285) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376486105250) (lf 8264852992934283558928) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 132505178546321) (lf 9298167906335885885470) (lf 132505178546321) (lf 132505178546321)) (node (lf 1957999) (lf 91268592222216) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335443) (lf 2023667) (lf 127552879132686) (lf 1335443)) (node (lf 3959660571) (lf 107212048416784) (lf 3959660571) (lf 3959660571)) (node (lf 4228341791) (lf 9297870665461944008728) (lf 4228341791) (lf 4228341791)) (node (lf 1810643) (lf 9298077846437966217268) (lf 1810643) (lf 1810643))) (node (node (lf 110512261177481) (lf 3211529) (lf 1071964474192019524) (lf 110512261177481)) (node (lf 6641602578041397330052) (lf 1134999476013858856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455614601) (lf 774711497837576220) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892515) (lf 1080976069211586636) (lf 1892515) (lf 1892515))) (node (node (lf 9731956871) (lf 3227955) (lf 104465953177656) (lf 9731956871)) (node (lf 11611234469) (lf 1080980469741125716) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929465358) (lf 131949851967516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789159081) (lf 14966784056) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 83418980840614172431630340) (lf 3162467) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 8855211853688846254096) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 8264952085320225423400) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 7674701293364533772296) (lf 1974385) (lf 1974385)))) (node (node (node (lf 11074084997) (lf 1108019664322756792) (lf 91269397528596) (lf 11074084997)) (node (lf 10551960982613777399830) (lf 89620801110044) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 774702707247513624) (lf 1630403) (lf 1630403)) (node (lf 6510321749) (lf 7822320309438543102010) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403045515) (lf 3440913) (lf 107763145932836) (lf 10403045515)) (node (lf 31338833174537) (lf 1135006070465912884) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 954857684640038940) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564517) (lf 1135023662786642004) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 3408193) (lf 129755123646526) (lf 44531361898505)) (node (lf 1958055) (lf 131952335110256) (lf 1958055) (lf 1958055)) (node (lf 44535523123217) (lf 8264916051025648255006) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846250155) (lf 16376291444) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (node (lf 3825623079) (lf 7600959357463881646096) (lf 3825623079) (lf 3825623079)) (node (lf 778263) (lf 8855392010868080934952) (lf 778263) (lf 778263)) (node (lf 16175194321) (lf 855771899526365196) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 13355786375) (lf 68727732084845) (lf 828753601639153702) (lf 13355786375)) (node (lf 123705863954577) (lf 113262784528412) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377182341) (lf 7822338305145354944536) (lf 125908377182341) (lf 125908377182341)) (node (lf 794719) (lf 1008908579568877626) (lf 794719) (lf 794719))) (node (node (lf 81000833945388945089052676) (lf 3391773) (lf 101166210285606) (lf 81000833945388945089052676)) (node (lf 101716168335497) (lf 1135009369000796218) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 927843783054671900) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274567) (lf 950363984375562252) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940489) (lf 3539273) (lf 8560226103384309628990) (lf 9731940489)) (node (lf 1974417) (lf 756683904920027152) (lf 1974417) (lf 1974417)) (node (lf 114912858317001) (lf 7822320294045380313118) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127639725) (lf 7674512142180183867400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330428896601853558792) (lf 3391869) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 8265096187314162008080) (lf 3825541145) (lf 3825541145)) (node (lf 2023623) (lf 7527172396562072010796) (lf 2023623) (lf 2023623)) (node (lf 16443662515) (lf 7231952416195958210572) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1106053) (lf 16980549813) (lf 90169483231246) (lf 1106053)) (node (lf 119309428072601) (lf 878296495001272336) (lf 119309428072601) (lf 119309428072601)) (node (lf 1126004372998078634) (lf 1080947480969052184) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777817) (lf 1080958477025542188) (lf 1777817) (lf 1777817))) (node (node (lf 84122371432583) (lf 16913400032) (lf 13959954512) (lf 84122371432583)) (node (lf 88255274414894044227608610) (lf 1134996726899245086) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535120437257) (lf 756691601501437980) (lf 44535120437257) (lf 44535120437257)) (node (lf 876645) (lf 7822347340931912024140) (lf 876645) (lf 876645))) (node (node (lf 43431850270727) (lf 3309863) (lf 127554758180906) (lf 43431850270727)) (node (lf 102815948431499) (lf 1135019269370642508) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854109071898132676) (lf 1008919572671741980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960348811304) (lf 14161313828) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 29138736029715) (lf 3473751) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 6346436645261274316816) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 1134993975972691998) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69826572574799) (lf 93467615510536) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 872488965) (lf 2023657) (lf 7674701296663068655630) (lf 872488965)) (node (lf 10671579275) (lf 878304192119652376) (lf 10671579275) (lf 10671579275)) (node (lf 12819325087) (lf 7822176175558769311768) (lf 12819325087) (lf 12819325087)) (node (lf 1827027) (lf 9298086853637220974644) (lf 1827027) (lf 1827027))) (node (node (lf 7379454313395251101828) (lf 3178765) (lf 1071986464424575084) (lf 7379454313395251101828)) (node (lf 8412526040113556504708) (lf 92367432998952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 918826688060915740) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 9298113889528636407886) (lf 1990851) (lf 1990851))) (node (node (lf 13892722831) (lf 3522869) (lf 129754720993336) (lf 13892722831)) (node (lf 130303739125925) (lf 116556688949283) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 7379454321087469649950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976939) (lf 14161576004) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235091) (lf 3342691) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 7379508356586416799760) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 8855274917277769089064) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 8781695088973470040072) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13221601413) (lf 8389615723) (lf 107762072190996) (lf 13221601413)) (node (lf 88521357615247) (lf 94560953065500) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042086981) (lf 9297969744653746339864) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 8265060181606887161914) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624500363) (lf 3358995) (lf 130852890460196) (lf 13624500363)) (node (lf 57728185999397) (lf 98964502765620) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 94566456066076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241477) (lf 1135039055949430896) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225023080250851340) (lf 3522881) (lf 129755526299716) (lf 1225023080250851340)) (node (lf 11476983951) (lf 138551552360572) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 7379508364282998194206) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930667) (lf 950373883738456132) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 204823) (lf 3482023) (lf 204823) (lf 204823)) (node (lf 7986470969) (lf 900799098767605776) (lf 7986470969) (lf 7986470969)) (node (lf 103367511432038938879508502) (lf 1008898683964227624) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16175177961) (lf 1071944681640542220) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 11208417415) (lf 1711436586065690716) (lf 1062940782262845478) (lf 11208417415)) (node (lf 123156108132504) (lf 123158389325852) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670170696942895236) (lf 918817895323631640) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843423) (lf 7600977402648716738632) (lf 1843423) (lf 1843423))) (node (node (lf 112709673787531) (lf 3522845) (lf 107763280150566) (lf 112709673787531)) (node (lf 11342749833) (lf 102263037648954) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082885) (lf 1135009369000722460) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927463) (lf 1062965519932293132) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026940557) (lf 3391821) (lf 14026940557) (lf 14026940557)) (node (lf 131952939434128) (lf 900799095143366672) (lf 131952939434128) (lf 131952939434128)) (node (lf 123709085573321) (lf 8265060166213724373022) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091565) (lf 828750301493657608) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330573028832560988168) (lf 3506557) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101716973658265) (lf 8855446040869469945872) (lf 101716973658265) (lf 101716973658265)) (node (lf 1777753) (lf 9298059827641410191404) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 107761535320076) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597573) (lf 139104664461525) (lf 93468018163726) (lf 1597573)) (node (lf 7969822190145161576596) (lf 918841536031588368) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 6346391613663047041048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007711) (lf 9297996781644673400884) (lf 1007711) (lf 1007711))) (node (node (lf 110512261111943) (lf 3252619) (lf 16375873652) (lf 110512261111943)) (node (lf 99517413531813) (lf 86869874860062) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135164195684672269221896) (lf 900806791724777500) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892581) (lf 8265096220299510841420) (lf 1892581) (lf 1892581))) (node (node (lf 9961593089371192508422) (lf 3195179) (lf 101167015591986) (lf 9961593089371192508422)) (node (lf 1417261) (lf 954876383787122766) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1008922871206674460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257833) (lf 14966636582) (lf 15638257833) (lf 15638257833))) (node (node (lf 15944596496389) (lf 3318163) (lf 15944596496389) (lf 15944596496389)) (node (lf 29140480991253) (lf 7600815242275805528080) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 7527046293573482151976) (lf 696403) (lf 696403)) (node (lf 132507192090831) (lf 8560117987306438590472) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 1409392645) (lf 2007257) (lf 10738630676) (lf 1409392645)) (node (lf 837756402512576650) (lf 954870333587488792) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 21475344440) (lf 756688308737998872) (lf 21475344440) (lf 21475344440)) (node (lf 1728715) (lf 9298113875234985246772) (lf 1728715) (lf 1728715))) (node (node (lf 1006739467) (lf 3326221) (lf 8560036937906308562980) (lf 1006739467)) (node (lf 11342766215) (lf 1135014320024813612) (lf 11342766215) (lf 11342766215)) (node (lf 128107668971721) (lf 1080956277062172700) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315726437) (lf 1008919574685155406) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671480967) (lf 3522871) (lf 7674728341350577111096) (lf 10671480967)) (node (lf 130303739076749) (lf 1080987066810892384) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 8855193846986918133790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960491) (lf 15570985064) (lf 7449960491) (lf 7449960491))) (node (node (lf 117110136316053) (lf 3309929) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 9297969740255699828752) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 9298059825442386935848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792662138960) (lf 8707502790911056789516) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 7231862348606289805445) (lf 8523833403) (lf 134150351650836) (lf 7231862348606289805445)) (node (lf 105014032031895) (lf 98966985670684) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681115943859833552900) (lf 7822257240352062128152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241755165) (lf 9298086856935755857978) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740152582155) (lf 3293461) (lf 8560226089090658467876) (lf 24740152582155)) (node (lf 10920940896786378440712) (lf 927848738104918074) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15772278987) (lf 927840484519739420) (lf 15772278987) (lf 15772278987)) (node (lf 15906676901) (lf 14966390792) (lf 15906676901) (lf 15906676901))) (node (node (lf 88520417992845) (lf 3227973) (lf 129756331606096) (lf 88520417992845)) (node (lf 16040386703) (lf 6862873421732043227152) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395921) (lf 8855247890182446678046) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727060930637) (lf 76974940848136) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268893331) (lf 3195253) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544570687526) (lf 8855355968876922372112) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2023641) (lf 7822230229749414133804) (lf 2023641) (lf 2023641)) (node (lf 16175145169) (lf 7674584201973245181964) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 13745036271623) (lf 139105067245805) (lf 11946688562) (lf 13745036271623)) (node (lf 303139) (lf 138551552344092) (lf 303139) (lf 303139)) (node (lf 6912811079) (lf 9298086838244058185752) (lf 6912811079) (lf 6912811079)) (node (lf 12986944728738600517712) (lf 918844283602698312) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552868493) (lf 3473695) (lf 130853024677926) (lf 112711552868493)) (node (lf 128104447385737) (lf 954873085252239432) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 954873077803057180) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577847527) (lf 14966439950) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674566190327676371080) (lf 3457359) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7718002739) (lf 1008885487810871312) (lf 7718002739) (lf 7718002739)) (node (lf 132505178595473) (lf 8265069173412979130398) (lf 132505178595473) (lf 132505178595473)) (node (lf 130307497500845) (lf 1062937482117349384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716906541208) (lf 1080943083862753296) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288969) (lf 8855355984270085161004) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300533) (lf 130851279847436) (lf 68727329300533) (lf 68727329300533))))) (node (node (node (node (lf 1597575) (lf 9298262528114529304756) (lf 8560117990604973473806) (lf 1597575)) (node (lf 1269787) (lf 1135014318145765392) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 7526983234382605828120) (lf 8523341883) (lf 8523341883)) (node (lf 614427) (lf 9298059832039456702516) (lf 614427) (lf 614427))) (node (node (lf 110511187370117) (lf 3326211) (lf 1071961175657136190) (lf 110511187370117)) (node (lf 125906229469349) (lf 837761900606865448) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614661) (lf 1008893184392282140) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876131) (lf 8855446073854818779212) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365067) (lf 3326251) (lf 127555295051826) (lf 87420906365067)) (node (lf 59926403915789) (lf 1008922871206674467) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 1080987063388209180) (lf 61028331806735) (lf 61028331806735)) (node (lf 15638241449) (lf 14966669354) (lf 15638241449) (lf 15638241449))) (node (node (lf 29139004465157) (lf 3473761) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864357) (lf 6862963493724590800912) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 8855211866882985787432) (lf 1990867) (lf 1990867)) (node (lf 16175194319) (lf 127552476479496) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 4630683653) (lf 1908953) (lf 1062937482922655764) (lf 4630683653)) (node (lf 1279072873654468620) (lf 83571339714584) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1597507) (lf 7822194189957278826520) (lf 1597507) (lf 1597507)) (node (lf 1663131) (lf 1008905281033994292) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3293455) (lf 101166076067876) (lf 9597722763)) (node (lf 1384489) (lf 954862087988478004) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 837764092583575580) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852630117) (lf 9298167936022699835476) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600770206283894702214) (lf 3506491) (lf 9003056044246666379320) (lf 7600770206283894702214)) (node (lf 1400975) (lf 123156242088032) (lf 1400975) (lf 1400975)) (node (lf 62127843434573) (lf 7379472335485979164702) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906726091) (lf 15838576735) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087250813074) (lf 3342701) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002839869819446395028) (lf 8855274904083629555728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729159) (lf 9298077839840896450600) (lf 729159) (lf 729159)) (node (lf 16175194349) (lf 738678309214519308) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 2617368583) (lf 16846315707) (lf 936838893184614436) (lf 2617368583)) (node (lf 8191210140627843072142) (lf 109962102112284) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 837753102030815256) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980386013) (lf 9298113878533520130106) (lf 16980386013) (lf 16980386013))) (node (node (lf 42333143965709) (lf 3424537) (lf 8781695104366632828964) (lf 42333143965709)) (node (lf 92919941079177) (lf 1008913531397734458) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 1135006070465789980) (lf 44535388921869) (lf 44535388921869)) (node (lf 9003074085041038983332) (lf 116009215295500) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956873) (lf 3408201) (lf 130857453863016) (lf 9731956873)) (node (lf 1417361) (lf 8855121781696298680336) (lf 1417361) (lf 1417361)) (node (lf 62127843385361) (lf 8264979101420431556638) (lf 62127843385361) (lf 62127843385361)) (node (lf 110016824881924623630630956) (lf 78074452492296) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10671546503) (lf 3449251) (lf 10671546503) (lf 10671546503)) (node (lf 466997) (lf 8265069165716397735952) (lf 466997) (lf 466997)) (node (lf 1728663) (lf 7379535393577343860780) (lf 1728663) (lf 1728663)) (node (lf 1990771) (lf 93467883945996) (lf 1990771) (lf 1990771)))) (node (node (node (lf 22541666230281) (lf 14093884496544902529118) (lf 12349341752) (lf 22541666230281)) (node (lf 1351843) (lf 878296495940796446) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 9298113859841822457880) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457315920) (lf 927851482857455688) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046280383705464964) (lf 3195173) (lf 8781587019075087368230) (lf 7527046280383705464964)) (node (lf 128105521160329) (lf 109962102554696) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724033677) (lf 109959619084316) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 1310803) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 6346391609265000529936) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085556881) (lf 8855392005370522796062) (lf 123709085556881) (lf 123709085556881)) (node (lf 8855504637150434525356) (lf 7010501413119470108680) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520954912905) (lf 3539327) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751532957843482) (lf 774702701744455704) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564368585) (lf 927836089694666796) (lf 14564368585) (lf 14564368585)) (node (lf 112434676543674628493180980) (lf 738678309348737038) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))))) (node (node (node (node (node (lf 90117) (lf 139104664576181) (lf 1044923084010487822) (lf 90117)) (node (lf 119309428007061) (lf 79169333723152) (lf 119309428007061) (lf 119309428007061)) (node (lf 102816351084699) (lf 927825091356753944) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 9298167914032467279916) (lf 15101272217) (lf 15101272217))) (node (node (lf 79791760533807327459983364) (lf 2072817) (lf 1071957877122252856) (lf 79791760533807327459983364)) (node (lf 29140078370853) (lf 954870333990141982) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 9298239960631389061144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101206689) (lf 1008916276150272072) (lf 15101206689) (lf 15101206689))) (node (node (lf 17043571204107) (lf 3162407) (lf 104465013653546) (lf 17043571204107)) (node (lf 10994736881380117200906) (lf 954875284275494988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121509793800333) (lf 1135019264605519900) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282160193960349040680) (lf 122609506451536) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089970077883973778) (lf 8855148803294062952464) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132506252353681) (lf 1008893186406088734) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826572574827) (lf 8560036922513145774088) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 1597587) (lf 2023655) (lf 129751902421006) (lf 1597587)) (node (lf 2080595979) (lf 107212584484888) (lf 2080595979) (lf 2080595979)) (node (lf 8523341883) (lf 711652312464211992) (lf 8523341883) (lf 8523341883)) (node (lf 1810635) (lf 918833288486420532) (lf 1810635) (lf 1810635))) (node (node (lf 110512261243017) (lf 3227913) (lf 1044949473497514064) (lf 110512261243017)) (node (lf 8412526040113757855906) (lf 1134999473396146216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595147913) (lf 810740295393411100) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 1135019264740130892) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431687) (lf 3277107) (lf 107764488110136) (lf 113809185431687)) (node (lf 11611234445) (lf 1080980471888609364) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929432590) (lf 138546921832476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638012073) (lf 950373882933149752) (lf 15638012073) (lf 15638012073))) (node (node (lf 83418980840616371454885892) (lf 3195235) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973740181) (lf 9297933711458680799248) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 8855247895680004816936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 8560145008904202862600) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13221568645) (lf 2056315) (lf 93468420816916) (lf 13221568645)) (node (lf 10551960982613777399822) (lf 107212987154460) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 7822230218754297856024) (lf 1663171) (lf 1663171)) (node (lf 6510321741) (lf 9298059835337991585850) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3457297) (lf 114360215797796) (lf 11476787339)) (node (lf 57728185999399) (lf 1135014320561684532) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 1008900880973791260) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6778560549) (lf 9298240000213807661152) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361882121) (lf 3440961) (lf 130854635290686) (lf 44531361882121)) (node (lf 1564815) (lf 131949851967555) (lf 1564815) (lf 1564815)) (node (lf 62128917192783) (lf 8855211861385427648542) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 16376389748) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677910035) (lf 3408241) (lf 1677910035) (lf 1677910035)) (node (lf 7986421811) (lf 7822320286348798918672) (lf 7986421811) (lf 7986421811)) (node (lf 974919) (lf 9298113868637915480104) (lf 974919) (lf 974919)) (node (lf 1974511) (lf 936836692819181580) (lf 1974511) (lf 1974511)))) (node (node (node (lf 10134610055) (lf 14020088513050675347548) (lf 11141382182) (lf 10134610055)) (node (lf 123705863905425) (lf 116559171977244) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167502018) (lf 8265060162915189489688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778319) (lf 9298239979323086733370) (lf 778319) (lf 778319))) (node (node (lf 81000834017446539126980612) (lf 3440925) (lf 7674674288259443916838) (lf 81000834017446539126980612)) (node (lf 128105521160359) (lf 1135014320964337722) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947140) (lf 954865381221548060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274535) (lf 1004407179904008204) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697043081) (lf 3244363) (lf 8781587032269226901566) (lf 114908697043081)) (node (lf 11611218065) (lf 774698303697944592) (lf 11611218065) (lf 11611218065)) (node (lf 123709085573325) (lf 9298059819944828796958) (lf 123709085573325) (lf 123709085573325)) (node (lf 130307900154029) (lf 8559955857719852957704) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330573011789929414664) (lf 3416479) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825639465) (lf 8855391997673941401616) (lf 3825639465) (lf 3825639465)) (node (lf 1630359) (lf 7600959372857044434988) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 7674674273965792755724) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1138821) (lf 16443547861) (lf 7674584203072756809742) (lf 1138821)) (node (lf 119309428007049) (lf 810737552788455440) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372998078618) (lf 1134990677302804504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 1135001672554086444) (lf 761931) (lf 761931))) (node (node (lf 110510650499207) (lf 3162371) (lf 15570567272) (lf 110510650499207)) (node (lf 88255274378863047984037892) (lf 1135014319085289502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 774706000279355420) (lf 57729259970569) (lf 57729259970569)) (node (lf 876647) (lf 8265069198701746569292) (lf 876647) (lf 876647))) (node (node (lf 43432789811215) (lf 3326247) (lf 129753781469226) (lf 43432789811215)) (node (lf 12550758539) (lf 112161125810252) (lf 12550758539) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 1080977167783411740) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282160193960214593576) (lf 14966620196) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 46730922074131) (lf 3359067) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339638579237) (lf 6641584550441164013584) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906966672) (lf 6641602578033813061672) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 69826438291535) (lf 97865662087176) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1409359877) (lf 2023609) (lf 8781587005880947834894) (lf 1409359877)) (node (lf 12550660251) (lf 900827138058944536) (lf 12550660251) (lf 12550660251)) (node (lf 12819316894) (lf 8264898033328603856920) (lf 12819316894) (lf 12819316894)) (node (lf 1827019) (lf 927840487741177908) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793297612932) (lf 3195149) (lf 1099008062188847212) (lf 7379454317793297612932)) (node (lf 1368103) (lf 107213659029544) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 927833887449874460) (lf 128107668906181) (lf 128107668906181)) (node (lf 1597603) (lf 954876379156611150) (lf 1597603) (lf 1597603))) (node (node (lf 10671480971) (lf 3359031) (lf 130854232637496) (lf 10671480971)) (node (lf 11611185293) (lf 116559172321364) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 7527028273677414498334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315742795) (lf 14966882372) (lf 7315742795) (lf 7315742795))) (node (node (lf 117110136283283) (lf 3178857) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 7600869285471334072336) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 9297996775047603634216) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992464) (lf 9003056017858387312648) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 11074183301) (lf 8389615675) (lf 114359142055956) (lf 11074183301)) (node (lf 105014166282395) (lf 94568939094044) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926090784102505085681668) (lf 810731504266543128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369941) (lf 9298077849736501100602) (lf 8389369941) (lf 8389369941))) (node (node (lf 7453250302387237781643) (lf 3178773) (lf 134151425392676) (lf 7453250302387237781643)) (node (lf 57727112224777) (lf 107214464335924) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 837768490630152220) (lf 13893214411) (lf 13893214411)) (node (lf 15638241445) (lf 1004392885984198664) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225023080250851336) (lf 3547567) (lf 130855037943876) (lf 1225023080250851336)) (node (lf 12819193999) (lf 684626310076760080) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418185) (lf 7527082316872943042590) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727060930661) (lf 1062965523690389572) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080563219) (lf 3506545) (lf 2080563219) (lf 2080563219)) (node (lf 4228276263) (lf 7600977371862391160848) (lf 4228276263) (lf 4228276263)) (node (lf 1777875) (lf 9298239969427482083368) (lf 1777875) (lf 1777875)) (node (lf 16175177937) (lf 6789140486433576091660) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 13356032135) (lf 1711436585663037532) (lf 1071947981517602854) (lf 13356032135)) (node (lf 123156108132496) (lf 131952334995484) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172895966150788) (lf 7822347312344609701912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827023) (lf 7822338331533634011208) (lf 1827023) (lf 1827023))) (node (node (lf 112711552835723) (lf 3359007) (lf 114360350015526) (lf 112711552835723)) (node (lf 15637749925) (lf 107214866989114) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323595) (lf 102263037575196) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577798375) (lf 87970460360718) (lf 16577798375) (lf 16577798375))) (node (node (lf 10805715081) (lf 3457357) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 918813493921284112) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 9298077834343338311710) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057627309) (lf 10738532360) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028832560971784) (lf 3539325) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416622761) (lf 9298167898639304491024) (lf 12416622761) (lf 12416622761)) (node (lf 6510288981) (lf 900814491930394668) (lf 6510288981) (lf 6510288981)) (node (lf 68727329415253) (lf 114358605185036) (lf 68727329415253) (lf 68727329415253))))) (node (node (node (node (lf 1138823) (lf 139104664461493) (lf 97866064740366) (lf 1138823)) (node (lf 7969822186296669536392) (lf 1008913528579162128) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 6641539518842936737816) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 837768495193604148) (lf 1007699) (lf 1007699))) (node (node (lf 84122371432581) (lf 3285391) (lf 936853186835775550) (lf 84122371432581)) (node (lf 95119098552453) (lf 107212987940894) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754491495030974873608) (lf 918821190502694940) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1925349) (lf 8855392030659290234956) (lf 1925349) (lf 1925349))) (node (node (lf 9961593097067841052682) (lf 3244331) (lf 8560118010396182773810) (lf 9961593097067841052682)) (node (lf 24741897609229) (lf 1008919579315667022) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1080980466318344220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108608430249) (lf 1004407181648838694) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29139004497941) (lf 3375457) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412517) (lf 7822176171160722800656) (lf 64324987412517) (lf 64324987412517)) (node (lf 679955) (lf 7600833269868454576168) (lf 679955) (lf 679955)) (node (lf 16175194347) (lf 104462731952136) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2483134469) (lf 2007225) (lf 855771900063236116) (lf 2483134469)) (node (lf 1279038238836817932) (lf 1008913529116033048) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 2621502) (lf 7379472332187444281368) (lf 2621502) (lf 2621502)) (node (lf 2056403) (lf 954862085505450036) (lf 2056403) (lf 2056403))) (node (node (lf 2885787659) (lf 3162383) (lf 8781397866791225835556) (lf 2885787659)) (node (lf 15503532199) (lf 94568939765804) (lf 15503532199) (lf 15503532199)) (node (lf 119311039013001) (lf 1134999473395925020) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852597349) (lf 9298239990318203011150) (lf 7852597349) (lf 7852597349))) (node (node (lf 113810124955783) (lf 3359035) (lf 8707746009480191049784) (lf 113810124955783)) (node (lf 1062944631225090188) (lf 1080987068958376032) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 9297915704756752678942) (lf 1712209) (lf 1712209)) (node (lf 7181262891) (lf 15571083368) (lf 7181262891) (lf 7181262891))) (node (node (lf 117110136283269) (lf 3342697) (lf 117110136283269) (lf 117110136283269)) (node (lf 828761849185206420) (lf 810727106220032016) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9002984002601856041108) (lf 900812292907139112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792527921232) (lf 6051198665889813790732) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 1105927) (lf 16980599027) (lf 747687708834709540) (lf 1105927)) (node (lf 8191075032088930599054) (lf 107214463729692) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 8264979098121896673304) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 927843786276061242) (lf 8389369885) (lf 8389369885))) (node (node (lf 42333143932939) (lf 3326229) (lf 8707800041680603316260) (lf 42333143932939)) (node (lf 10920940896786378424328) (lf 954865386523361338) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13893197963) (lf 954862082686615580) (lf 13893197963) (lf 13893197963)) (node (lf 16443547845) (lf 950363984107126792) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956877) (lf 3260741) (lf 130855843250256) (lf 9731956877)) (node (lf 16040583311) (lf 7526956208386795044880) (lf 16040583311) (lf 16040583311)) (node (lf 62127843418129) (lf 9297969747952281223198) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930605) (lf 7010393326728413020168) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671562903) (lf 3277173) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544570687510) (lf 9298077826646756917264) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1777815) (lf 8264952087519248678956) (lf 1777815) (lf 1777815)) (node (lf 1974505) (lf 6789149493632830849036) (lf 1974505) (lf 1974505)))) (node (node (node (lf 22541129293831) (lf 16980549869) (lf 1044932980823097394) (lf 22541129293831)) (node (lf 319523) (lf 10939777052) (lf 319523) (lf 319523)) (node (lf 6912860231) (lf 927825094578389016) (lf 6912860231) (lf 6912860231)) (node (lf 12986944728738600517712) (lf 7822347338732888768584) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835717) (lf 3490079) (lf 134151559610406) (lf 112711552835717)) (node (lf 12416524425) (lf 1008916280780783688) (lf 12416524425) (lf 12416524425)) (node (lf 130305886871693) (lf 1008916274136809500) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911047) (lf 14161182740) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (node (lf 63225878437907) (lf 1080943082922541072) (lf 63225878437907) (lf 63225878437907)) (node (lf 123709085556937) (lf 9298086841542593069086) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127393965) (lf 1071944681372106760) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520954929289) (lf 3441023) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 1134986279391297552) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 9298077842039919706156) (lf 6510288921) (lf 6510288921)) (node (lf 68727329169461) (lf 134149814779916) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 1204363) (lf 2023543) (lf 104463134605326) (lf 1204363)) (node (lf 2080612379) (lf 79173293203472) (lf 2080612379) (lf 2080612379)) (node (lf 516127) (lf 7822131139562495524888) (lf 516127) (lf 516127)) (node (lf 1007643) (lf 900818889976905780) (lf 1007643) (lf 1007643))) (node (node (lf 110512261111941) (lf 3350935) (lf 936856485370658884) (lf 110512261111941)) (node (lf 99517413499013) (lf 918841537642201128) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 1080950779503951900) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925351) (lf 9298167931624653324364) (lf 1925351) (lf 1925351))) (node (node (lf 9731956875) (lf 3375405) (lf 129754318340146) (lf 9731956875)) (node (lf 1351139264859291684) (lf 1008922875703066708) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 61028197523471) (lf 1135030259721961500) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108474212521) (lf 14161428530) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190509573) (lf 3490145) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864341) (lf 7379472327789397770256) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 9297933724652820332584) (lf 1728659) (lf 1728659)) (node (lf 16040943823) (lf 129751499767816) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 4630814725) (lf 1908921) (lf 1071944682177413140) (lf 4630814725)) (node (lf 1279072873654419468) (lf 89620399243288) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 565315) (lf 8264916047727113371672) (lf 565315) (lf 565315)) (node (lf 2056347) (lf 9298239976024551850036) (lf 2056347) (lf 2056347))) (node (node (lf 10403029131) (lf 3326223) (lf 7674674287159932289060) (lf 10403029131)) (node (lf 31338833174565) (lf 954870335466537012) (lf 31338833174565) (lf 31338833174565)) (node (lf 7969930299079227113608) (lf 900814488306286620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693637) (lf 1008922873220038740) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 3522875) (lf 107764890763326) (lf 1187857)) (node (lf 1958059) (lf 123158389571680) (lf 1958059) (lf 1958059)) (node (lf 44535523155985) (lf 7527046288075924013086) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906726059) (lf 15839518828) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230218758660702340) (lf 3162479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 9297996761853464100880) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974937) (lf 918826691416653864) (lf 974937) (lf 974937)) (node (lf 16175194345) (lf 747685508469276684) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 9597689991) (lf 16846250171) (lf 1044925284241702948) (lf 9597689991)) (node (lf 8191210140077751713934) (lf 109964249595932) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 7822320290746845429784) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832804045) (lf 954865384040333370) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3490073) (lf 8781713118765142343716) (lf 42334217707533)) (node (lf 12416524455) (lf 1080966176089964602) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162629) (lf 98964502642716) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 950360685840629772) (lf 1892455) (lf 1892455))) (node (node (lf 114908697059465) (lf 3424585) (lf 134155988795496) (lf 114908697059465)) (node (lf 1974445) (lf 9297843639466133225488) (lf 1974445) (lf 1974445)) (node (lf 62128917192721) (lf 8855274911780210950174) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016382146554406048989228) (lf 7010402333927667777544) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 711652314142883974) (lf 3187075) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825639449) (lf 8855364976076177129488) (lf 3825639449) (lf 3825639449)) (node (lf 1827015) (lf 8264979109117012951084) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 97865930522636) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 40133852274697) (lf 14093884496544902398014) (lf 855785095008075832) (lf 40133852274697)) (node (lf 1368227) (lf 878300893987373086) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 954846692342661144) (lf 13490512007) (lf 13490512007)) (node (lf 15101305041) (lf 8855392028460266979400) (lf 15101305041) (lf 15101305041))) (node (node (lf 918828891648401546) (lf 3227941) (lf 8707908129171172032550) (lf 918828891648401546)) (node (lf 8560118005452542083208) (lf 109959619084355) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960662733) (lf 927853678659469340) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908841) (lf 1728672) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 133602810945683) (lf 6641539514444890226704) (lf 133602810945683) (lf 133602810945683)) (node (lf 132505178579089) (lf 9298113863140357341214) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298240007368015970476) (lf 7231862342004387381256) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101715631349909) (lf 138551552344099) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124557991190806554) (lf 810731499300290584) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777877) (lf 8265096202707324796972) (lf 1777877) (lf 1777877)) (node (lf 13724936101521842143284) (lf 828750301896310798) (lf 13724936101521842143284) (lf 13724936101521842143284)))))) (node (node (node (node (node (lf 90119) (lf 16980549861) (lf 1062937482520002574) (lf 90119)) (node (lf 101715631349897) (lf 107212047613968) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109995) (lf 954846689523630104) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 1008900882987483180) (lf 1777865) (lf 1777865))) (node (node (lf 79791760605864921497911300) (lf 2072801) (lf 12751994942) (lf 79791760605864921497911300)) (node (lf 55528894341157) (lf 1008913529518686238) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1080947481909264408) (lf 1646665) (lf 1646665)) (node (lf 8302034753247350751392) (lf 1080973870188331080) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 43431850270731) (lf 3211559) (lf 107763548586026) (lf 43431850270731)) (node (lf 12550774955) (lf 1008918479804039244) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 112158642372636) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 1004393987374891044) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (node (lf 8929061900174174208146) (lf 9297870661063897497616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8855446076609906966728) (lf 9298239963929923944478) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 69826572574823) (lf 8707610875103090622472) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 7158066364012550996100) (lf 2023669) (lf 130851414065166) (lf 7158066364012550996100)) (node (lf 3959676955) (lf 734173610880778264) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 6346436649659320827928) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 7822347327737772490804) (lf 2056413) (lf 2056413))) (node (node (lf 6198790635083801870468) (lf 3293449) (lf 1062963872007028816) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 1135014319756378152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119311039013061) (lf 837761893560287260) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925315) (lf 8265096221399022469198) (lf 1925315) (lf 1925315))) (node (node (lf 10671497359) (lf 3309875) (lf 114361557975096) (lf 10671497359)) (node (lf 15906218155) (lf 1135023665269669972) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644899552838074382) (lf 6346436652957855711262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855486620552901755048) (lf 1044936275599810616) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 83418980840616371656237060) (lf 3228003) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025331) (lf 774698309201002512) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 9297969753449839362088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 8560226073697495678984) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 10000375941) (lf 8523849851) (lf 97866467393556) (lf 10000375941)) (node (lf 10551960982613777367054) (lf 92369915805724) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 8264952076524132401176) (lf 1613893) (lf 1613893)) (node (lf 8389402717) (lf 900822188511789114) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624270987) (lf 3490065) (lf 127554355527716) (lf 13624270987)) (node (lf 57727112241161) (lf 98964502642723) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1080958476085461020) (lf 1663051) (lf 1663051)) (node (lf 15906709733) (lf 1080987064327864416) (lf 15906709733) (lf 15906709733))) (node (node (lf 1224988445433233416) (lf 3473729) (lf 114362363281476) (lf 1224988445433233416)) (node (lf 1958079) (lf 131954482593904) (lf 1958079) (lf 1958079)) (node (lf 53331750412305) (lf 9297933719155262193694) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224444023324234301610) (lf 1044951124778221630) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080579607) (lf 3441009) (lf 2080579607) (lf 2080579607)) (node (lf 4228325415) (lf 8855337954478412857360) (lf 4228325415) (lf 4228325415)) (node (lf 581655) (lf 954855488435683368) (lf 581655) (lf 581655)) (node (lf 16175177961) (lf 1044923083876270092) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 11208351879) (lf 1711436586065756268) (lf 936839992696242214) (lf 11208351879)) (node (lf 88521290481808) (lf 116561319460892) (lf 88521290481808) (lf 88521290481808)) (node (lf 7822338331541218279556) (lf 8855355973274968883224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1040479) (lf 1080966173606936634) (lf 1040479) (lf 1040479))) (node (node (lf 81000834017453136196747268) (lf 3473693) (lf 8560118003799113007142) (lf 81000834017453136196747268)) (node (lf 128104447402121) (lf 102263037575203) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344237589254090412032012) (lf 1008908577555300380) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927719) (lf 950367282910494732) (lf 7449927719) (lf 7449927719))) (node (node (lf 10805715085) (lf 3342667) (lf 8707800059272789360708) (lf 10805715085)) (node (lf 16174653585) (lf 810727101253779472) (lf 16174653585) (lf 16174653585)) (node (lf 132505178595533) (lf 900806795349000222) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057823949) (lf 738678308946083848) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330573028832560988180) (lf 3441021) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 9298113855443775946768) (lf 3825639449) (lf 3825639449)) (node (lf 2023575) (lf 7822320301741961707564) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 8707691942095406694412) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1204357) (lf 16443547829) (lf 91268994875406) (lf 1204357)) (node (lf 6789122479188201341064) (lf 878300893047848976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998013082) (lf 83571339657240) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 8264979113515059462196) (lf 1007709) (lf 1007709))) (node (node (lf 92919001325703) (lf 3195139) (lf 15839002732) (lf 92919001325703)) (node (lf 88255274414891845003001860) (lf 86869874597918) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874249) (lf 810734797835190300) (lf 57729796874249) (lf 57729796874249)) (node (lf 942183) (lf 8855365009061525962828) (lf 942183) (lf 942183))) (node (node (lf 43432789794823) (lf 3424553) (lf 130853293113386) (lf 43432789794823)) (node (lf 15772115115) (lf 112163273293900) (lf 15772115115) (lf 15772115115)) (node (lf 8707800064226900869260) (lf 1135020364117164060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145191) (lf 1044957720103157796) (lf 16175145191) (lf 16175145191))) (node (node (lf 29139004465171) (lf 3391835) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579221) (lf 6862945479326081286160) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906933904) (lf 6862963506918730334248) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13503584177088541573222) (lf 101164197019656) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 2483101701) (lf 16577798329) (lf 747685509006147604) (lf 2483101701)) (node (lf 12550627475) (lf 918841536568459288) (lf 12550627475) (lf 12550627475)) (node (lf 21475344440) (lf 8855193843688383250456) (lf 21475344440) (lf 21475344440)) (node (lf 2056415) (lf 8265096207105371308084) (lf 2056415) (lf 2056415))) (node (node (lf 7379454317793767399558) (lf 3244301) (lf 91270471270436) (lf 7379454317793767399558)) (node (lf 6912548903) (lf 927848737165393964) (lf 6912548903) (lf 6912548903)) (node (lf 119310502109321) (lf 954855485616750620) (lf 119310502109321) (lf 119310502109321)) (node (lf 8929278100447367282850) (lf 8855446074954330406990) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955787) (lf 3424567) (lf 134152767569976) (lf 113810124955787)) (node (lf 15906218149) (lf 116556688949315) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125297806) (lf 7822176178857304195102) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742763) (lf 14161674320) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516071190661) (lf 3211625) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 8264952072126085890064) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 837761898123837480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662171752) (lf 78074720927756) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 13221666949) (lf 8523833459) (lf 127553281785876) (lf 13221666949)) (node (lf 88521357582479) (lf 94562496643100) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 7527109335172172431384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820701) (lf 918836587021303866) (lf 6241820701) (lf 6241820701))) (node (node (lf 1155085) (lf 3227925) (lf 8560145024297365651492) (lf 1155085)) (node (lf 57728185999369) (lf 900827140340645946) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 900818886352863260) (lf 15772262603) (lf 15772262603)) (node (lf 16443613413) (lf 1004393985495842824) (lf 16443613413) (lf 16443613413))) (node (node (lf 1225023080250834952) (lf 3178821) (lf 134153572876356) (lf 1225023080250834952)) (node (lf 16040583339) (lf 5829855753602429288464) (lf 16040583339) (lf 16040583339)) (node (lf 44535388905489) (lf 7822230222052832739358) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722662989) (lf 1062965524495695952) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 253975) (lf 3539313) (lf 253975) (lf 253975)) (node (lf 3422871575) (lf 7822338300747308433424) (lf 3422871575) (lf 3422871575)) (node (lf 1827033) (lf 1080956278002286632) (lf 1827033) (lf 1827033)) (node (lf 1974509) (lf 90169349013516) (lf 1974509) (lf 1974509)))) (node (node (node (lf 7305658333200028598407) (lf 16980599029) (lf 11409817642) (lf 7305658333200028598407)) (node (lf 1008894837821472912) (lf 131954482479132) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630279) (lf 8265069170114444247064) (lf 1630279) (lf 1630279)) (node (lf 1826975) (lf 8265060189303468556360) (lf 1826975) (lf 1826975))) (node (node (lf 95117487743109) (lf 3408159) (lf 127554489745446) (lf 95117487743109)) (node (lf 101716168319113) (lf 918844288233209928) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 918844280247222300) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257863) (lf 122606285078542) (lf 15638257863) (lf 15638257863))) (node (node (lf 14026940553) (lf 3490125) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 927820693310242832) (lf 3959857203) (lf 3959857203)) (node (lf 114912858284177) (lf 918821193858514974) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104127590605) (lf 882793497022201864) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88520954929301) (lf 3359103) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622745) (lf 1008885489824694288) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 7600977387255553949740) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415221) (lf 127552744914956) (lf 68727329415221) (lf 68727329415221))))) (node (node (node (node (lf 1204359) (lf 139104664330421) (lf 101164599672846) (lf 1204359)) (node (lf 7969822190145161576584) (lf 1080971122617221136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516155) (lf 6862900447727854010392) (lf 516155) (lf 516155)) (node (lf 679963) (lf 7527172400960118521908) (lf 679963) (lf 679963))) (node (node (lf 110510650499205) (lf 3293443) (lf 1044939577892864062) (lf 110510650499205)) (node (lf 125905692598437) (lf 774711505823563816) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877768) (lf 927828389891653660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990885) (lf 9298113888429124780108) (lf 1990885) (lf 1990885))) (node (node (lf 9961593097067841052678) (lf 3260715) (lf 107764085456946) (lf 9961593097067841052678)) (node (lf 59926403964965) (lf 1135020368882270286) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1135023662652096540) (lf 1695823) (lf 1695823)) (node (lf 16175145189) (lf 1044957720237375526) (lf 16175145189) (lf 16175145189))) (node (node (lf 46731190542357) (lf 3408225) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412501) (lf 9297915697060171284496) (lf 64324987412501) (lf 64324987412501)) (node (lf 1745107) (lf 7822194198753371848744) (lf 1745107) (lf 1745107)) (node (lf 132507192058063) (lf 107761266884616) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 4630618117) (lf 16443580633) (lf 882793497827508244) (lf 4630618117)) (node (lf 10478164980977407000588) (lf 1080971123154092056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 21475344440) (lf 7527046284777389129752) (lf 21475344440) (lf 21475344440)) (node (lf 1728667) (lf 8855446060660679245876) (lf 1728667) (lf 1728667))) (node (node (lf 2885804043) (lf 3211535) (lf 93469494558756) (lf 2885804043)) (node (lf 15503515783) (lf 107213927465004) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035209) (lf 92367432777756) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258181) (lf 1135020364251758670) (lf 7047258181) (lf 7047258181))) (node (node (lf 13892706439) (lf 3391803) (lf 8560226100085774745656) (lf 13892706439)) (node (lf 1400999) (lf 1135030262339436640) (lf 1400999) (lf 1400999)) (node (lf 44535523156041) (lf 756691607272882206) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960235) (lf 15838576723) (lf 16040960235) (lf 16040960235))) (node (node (lf 810731505810817156) (lf 3178861) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 7822257235954015617040) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 7822338313941447966760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 81373255860236) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1006706695) (lf 16980599019) (lf 828752502127525924) (lf 1006706695)) (node (lf 8191210140627843104918) (lf 102265520603164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 8855274908481676066840) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305045) (lf 8265096210403906191418) (lf 15101305045) (lf 15101305045))) (node (node (lf 15944059559941) (lf 3375385) (lf 8781587017975575740452) (lf 15944059559941)) (node (lf 11342766245) (lf 954870335869190202) (lf 11342766245) (lf 11342766245)) (node (lf 8634004080183119200394) (lf 1008905279020367900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547813) (lf 1004407179635572744) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059469) (lf 3293509) (lf 134154378182736) (lf 114908697059469)) (node (lf 1071961176328683662) (lf 7822104113566684741648) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192777) (lf 810734802801426462) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722466349) (lf 7231754255613330292744) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268893319) (lf 3309941) (lf 10268893319) (lf 10268893319)) (node (lf 11437512784544570589206) (lf 918813497277120528) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1728711) (lf 9297969755648862617644) (lf 1728711) (lf 1728711)) (node (lf 16175145169) (lf 91268860657676) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 40134925950983) (lf 16980484317) (lf 1062947379332612146) (lf 40134925950983)) (node (lf 352291) (lf 13087260700) (lf 352291) (lf 352291)) (node (lf 6912794631) (lf 8265096191712208519192) (lf 6912794631) (lf 6912794631)) (node (lf 1585320401457348696) (lf 8265069196502723313736) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 774698310208405636) (lf 3522847) (lf 8560226090190170095654) (lf 774698310208405636)) (node (lf 15637881001) (lf 1135017070347386952) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 1080973869248479260) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781927) (lf 14966489108) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3244369) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 1134986279256293392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132505178579145) (lf 927828393113272350) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167116) (lf 1098966279136378888) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715631349911) (lf 3473791) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576115755) (lf 711652306021744664) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 918828890439909420) (lf 5973286937) (lf 5973286937)) (node (lf 13724936101522781798452) (lf 7674701295563557027852) (lf 13724936101522781798452) (lf 13724936101522781798452))))) (node (node (node (node (lf 1335435) (lf 8523800679) (lf 107761669537806) (lf 1335435)) (node (lf 1946378259) (lf 89619862372368) (lf 1946378259) (lf 1946378259)) (node (lf 1040447) (lf 8264852997332330070040) (lf 1040447) (lf 1040447)) (node (lf 104576584825608356753915930) (lf 7600977391653600460852) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001391241) (lf 3547567) (lf 1044942876427747396) (lf 92919001391241)) (node (lf 125906229502117) (lf 954870334661230632) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 1134993975837704220) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990887) (lf 1008918475173527628) (lf 1990887) (lf 1990887))) (node (node (lf 113809185431691) (lf 3391789) (lf 130853829984306) (lf 113809185431691)) (node (lf 1351139264859291660) (lf 1008922871206674499) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 100949364644900102929465414) (lf 123153758814236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175145161) (lf 14966734898) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 7527046280379342618640) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 774711503340535848) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 130851011411976) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 9463472261) (lf 1777849) (lf 90169885884436) (lf 9463472261)) (node (lf 1302559) (lf 83571339976728) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 8855211858086892765208) (lf 614467) (lf 614467)) (node (lf 9224371956932425629850) (lf 1080962875072053300) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476770955) (lf 3375377) (lf 8560118002699601379364) (lf 11476770955)) (node (lf 22542605918217) (lf 1135006070465789987) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 918828887084204060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693605) (lf 9298239993616737894484) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3350935) (lf 114361960628286) (lf 9346855575561)) (node (lf 1564839) (lf 1135039060579942512) (lf 1564839) (lf 1564839)) (node (lf 53331750412361) (lf 7600833264370896437278) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846282987) (lf 15973638254) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087049461892) (lf 3285391) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296204436) (lf 837748703984304144) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 729111) (lf 9298086847040151207976) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 828750301762093068) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 10134560903) (lf 1135045111048913082) (lf 1062939682751217700) (lf 10134560903)) (node (lf 88521357598865) (lf 112163272884252) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377247941) (lf 9298059816646293913624) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353237) (lf 8855446063959214129210) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217805837) (lf 3522841) (lf 93469628776486) (lf 42334217805837)) (node (lf 11342766217) (lf 1080971125435793466) (lf 11342766217) (lf 11342766217)) (node (lf 44535388872717) (lf 900822184887795740) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944167) (lf 14161117196) (lf 7449944167) (lf 7449944167))) (node (node (lf 10805715087) (lf 3457353) (lf 130857722298476) (lf 10805715087)) (node (lf 1384593) (lf 684626316653428752) (lf 1384593) (lf 1384593)) (node (lf 101553310987325458780586000) (lf 9297996769550045495326) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057873101) (lf 720657313366704136) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 466985) (lf 9298086833846011674640) (lf 466985) (lf 466985)) (node (lf 2023647) (lf 9297996777246626889772) (lf 2023647) (lf 2023647)) (node (lf 16577896691) (lf 101164465455116) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 40134926016521) (lf 14093884496544365527102) (lf 936849888300892216) (lf 40134926016521)) (node (lf 1400995) (lf 900827138461597726) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 8855446045267516456984) (lf 15503843527) (lf 15503843527)) (node (lf 15101304993) (lf 9298113886230101524552) (lf 15101304993) (lf 15101304993))) (node (node (lf 918828891447050372) (lf 3260709) (lf 8781695105466144456742) (lf 918828891447050372)) (node (lf 1400875) (lf 109964250038344) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 954875276826345500) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454227529) (lf 1826976) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12013707411) (lf 3424597) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 6862900443329807499280) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353737) (lf 954849990877544478) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298226494919463764140) (lf 8560027915313891016712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119307817394325) (lf 13087260707) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276715) (lf 837753097467166744) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 9298113870836938735660) (lf 14564368537) (lf 14564368537)) (node (lf 16980549875) (lf 10738581518) (lf 16980549875) (lf 16980549875)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16980549845) (lf 1071944681774759950) (lf 77978150488493595035746308)) (node (lf 119307817394313) (lf 878288798419763216) (lf 119307817394313) (lf 119307817394313)) (node (lf 855786745484361882) (lf 1008889885857382424) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 9298239971626505338924) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760605869319544422404) (lf 1974497) (lf 13154648132) (lf 79791760605869319544422404)) (node (lf 88253503491431971867082756) (lf 1080971123556745246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874309) (lf 1134990677437808664) (lf 57729796874309) (lf 57729796874309)) (node (lf 843877) (lf 1135017065716875336) (lf 843877) (lf 843877))) (node (node (lf 17043571204103) (lf 3227943) (lf 114360618450986) (lf 17043571204103)) (node (lf 11611234443) (lf 1080976073842098252) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 954876376337989660) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282128667113555558440) (lf 1004403882979688484) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944596496403) (lf 3424599) (lf 15944596496403) (lf 15944596496403)) (node (lf 1089973376418857106) (lf 711647914417700880) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8265082710607389065360) (lf 1080950780444147742) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856897103) (lf 8781397851398063046664) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 1089541) (lf 16577896681) (lf 134149948997646) (lf 1089541)) (node (lf 10671579283) (lf 878288798956634136) (lf 10671579283) (lf 10671579283)) (node (lf 8523341855) (lf 7527028270378879615000) (lf 8523341855) (lf 8523341855)) (node (lf 1810587) (lf 8265069185507607035956) (lf 1810587) (lf 1810587))) (node (node (lf 7379382255801213173892) (lf 3326217) (lf 1062977066146562152) (lf 7379382255801213173892)) (node (lf 8412526037914533249156) (lf 92367432777763) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035269) (lf 900812289282998300) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925283) (lf 8855392031758801862734) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3375413) (lf 127555697705016) (lf 113810124972175)) (node (lf 95119232770189) (lf 1135023667417153620) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 6862945487022662680606) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925227) (lf 14161526846) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190675) (lf 3309923) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 6862999522521609830416) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 810740300359565352) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 8707908112678497615880) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074117765) (lf 8389615731) (lf 101165002326036) (lf 11074117765)) (node (lf 88521357615255) (lf 107213658325020) (lf 88521357615255) (lf 88521357615255)) (node (lf 46734412161093) (lf 8855247886883911794712) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321693) (lf 7822338323837052616762) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476885643) (lf 3522833) (lf 129753378816036) (lf 11476885643)) (node (lf 31338833158153) (lf 98966986276916) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 1135001672419213340) (lf 5302231115) (lf 5302231115)) (node (lf 16443580645) (lf 1135030259856408672) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389073414974177288) (lf 3506497) (lf 127556503011396) (lf 10035389073414974177288)) (node (lf 1958031) (lf 138549404876924) (lf 1958031) (lf 1958031)) (node (lf 62127843434513) (lf 774706005782396958) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941613) (lf 1044957721847988286) (lf 1941613) (lf 1941613))) (node (node (lf 1677910023) (lf 3457393) (lf 1677910023) (lf 1677910023)) (node (lf 4228325399) (lf 9298059812248247402512) (lf 4228325399) (lf 4228325399)) (node (lf 974871) (lf 9298167911833444024360) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 1062937482385784844) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13355835527) (lf 1711436586065756252) (lf 1044926383753330726) (lf 13355835527)) (node (lf 1008894837821472912) (lf 123156241842204) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 9298077831044803428376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778271) (lf 1135009369135480890) (lf 778271) (lf 778271))) (node (node (lf 95117487743115) (lf 3490077) (lf 104464745218086) (lf 95117487743115)) (node (lf 12416524453) (lf 102265521160250) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 1080966172666970140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6912794663) (lf 950373879980359692) (lf 6912794663) (lf 6912794663))) (node (node (lf 114909770817677) (lf 3375437) (lf 9003074065242245660740) (lf 114909770817677)) (node (lf 16174620817) (lf 837748699420655632) (lf 16174620817) (lf 16174620817)) (node (lf 114912858316945) (lf 7822338308443889827870) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104396091597) (lf 747685508200841224) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 84628054252196339615170568) (lf 3473789) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825541145) (lf 954842294296150032) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002143725928598) (lf 8855337969871575646252) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9224480056519836713138) (lf 104463000387596) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1335429) (lf 16443416757) (lf 7674593210272011567118) (lf 1335429)) (node (lf 7969714099905612644488) (lf 878304191582781456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126002723126591642) (lf 6198817661073102192664) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761883) (lf 8855274923874838855732) (lf 761883) (lf 761883))) (node (node (lf 110511187370119) (lf 3227907) (lf 15973220462) (lf 110511187370119)) (node (lf 88255274414894044026257412) (lf 89620801896478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485877828) (lf 837756396002066460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 106994141370981130044981282) (lf 927853681880711244) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961376916589078724614) (lf 3162411) (lf 134151828045866) (lf 9961376916589078724614)) (node (lf 8633913990596238000266) (lf 954876381639639118) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132620) (lf 113258154016796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257865) (lf 14161330214) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509587) (lf 3490139) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864371) (lf 7527028265980833103888) (lf 64325255864371) (lf 64325255864371)) (node (lf 8855446076609772716176) (lf 7379472340983537303592) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13503521126143666995278) (lf 7674674271766769500168) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 4630585349) (lf 2007273) (lf 828750302298963988) (lf 4630585349)) (node (lf 12550627467) (lf 927848735823216664) (lf 12550627467) (lf 12550627467)) (node (lf 21475344440) (lf 9297915701458217795608) (lf 21475344440) (lf 21475344440)) (node (lf 1826971) (lf 8855392017465150701620) (lf 1826971) (lf 1826971))) (node (node (lf 7379454317793767399556) (lf 3293453) (lf 7674593222366639472676) (lf 7379454317793767399556)) (node (lf 10847144904496058220550) (lf 1135001675037114412) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 1008898681950502940) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876069) (lf 9298167932724164952142) (lf 1876069) (lf 1876069))) (node (node (lf 13892706443) (lf 3506487) (lf 7674701319752812838968) (lf 13892706443)) (node (lf 15906218125) (lf 116561319805012) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092566125265038) (lf 8264898036627138740254) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449960523) (lf 14966980688) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108257235077) (lf 3228009) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 8855247882485865283600) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 7822320299542938452008) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792662171728) (lf 7010402336126691033100) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 13221798021) (lf 8523833451) (lf 129752305074196) (lf 13221798021)) (node (lf 105014166282391) (lf 107213926793244) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681115941660810297348) (lf 7600896311467144855576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389369933) (lf 7822347331036307374138) (lf 8389369933) (lf 8389369933))) (node (node (lf 15944059559947) (lf 3277077) (lf 7674728330355460833316) (lf 15944059559947)) (node (lf 10920724715757726105608) (lf 918841538850160698) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13758980235) (lf 918833285130780700) (lf 13758980235) (lf 13758980235)) (node (lf 15906676933) (lf 14161084424) (lf 15906676933) (lf 15906676933))) (node (node (lf 79724190736521) (lf 3195205) (lf 127557308317776) (lf 79724190736521)) (node (lf 16040419471) (lf 6346364587667236257808) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192781) (lf 8264952079822667284510) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722662957) (lf 720652915320127496) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 188423) (lf 3178869) (lf 188423) (lf 188423)) (node (lf 11437260579666500304918) (lf 8265060158517142978576) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1777863) (lf 1134999473530830888) (lf 1777863) (lf 1777863)) (node (lf 16175177937) (lf 7231862344203410636812) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1122313) (lf 16980599021) (lf 1062942981286101034) (lf 1122313)) (node (lf 123156108083344) (lf 138549404860444) (lf 123156108083344) (lf 123156108083344)) (node (lf 5302198343) (lf 8855364980474223640600) (lf 5302198343) (lf 5302198343)) (node (lf 1843297) (lf 8855355999663247949896) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787525) (lf 3440927) (lf 129753513033766) (lf 112709673787525)) (node (lf 128105521160357) (lf 927851487487967304) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 927851479636181020) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257831) (lf 14161133582) (lf 15638257831) (lf 15638257831))) (node (node (lf 14027071633) (lf 3359055) (lf 14027071633) (lf 14027071633)) (node (lf 3959840787) (lf 954842291477118992) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573265) (lf 7822347315643144585246) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104127590573) (lf 1044923083607834632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84122774184073) (lf 3383707) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 9298239956233342550032) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 7822338316140471222316) (lf 5973385241) (lf 5973385241)) (node (lf 68727329300565) (lf 129751768203276) (lf 68727329300565) (lf 68727329300565))))) (node (node (node (node (lf 1335431) (lf 134705544077493) (lf 7674674275065304383502) (lf 1335431)) (node (lf 7969822190145161560200) (lf 1134996725959720976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 7379409281792660979736) (lf 4228341791) (lf 4228341791)) (node (lf 1007691) (lf 7600959377255090946100) (lf 1007691) (lf 1007691))) (node (node (lf 92919001325701) (lf 3318163) (lf 1062953976402378814) (lf 92919001325701)) (node (lf 99517145063557) (lf 810740302842593320) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485861384) (lf 954849988058529820) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 954875279644983372) (lf 1876163) (lf 1876163))) (node (node (lf 9961593097067773902854) (lf 3309867) (lf 114361155321906) (lf 9961593097067773902854)) (node (lf 59926403964941) (lf 113262784921678) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523106831) (lf 116556688949276) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638241481) (lf 14161362986) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 756683910691487760) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 8264916056523206393896) (lf 1728707) (lf 1728707)) (node (lf 16175194343) (lf 114358336749576) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 2483200005) (lf 16443580601) (lf 936836693356052500) (lf 2483200005)) (node (lf 1279072873654468628) (lf 1135014318682636312) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 2621496) (lf 7600833261072361553944) (lf 2621496) (lf 2621496)) (node (lf 2056395) (lf 9298167918430513791028) (lf 2056395) (lf 2056395))) (node (node (lf 5033287691) (lf 3244303) (lf 97867541135396) (lf 5033287691)) (node (lf 1035920284480454790) (lf 927848737702264884) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906121) (lf 810742494416699420) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047258149) (lf 8855446078252865290324) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892837519) (lf 3440955) (lf 8707800052675719594040) (lf 13892837519)) (node (lf 1564843) (lf 1135030264486920288) (lf 1564843) (lf 1564843)) (node (lf 53331750412365) (lf 6641602572536254922782) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846266603) (lf 15839420524) (lf 16846266603) (lf 16846266603))) (node (node (lf 954846693886673028) (lf 3244397) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098979476296319124) (lf 8264979093723850162192) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 729171) (lf 8265060171711282511912) (lf 729171) (lf 729171)) (node (lf 132507192107217) (lf 7231790286609372577804) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 2617319431) (lf 16980598971) (lf 11007164452) (lf 2617319431)) (node (lf 8191210140627843104910) (lf 107214866432028) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 9297996766251510611992) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305037) (lf 8855392020763685584954) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957921293) (lf 3408153) (lf 8707908128071660404772) (lf 24740957921293)) (node (lf 101716168335525) (lf 1008908582051905594) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 1080962874132037660) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 1044957718224109576) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417992841) (lf 3342661) (lf 129757942218856) (lf 88520417992841)) (node (lf 1417385) (lf 8264825971336519286800) (lf 1417385) (lf 1417385)) (node (lf 53331750363153) (lf 7822257243650597011486) (lf 53331750363153) (lf 53331750363153)) (node (lf 68726792233005) (lf 720654014831771656) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 7822347307946563190800) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 810742499382820908) (lf 2023635) (lf 2023635)) (node (lf 1974481) (lf 7674593209172499939340) (lf 1974481) (lf 1974481)))) (node (node (node (lf 13745036271621) (lf 1139548161054703836) (lf 1071954578587369522) (lf 13745036271621)) (node (lf 417827) (lf 878294296917508126) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 8855392002071987912728) (lf 13893181639) (lf 13893181639)) (node (lf 1585320401457348688) (lf 8855365006862502707272) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 918813498284261508) (lf 3178789) (lf 8707800042780114944038) (lf 918813498284261508)) (node (lf 15637749897) (lf 109959619084323) (lf 15637749897) (lf 15637749897)) (node (lf 130306155323589) (lf 1135017065582231580) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 116010826072120) (lf 15503777959) (lf 15503777959))) (node (node (lf 82814444134824463330082835) (lf 3342673) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816485367955) (lf 79173293146128) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912724066449) (lf 8265096195010743402526) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298240007368016167084) (lf 90169080578056) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715094462601) (lf 3506559) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751532957909018) (lf 756688302966538264) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272277) (lf 9298086849239174463532) (lf 15101272277) (lf 15101272277)) (node (lf 13724904574675183108148) (lf 81373390077966) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1597579) (lf 1040503) (lf 114358739402766) (lf 1597579)) (node (lf 1946378251) (lf 79173293465616) (lf 1946378251) (lf 1946378251)) (node (lf 8523341855) (lf 8855148807692109463576) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 7822338320538517733428) (lf 1827037) (lf 1827037))) (node (node (lf 110511187435657) (lf 3178761) (lf 1062957274937262148) (lf 110511187435657)) (node (lf 125906229436549) (lf 1134999473395925027) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035271) (lf 86869874556956) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892547) (lf 9298239989218691383372) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 3457325) (lf 134152364916786) (lf 87420906365063)) (node (lf 1351139264859242508) (lf 1008922877850550356) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 100948774286038799349235726) (lf 1135039055815114780) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145129) (lf 14161477688) (lf 16175145129) (lf 16175145129))) (node (node (lf 83418980732527781374738436) (lf 3539297) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716797751741530132) (lf 7600833256674315042832) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 64327403610133) (lf 7822230227550390878248) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796814) (lf 134149546344456) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 10000343173) (lf 15638143161) (lf 7231862348601457147924) (lf 10000343173)) (node (lf 10551960965571011592206) (lf 107212585287704) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 9297933715856727310360) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 1135006070600597556) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3408145) (lf 104464611000356) (lf 13624254603)) (node (lf 57727112241189) (lf 1135006073083625524) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 927836086473162780) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564549) (lf 1080980467258097748) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898509) (lf 3375425) (lf 127556100358206) (lf 44531361898509)) (node (lf 1368207) (lf 131949851967523) (lf 1368207) (lf 1368207)) (node (lf 62127843434569) (lf 7822194193255813709854) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943819) (lf 15973736558) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087250813060) (lf 3342703) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228325427) (lf 7527172381168909221904) (lf 4228325427) (lf 4228325427)) (node (lf 679959) (lf 927833890671411240) (lf 679959) (lf 679959)) (node (lf 16175194345) (lf 10738565132) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 11208302727) (lf 2072701) (lf 1071946882005975076) (lf 11208302727)) (node (lf 123705863954585) (lf 113260637044764) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289221) (lf 900803496814116888) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353229) (lf 9298167921729048674362) (lf 16980353229) (lf 16980353229))) (node (node (lf 80999653353768227677749252) (lf 3375389) (lf 97867675353126) (lf 80999653353768227677749252)) (node (lf 15637749927) (lf 1135009369000722467) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162573) (lf 918836583665713180) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986815079) (lf 14966423564) (lf 7986815079) (lf 7986815079))) (node (node (lf 14026940559) (lf 3490121) (lf 134156257230956) (lf 14026940559)) (node (lf 1974441) (lf 711647907975233552) (lf 1974441) (lf 1974441)) (node (lf 101553901283135817486237712) (lf 837756400565698590) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104127639757) (lf 81372987424776) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31337759285257) (lf 3375485) (lf 31337759285257) (lf 31337759285257)) (node (lf 466969) (lf 927820696531877904) (lf 466969) (lf 466969)) (node (lf 1826967) (lf 837764097147093036) (lf 1826967) (lf 1826967)) (node (lf 16846332147) (lf 7010591487311040937996) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 40134926082057) (lf 14093884494345342271550) (lf 1044936279357980728) (lf 40134926082057)) (node (lf 1466531) (lf 918841536971112478) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 9298167903037351002136) (lf 13893165191) (lf 13893165191)) (node (lf 15101272273) (lf 954873080621727816) (lf 15101272273) (lf 15101272273))) (node (node (lf 918828891648401540) (lf 3309861) (lf 97867943788586) (lf 918828891648401540)) (node (lf 10994520700901422022666) (lf 927853686511222860) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323533) (lf 1008918473160097820) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129453998121) (lf 116011631378500) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013723795) (lf 3490133) (lf 12013723795) (lf 12013723795)) (node (lf 837768498751226002) (lf 7822131135164449013776) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085524113) (lf 8855446048566051340318) (lf 123709085524113) (lf 123709085524113)) (node (lf 9298240007367613317292) (lf 8781388844198808289288) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 101715094446217) (lf 878285499884830736) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276699) (lf 900803493189877784) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 954857687458938924) (lf 15101272265) (lf 15101272265)) (node (lf 16443662549) (lf 882793497424855054) (lf 16443662549) (lf 16443662549)))))))
set_option maxRecDepth 524288 in
private def p41885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x362c54a8d8d06da40c483892cd82fa0dfa965c5f3253619d2964c1c903c94b1e1108236a58b494446b5241843607149208240a32b46540f252c3838a49ca960c413086502be0ec847b0bcd02b60568009015d4afe1ef8430a57b23ac4f792bb927e10ca907c6e90d8a483a95cc5bd0ce949b69368d9ca56f266c4ce8947256b0f7c21b52b39002203435652b1832a497e2c8925ea55f212c43352ad90ce4aae4f089e3128210ca954c66122ea264c4f788eb22e54a9e3048210a54b0f6c1e952618cca4982951c9ef1325498633a899313de23ac4f69260a48b199492252a184520464129529f86da085a932c5ef0b224992498c94b12614a768ba929b88624a664cd899d128d4a3e320928ea52f264c94ac9ef13d94a4e4229175132627bc4f6928aa5232114944c665103e107443d526da51249b46ca528f832e49aa946c99322e9497612e925d0ced4a2e332881f084e21ea944c8071b361fa465092878ca649e2942c5f30ce94a0e6c784531b214a0643d927f93da49f64f7927b927e10c2922c645248a49a44f085bb13c6265433a5279903e1074934527788ee130293ac9e313c149ce3338417044a0902938c9e512fa169a4bfc97f133a27a4433526f81b21d447e3497b892e25664bd89e312b125f64ec897ca4db328420e926ca4d71644935526d8c9a16443f4881f24d2366c4048d8b110a06746cb926b8bd6169c8dc9174a4d31994422924510f6499e4f089e313e149962d381e524c725ec4f188d6a4c309042e3887aa4bf169c4be89d911c608da8d8d1b113c149762a88b88a4b70f5c9268ca0a4b31fa443352578ffa20143565255933a23ca929c3ed0c12074c10881850362365432688851b2e45d48d98236a4a3278c470524f80de052a926c41b230e492e218924991d6491e4f7893ea48b211443352438436461c920c23711d627bc46f523f83a6460a3bfc6690efd48f632e85fb0b610a2e01d828aa477196c22985ae9207021448189db113d48e637b86f50bcd01ae13d86f700d5236e4ce88daa46f1b143bc523382a603d207fc0c70c7903ee07d800b01fd48a613f923292231cc4918468780b209c448882af0d0e1a2c1449229246124461388903120a276c4ee88f712220a243449230a46b018c2f3523382fa0eac8ef5231816a0c02917c6550b6148b63028723108148ae31e916d09e203f2914c51311ed25564c88954a44f47c447b522581fa488e27985070c79488623c84c0a43f05f490ec0450369486e3718706a4330c8c187521788f6009290ac43b0b42113a8b5c27f22d5484e2fc85e6a4233b8c392520f8f6a1c92035c06b056d46fe02691be935f275c4d7520d8e6a1dda905c22f045a0092904c053004922ae4ee88aaa40f244c44891d69117222c003488d911a001a902c6d10eed26de4eb89b693a327444ee89ac88d710fc282846aa40710ec35f85a108a148062fc85b0a3ff1404277863ca3fb07a444ec89d11b9275631b850e912f225c4ea51fb9052179a8fcc0670bcd47de21f846aa3eb1ba439251f3887611443fc91db92a6274e4de89d29127254c44989d30fed26e613c91da9137226c4dc51f193b6240a4dac279009e1b5c1534907936a1d6a448c891120d26a6347889b135147be3ba91ed8e6e1ce431e51eb920a47a64ee89109247224c49148a98a2622a28f3c43f009e1b5c233490f887e013c36b846891a317ec2d94897912e2342289c9db121d143628986230a19479630384c0915f264445751e3915a47864eb8950a3bf1f841c251dd84f2013c36b82a491f7275c47d428f8d7a00dc14747438e86032418751db8daa1f841c2800d0551269644889a50d1d476648789db13691dfe32a85f70d091dee3bd86930efd475e13a8059055d2f164f788ea9783172447789d9130d2efe5e091d7177e152c29a8bda978347645df8bc50a722f028ecd1d91cde14ec73b51d98aa6151c73451d78ab215342a08e8c977f2f2c5e8853f177d474e8e990c4a3ab0e747af51d3873a41328e8c0570dc60aba062c0c1018a18f24aec9c912b9473e33485ff0afe1a128e6c6690b2a17dc2f351cb8cd2158c265852aa39319ac8ce51c7817a0c8c07a4ee38956126c2f34ee19dc23b8c2f351c58e7e1e7a8e1c85b10b21ab28e0d18d04b6130e1148024897b130c2e784bca37f10fc2d586d308d51cfe39f873d0c7946f63038212a377181c10a51b9932a1c2e4f1897a8e131c2c3438708a36f08a406551b58c8e08d433991b391c246c64f18994a35f131c27251ad89a614c28d5c2e71f7146a62148e44a34f0fa40d882128b83171c2e0887aa34b19ac23b84cb0ac214aa8d1c85723430c14206519f8cd215a48cec4770a5d466e23b86690ad214aa8ccc85710ed465e2658508a32b23ac4f788d4a327182410a519190f625ce479899d13ed085e11083f6841b085c2e9820c8813253c4ee8972880f102431d8406a31f1b74398878ea31b075c113825aa3171d7c3b686aca313154c06c8148a30f199c10d9178a30b1d843b786aca30708ac12a518187b210541b683d2a2ff17842e8917d814612fa8bdc36d073d45e620d9172a2ef1e9c3d29156a2eb19842f586410ce945ce0e68240a2e3190c2a884e4a2df17cc338516d817602fc31e516b82fa0e0a7bdc27105153d567bd8033005a3d527bdcfcf00523dea8b4c04501ed) (q (ReplayFast.packedGroup 6 0x194c92f46758cc219d29dec36104dd4eee26586570ac614224f0c9e313c2219a9dcc667038a09029dbc64d032a4b1a9dac53d2719309613c8c24a7674c4c0f453b1830a4b9a9d7c85510a61ab29d6c5670a114eae313863b10ed4ea64ec895aa74f10b49b581e891c3278c0c288e1258d25869c8842c91bb2374248894b12c14e964cf92c711d3252c47453a3843645ca8cec799233927b64f7866513da21ea9d0c66110a219d49cfd25d132524864eb8920a72f21443328423272d4e76323885104421094930d261273716f42dd9190a7331994338899313de27b49cbc81f10f54e564288423253d4e4e06c8fc2a5db19b423b856d25d948f62fe923ca33b19b48ce536381de00928cec137233916962c885a48b5b16b497284590ef123669b188d8a4cb06549325391a4a225029c7c9c10f614e362378494a71725bc45e534b8ca24d2a9c4c9d913894e1e13191cea70b0614692c5fb1a494e0e20d937ca70309e41da537f833a08da9bac3b526ea0eda92fc19d24bd2256003899111294df6323821b2643199c990523d902a48f22d8c5950cba16c29bdc41f08614de611784cf0c794bc69788992a2e7199c2139172a6ef26544f188e104714dd602582a4a6e7494445f536393b24d8a9b8c1292335231e4a588c69f0f4c4c4604f7f9f523dfc15f8f8692df27bc4b741eb807a03d20f0c1eb0b7a078297cc66904be4be29b7c61b0c1a08da9b6c1e526d74c4c4a14d258b2a34929b4c5450c8e19842639367117a230c4f789c912de266428f85b90ce54b962ca92e4a6cf036429d8148a477165491d49c79392271a9b2c4590b594d8e4a18436a403165432e881524014d860c28219046d34964038d24a4fb0f74218492b903e0f4c93e892aa5df17bc977523d8b2a197491e535d83a619b412e8253042a084408c935ca6bf1e243d8535d834e4cd29adc9490869492e333924aa6b3165491e5249882e0714218924924e54d5e93a8940a6ab194c0c98d8f26a74b140f251918cca4642940c66525014d460d981ab00494d3e1108d8ea69b197443b534b81b208d29a4c4cb0c794d1e31c8510a5071984322884525054d1646f8238a687239c4ce89e8a323464412053418bfa084299fc4cb0b1d4cf69238432a677061411b533993c6238411b5337813e46ea99ac0930112009249ac9e312694cce2c884470b454cc601e80f8a65f27bc495498393de260c2e4532d86d60f4a995c61b25114ca630d928a8b6317f42d8494992962522993c9f512e327244b85325a2e24c8e30c8238a61b01ec0f452ef832a07925c4c667084e2e2295cc0d91f8d4a0e43d92970ce949b620a8430a47b06c42d846718be215543384d9d824e46926cdc5990c79366637787249b2f155c03d8f969b2b45b40124d938ae214ba6c8c8452515363e0c982369b1b07240f14ca180f6078a612c6cb05452e2642292ef22e52a562f885570ce523ce6508d9d152a23cc5c48c2507be07249868d9d0cca49b44428d97262e06140ca8d950b2a48f2692c65d0b6123ce6ce841d103e2a5465086651a4a461c47588f313de26744c989f7251621fc30688451b3622144418d9704d6366433b87890aaa153c6c98d8f1b22362e09491a49713367420e881f0cca097c12e81d31b2e2e243238d8b1b36220c6cc855b250619dc6c692859326214492ec9ef13da4a226c5c25f1b2e191c3048d9d0cca49b44229289260627b41ec89ef1b16264c92e91751b2236540d892eaa50708ac33686650ab619dc4c989ef13da21fc3c48d93085204dc12d525b8c8e4a12929c12504dd266e49f894713de2674475899b2572090254acca124b6367420e8a95184a0f7c984907b1b1a10a49268d24952b32846ce866524da182454a8d25230e23ac47989ef133a264c4fb928b0c1a21146cd88851106365c6cc91750cee36542aa854f0b2a4a0a54ac6091942496c6ce81d30422061454a8d9b108a194c94489ed13de237c96392fb1b192a5692d860903a608440c28ca125f636341109253152948be2ca922ea6434a140e2899f048223d64a588f4a63f41e498ed0910732415a98dc6570af21a12941c65d250616b298cc3d3125b276449653178c8e17cc94281e5262b265c989c9d911b14c4641188210d594c3e42892dd25df25cc945525ba4b64bbc6cb83d71b3a2214986cd9b26172114981530990a24c0a977cca11b3a0f5c20e92ef25963092983c3d325fb10a41b5840aa5df191c6ce92fd07ae1994936860903f610c44a3899d133649748ba92ef1b214c1649f894713de2674475899b0482183c33a52fda5fa496a925d24b04814bf66ce92fd1b2e22146cd884507ae4c0e20e927f2511491e92389eca5fb328497e930318494bfe33692fea6070f5c6ce9301883a4b2a97ec66d25fa4be46c652ff8852460a965c6650c8e4b2a97ecd9d0832214433283ed1b160db440f8217126a278c4f8887aa5f719b497cc429247d4a8e95188eaa5ef006c07e52f58d8a1c92468c59511a14bce95d92f193de23ac8c352efa5d63652976c1270a554bae2ca865b0b614ba6892839721854b9e2ca85b0a5cb114c2d652e3933626744a392e1882a10ca96fc5670996142a96ec1cd24e54b6e3628776a5b31bec3d852d7933626744a38436a5ab16542d6525ba4b63492969c41521094b464ce899aa59f1cd43da9236952b) (ReplayFast.packedGroup 6 0x428c83282bf20b1524e2f28214a92325c44cc548f83a60852a46c5c50a3d522e29b93e2a91320841c054878c3208faa42c7350ef1520e4d5898b0f19520631b8876a8ff25c44fa887e92f7111c324897b0b4951f621293b8a8f7012423354798f3214a2a3bc89d13d551d605c80f8a8e715aca1b54718c96065c3f985a6a8df201c96a546d8b8a07a2a35c6370a2151a6341826ea8cf010c05354658bf2202c22c92d4a8c7040412d546189ce25ac4725425a84a4bbaa2fc7230e32119aa2ec05b014d516e00a81b4a8b325c44785457a75e18f2a2ac043007a1432a29c04908d15146328925112d208d430c84e4a89f011407a544d899a1ab2a25c61710f1512630d887aa88f0c2c2065445a2da03e2994cbc5252a45ce99491728f2313443c88528a887101431e5441882650fe115825aa87b006c0da5425913a27e2945c427284a4a2aa1dc7470f5d50e63f493b0a86f11dc2955435827a147aa19c4cf0a1550c6237851ea85f1c0ca16c985135950ae0218464a853133431e54278c024c6aa12c9f724aa0912a11c1290a594f6e972845327b550863cc852ca83f0284302872327c1507638589950ce9506e2d2870b132a19ca4acc649088e25642d2541982f6094aa0bc1d700495056422887aa8274dbc43354118ea21eba81ac44720694f363028723279a12faa07c6d308cd36362f98d8ca81b132c294540b88de148aa04c6190a3d501e35b8f7aa37319cc8dc85a6a80b075c0c1540390664b9aa00c41304b5497e328819525de111c92f53ff912a26229fec6c908cd4fee2fc92e6a7f3194c95748cb9116232a9fad3f503d14fde02786d705514fd698989970cf14f8e263851ca7a71c8c26093cd8bc2210298bd2d525ce06cc233530589c6185c43452b1809a119a935c4cb0a55497e93185a49b1b4fc44cb93131b194906275863ca4631e2428e52198e4612f28f9c6c908c5062e015818b010a223445051d188ee12e28b7c3e122dd470601f80430b5d46d603085e6a34f117496a517b830a16ca6c9c5390ea2138c28e896f12cd363e42f93d2952b198c9f149ef8bfa4f322d6c5950b59278e326925e93bb198498b49db8cc24c124ecc6672481275e32692b0933719844cd49c98d7e47ca4dfc66d238126f633091b49377190493549b38ca6363a4d3c3d922f5268e3358d929343198454a428b8d860a2a057c66d015d267613e9218932309cc9184987858a4742147c271051d252e2fe91a68487199c12146798cc219e21bac27706e90abe13982ae860309d418042ff84ea0bfa181c2750605113621d844c889f10ec227444b8876112a228c43b08a10a2613882888a3f198c28f45a78b22169a2d1c5910b4519de330867690f7199443d423f8cce08fa122c667048921f6332887c90f3199443c48818cca2202292c6630a49148e33185228a3b198c28e45218cc61482146c27105190a1e13882869277252c49d4929929624a230ec99d0c3923164ce88c491cf2674473495f933a257a447c9d7111d23364eb88cc9147275c451498593ba261a446c9dd1119253e4ee894e91f3277447c496b939225aa48fc9c9123d230e4e488c292c727644b1490d93b224324b2c9e312c925a64f18968923b278c48e493d93de26120bbc9ef02ed24ce4f78932913324f444c498f927a26fa4c6c93d136525de49e897692af24f44ab48b9932222e2452c9911149233e4de88ce8d1f276c347488b93b6222a4c5c9db137522ce4ed88b28d1f26843474989934e1a3a4c3c9a30d1d18764c7861c930b262c30e4965931a18722e4c9890b91258e4c385c8919326142e444c992c6132244cc965099105de4648176800f2264003488f911e001a338c6610ce14fce0e682418cce09029f8c5f30ce7198433943a5874a4fbe3f093ed82fe0e0a972c5f90cb64b9243fc66510fd45e63339178a6cb19749b2531b8cd24c6a8cec56b23394b3613f92cca47f19b491f52038072480a488c2751221477e13f91de93730ea44dc51ad8cd646b2154c27905510a9e13c82a688c710fc2314469887e11a23f3c5990fcd060e2cd8182854709e415142a584f20a92150c27905410ade13d82b68d0b19a434245b58b2a16d22d7c5950b5d16ce2ca85b289ab110c26a4465887e1192233c43f08cd14ae335852a89071104241430f84fa0c3a296c66b0a5914a633585288a5f19ac29745318cd614c21c2c27f07090e1e13f8386870709fc1c1437f84fe0dfa1c0c27f07010966336825884a719b412951838cda460a12ac66d04a9095e3368256936f17fc4db474384fa1d0a8c6c66d23194fae09491caa7d3010c05253e78c0a1c74420425b8cda096a9f2c4790bcd4f8e11f86190a3d4f8623b856d098145be0e485f30cc207a498a916ea7bf132c28751fda3fa267a9eec03d01494f6e439850ca7b315dc25d53658b2a20449b253d7910e0da29eac66b08ee179a9e9c8451112219c38e87e910814f461cd839d21714f3e16290aca79b084410a81a926694a8633692a0a68b128c2f352718fe649c2475c8eb13de4d124dbc6690cae15cc3424951936e25429e5c653258d4efe3f993bea713086c5c4495b8f624e244ad53c993d225b64ce896ca4e316443299270a78f086c11b53c58d961c929e1c8450ca6219a938c867033a49c24acc959091d496e330925aa783046408f8024a77f))) (q (ReplayFast.packedGroup 6 0x1ab2afdc0590dc60abaafcc21b0c8e08d2afbc21304d157d633b86790c1616e428f54ed8bd653b2af9c80910ed57c69bb8676abdf19a4336826aabdb207c2f59282abd70abcaf4c705219b26344854f79872e432a1e8c3d105920b1c7d143d1a19a0b347bc43cf87a2171c1e751e3806a11348f180e0abcf00b47bd55e58952479aaf1c957114d578630182632635577e237853d0a3d56363f083829cef00f40a7958c9cdf39dc737853d1d1957762a795dc9cdb14e429f8e6cabbb150c2aa8e689cef14dc2a48e76abb71cd43ba55d980ba07bcae0546f8bf61974a3747958f2a11f429455d78cb6132c2b2876508ba1422aeac12d236d515e32f9456aba712bc364804308d157462f8853d0ce5573e0bd80c10049561e2f89586ab9b17c433c55cb8a861e24a3f88790b76170c33994910a3951fe4fa89f712e24b4428e85b90ce548c63c49231103e51faae4c5fd012606bc10755c78c8e42f694d8674a1631c644204f9180861b2425784669f071cec36883290ef13df67c190bd21620b047be4f839f220aec1638f829f233e4415e90e4ab8b197432f91f6803b003c00e80f4ab873dbc83382bd20b5570601f80aaab7f42dc87f83131fb556f686183131fd556ee1de95b982fa0e1aad0d5b92b423f6418a8fccab430c5cad055b99fde431c189910aab6f0c5c8a855b582a605a429555b3a282440c18b8fe6ab6313fc2c555af83f20292ad6c0412b571b441524fb7806e00ec0198fb6a37317ac8dc55a9a27e0fd488455a7918e267a494c5eb1251569606c814cab471b5415155a1863242d2acfc047054156768b6944eab37235c928823293c708844f1559985d20a829a7c1c90be64d3aacbc01b0379565636882a29bb701140de423b9bb6035c5db42338466183c11d55938a4256463058672ab1f190c339558d817203da992c99512d249443239324ab17012c02785aeab1353dc33a55878c8a19caac2c6170a39560e2fb86552aff4b54abf92e6ab034b9c96a817d2aff01340da557d8c4a189c20654e9884e53a49d142b385661be2abdd18d2af6096c4df863908fe14aaabdc5e303b214acabcc4d3004955de297852d0bc655d631c825aa47717e491d55738bf21302ab8c045009216ba9e0d5612782130eab0825904ae0764261411b82360484012552f808e54baab7c5f30ce955b6382956b931a2402ab4c1cd0436109ca758240aacf18dc28455658456095a091c47f024614aaab1c81f2505558611381d704a9557e3f989baa83b1904a0e54d9a9b21132a02c22728094d4e3828085114a26c29a7c1930c8e4d4c9a7555d807a03daaadc4c70a414c8e99184e6aab30c14203555790ae102aaaac78910fd554e1168382a82f0764a0b52318a96131c2379230a32b06542f7821b232955469ca893513e24e5aaa7c12504b1499632681c924c9552e3a8954aaa9b03643288238aa97212c43455498d461de2aa3c4d50c79551630e89e892ff25fc2d3554391f622b2aa0c75710d154fe0bc81daaa7b012ca9dc6d5055146560e29195277154e602691f6a52f183433a44b190fe4a5c339449f8962127c2f355378dda1bac2f3435386a614aaa9ac6410b4d0d4e1a98528aa671e742965529aa524242a98c81f13db27b4339552f8da20cc4154552d888e1692a95c7e322d50bfe05a82feaa5341c41c990569e3b3d0c78583931e39549e307860d23215496182840e926324c44fc5319903e4c644f955238442194c11c552188ee15ac260551f8ab619daa8ec41b039a276c218535587b64d52a8dc19313b947663ad91d9060154661108238aa2f144c18054fb832653eaa8ac767232d4a8e98992ee93db27b44c94929a54653b20dfc65f0ece14220dcc1bf001a06e21cfc5a7130224a41cf49bd8aa203644de5513832a2772a88c1372349543e302871d09714f1e32693c722e9543693a88ecaa1724f446f5509808e03d2061c0c30049541e4d284c8aa0b04dc298550392320c02038c9a900e2001aa80c84524e1481639d9204a9ff46cc92d54fd832a193492d93c7932a49449e3516f8aa245baa7dc3db03c953e68ba94f7a652264aa7ac05f27b953ce221863ca9e301bc25e54ef80fa052aa76c6410ce553ae9519174a9d325cc43f54e78fe64aba9f9c421044a264c5e293f2a2e727cc8b954e5844a109442892608e37011c15447138e261c6c35649899312255422654878216521c29054e3861a1032a70c10b047d537e8f0844ca8fb0894a3e54dd8ea232f2a6dc6ef00120ada8b7c07922dd53664ab8900a9af1b3c2334959833a2562a6ac229025a094aa69c80f25cd5346114812b04a5533e0e68d91103e258c4f9548d91be2f144b7948d047d53360e6823e92770fdc49d89eaa997133c28854c9a5a219d2800c10b2001531e05c80f4a98b111406c932309c9530e23b8528a827494493a9412a983185c27354bfa5a219daa5ec08d03aa525aa5dc8210fcd52e62e885e5041d52de2f28210a96b18e428754b382460092a0ed41d0b4d52c623486cf0a1d52be12d94ad825604c401254218aca132ca1054aba8d621da8cbc565232d241e34789068e571cac49e49a38f32268aa54c2b100d9529e1f794a5813a0832a51c13704b552862e785e30425527e40f9414a93b04ec135549b8e321ab2a4cc4cb0a61525e30483ef0425525636b91f6a0cb) (q (ReplayFast.packedGroup 6 0x4202b76c84b108a36b2b75c6d506565882b74d03903be3dc2b73c32d0ef55b9642588451cc917362e6863cadc71a543518774adc3154c85256dfa8fe21fab6ec47b09815b6e0949578ab1f14dcac756d98da20aa2b6bc129239152ce05e80f8823b0474a5956d5861210328b9c6d5054d23be4779172ada711fc29856d18cd611dc9095693ad2614bcb67c13500495b3623c86f8ad971d5c06d84e6ad2f15acb4b56c9908a27b2b63c6cf2a71595e23b9656ad8b0b74b61c05f01515b06296853108ee163ab5fc279076516b643b85f90b595af68e0820ead77271c4a256b9883a10546af56b78bfe15a493b512fa10a1a0c89e507ba0f61a0c89756adad5a41e2b5ac41f2496186c94054c1a98221a2b57d6af21015ac6b58908ca9831834a6056b38ea22192b58c68322a15abe3419136ad5b1a0c89256aba282442c1fa911aad5311042cb85e681db1d543d740e781ce03b4012418386ee060ab53c5cb0bb2083a0c1c1d103055a962e585d9042152de2e894b6ad4707540364121824252a623d94a8ad43130425d86c923ed5a7e02d969d807a02a25ecc5530a9e14e45ec569b93e224d41fb56998b2219244b24a6394c6299401256978f32530ab4ac3bd07661f841c35693825e46b2544ca8915160092b48c4292ac95a3e09494378ada50dab46c5ff0ad21a12b45c7510eae350ab44c56f0d0a173c2e9852b0c72094aa96c6492a5959763239588aa97193caa554fb839253ea945c1cd251525ee2f6897aac7b1cecb2e562f84f658baad7c16d2c7939beaee8e6e9cdb150c73651b9807e56ba7bcc6412371164e1cd8f7882ef164c0bb44c9887a132244cc43d1131526e369949aa9eb0b74a7a55d589a65752accc0412b3151c62f79470851709c4145541b8bd61904a0d56558bee5952a9ec3b12a794d962fc9364ab0b1e24ac2887ca78f06749e35261908a107c9305687a57a090aabcc52f0a5a11fcabc5685938e1eca909c595242549ce29e846f0a3916fe5e28667109649cc11285bf1279252e051894a9b27131c3278d92a77f4efc30d9270ad0708ac33688570cbe18f2b40c22b04a559fe12e81d3042a4a8499a567d898e577ab3dc5e5108159e6894915f0732431ab3bc09d0e4959d62bd850a92ff1fcc4bf50b38bee195496a4fa9888611042b781290a553dfe7d48f7f058a0b2c85956738aee599287ec1ef0bcd436617482a49f533ea487e82bd21b159c621f84410c0e12faaded5bd220d59be212966d90f659ae2e38240acd315ec0df517d85025682390c607087e1104390917caccf14cca8781bf15df599c29b854915dd599e57f853d15d906fe21f8443037d599621f8441013e181c25d550f887e1104a8753778c824ddca76566385d64dd2b30c2eb2c45597e2fd85ae925324a4120565d864a1de2b2dc19d0c9a490a88ed11d22560e2c864499d817a2672b2cc2910769595e08e84d30a5550462a99410a3a315ac8e856558caa16baa4dc5ab08d1275e388949a90d717bc4eb486590ca183443556538ea61ebaa66c10b29995946a7b95ccac9f19a43368266ac9b1914990d4f70ced1e5e306861b264111ae02486cf08d51e4e3cb87930d5956c633586692b61592e17582a4ac930e9c2055647866a1be21b3c3671df93c5613f827d081d3c363a286ac930f09cc4c34f059da23c2c15e8f109daf489c1464ecd9cd2102a765cecd1e0a3c341628eca9d9b3c5476682bf1dad3c5615e82cb1e2953d60b094f4ac8b058c07a556baad61c0ab21d24710fd0d9e1b381652bdd56ae02395aaac6b17acac4562982ca09aab11c6cb2c43011c1524ef18f8a21021b3c3671dfa57bc0ae8ef0ac2f1f6c1ba436786ce588c77e48cd919a244a1b3c3671df9582638f8888abef1b2c1788f4380820a9279fc2e52c5139a619b840e86cf0d9c76f47b58f6a23fa1b3c3672bdd1ed6452808086cf39a40b587b506cd3cae04288a511fd1ed6b1a8f211da20b1c1ae88f286cf39a40b7816b2c6a17742e687b506cd3c1e34d877886cf05acb1a96090c3e0d9c3e988f31e5658847834f2b8cd2177c33685cd1e5539a60b7816b027619a42ef866d0b9a3d0c734861f1e163cae1d895f68c3f18b430f88772c7d39a6b1a85dd0b9a1ed63e6961710821ed4335862b0bb6187c2e68ed11e5e3c2c79f82eb0a32477479584bb0a1613742448e689e8702c41c485dd0b9a00cc18c8f211da23cbc79d82c700aa1f34b0b8f4310821b043da828d1e7e23dc28c88b3022159061b08888ac7f177433485cd11121f4c420563d85ee1f541b4563b8cd21f5c44456398cd21f3444456378f920da2b1ac3592bde3bf2b19c62f0c5a4682ae5c4c7108a572ab18c4b50151588e1f696228f6b1ed43dd9608ac5f1a7c15a8024ac5b1bbc15b562b970e105c5de56298dde589e02f82b6ac4b1cb4180518f8a32463ab11c6690cda09a2b10d621059a0b1c78656219dae0b24765561f807e02a2b0ec13d00aa0202b0dd2272c01586620e866d082a106c6af5543aa86037ab0bc66910e62222a92c62f0c5a19b4a92842aac2b191c2f89588ac271904a7256118436191cb07c99b0865583602b95feac1719a4336816b04d5582631686690c3e57cc44456078e620c02b02c6dd0e09580e09d80f6ac030164aff47b58dd219ac39a87b50f3d57fe37282aeabb71e84aed55fd8ec6) (ReplayFast.packedGroup 6 0x469ea04899328b1202e40585fb234d52a604894a88243028409056b988365ae2b44c2612d1154d62f59534afc717acbf156f389de5bcaa96c5ed2a595a7e0a7969ea4c31914930535583924d524acc5ed12b1533e33294cea4bf17bc92f5791af22142ac1ac4cd0e8960ce40392e4b0630ea4c14c7e1103159be1129295178a2144b375805883e1e24b35543b82920334a1d56ef839a6012a2cc10b0a8a60a433c860f0c1616e412194592ddd5fe633b91752ff160be1ec8430aec35d844cf55278cf219dc2de85bb2a4d170612182450c361702c16c5572b9960ae1f18436b053151433b9409132539ce2f885eb1ce5609e1ec96b4b04b1c3cc11c479097156463ce8530952b151408585f1134211bc4c9959112de2a524f0c9e1128159ae5e2929510fa21fc30d966ab0431b5440c581f883e24fc4a389db252a4b4494b85c0b03b0f5c420581b908a36be1ec930297272e4c03d8daeb0331b3440c581790b2216c4eb91c310462102c0ac443087e1442c09c84510d160462cd859907055db6bb687f4b01f21fc2e19584aa3b17cc1ef951cb01b01bc9e6580ba34a0d1cb9d580989965b4a1f0c07907c155be96892552ade183c9dc58078be60714213881f2b121e5c3079190b00b207c8c84d8f8c0a363ac01c5fb25d56006a5f89f687c30f840f4540992de2f14085824504861714a0457ff8be65d0abfed2990cf15f661f497d8aff7028c10956578ada595ab9ec0472e795fe62a18bd6afef38942a18e2eafeb133c06554f38b2e53cabf9c55b0cf15c36b868992afe3144428684cb0b195afe13f96beafdf04a4bf6c5672fd7132c29657e98ee621dabf3c50d0a1e16aca4051b1a36221a2bf2c8cf12a55f8e32085a2afc3166c2cc8386aeaf132cbab8530afbf212cbeec75310d15f6e15896a2afb3028c8de53f180de084a3cac5950cd6132c2b2879527e14d263359348afaf117c2d757d589965a5a8cbc66b099615943ca91970eca1d746cd53f58aae01ec9fa56cf825e5b3abe9c94f135950ee26585612e76143c3c0943aafa31d4c3d9573b89961584a6155d780f6052aac8c8f1178a25c44c995910a3d521e73c923b1d554fc6aeb973a9b371ab48e18d9a847f08fca43860f12de264c9f8559391e22f144b889932b25268e23b89a29f4b3e9486882bd21e95dce1f49772af9f133c90b4d958bb207546ca57cd88fa179abe5c04d0975524e2e89492a88f482ca2380248b4f06542d357c9801e00840da57c7a2da03f2be2c61312c55f0e97385b50bf2479abe0c6cf23ed5efe18a906caf7b00b435e828ca0fb1f0483e57bba5025ee6bd38430af6f012c0de549b809a526abdac5550cf15ece4c7890aaf630614963540f8b5e503c973548b88de57344c9896f29155ebea648946af5b105c20f8ceaaec7197c07887732ec55eae02582a0af53250421b4183834e060a95ec607035e4af299dd33b25cd5e9e4a0925126dd5e964cd8430af474bc48ba57a1a53619e2925c21b24955e7e3f4922eaf3b09fc13e8406a7f719749fd534d902a4d32bcdc1971999268e09489a292bb25744cc57998246482ab50d6a1266d5e5e1858354af2b1b3c36692d4af2701140db57918d9e1ddabc7c6530eae5dacbc6d34310d149ae2b3926aaf171fa42d957898d361ddab50c5e32d415e1e353877692ff192c4bf52358aee114c285406780ce48d2bc2c7cd0ef55e0e1a18170af0310ccbbfd39104715df69878ce8aef700b414657799a2a33dc2238d02830708b40c154b1a962142abbbc2372eeb4e442195773812e06b4106572588365c92bb8d3912ed55dbe2bc877eaedb1a3c4e7576b8ca2037411c576986d60fdabb3c57b0a195d9630e8938aec7132c2b3850eaec32524219575f89c23002baec0d704715d6e20b92ac89ab45b426a572b89c65cac43152bd88b64704ab8958b00a1090695e8240aeb31d4432980d90aa608e4a60c8e511d225ac4f594c0aeaf175431e575588a617e490b808b09755d4e22984bca55b212c956575182165a1aba7c5630d095d362bf877eae97180c342574988ba42caba3c6ad0eba5d16266830d0e895d0e3228674a60b193c982548d8216131ca468238a8c30364a30954cae830c14abe573f9d7648f471c573d864e52caa22c31128895aeeb5d842eaa83193caa048ad912222b28d7c53b235d5cee8e1863cae732f148bc57378ea21d545d1522f8bee48bab9ac5ff08ee15a425d52178882485ab99d27510c95cc636786c509715cbe45588a0ae5b250c21a569388ee5a4a8f9d09b23e6428ab95c4450fd242cab94c56f0efd25fe0cb897eae4f1fa41eb83b6ae4b07349255699898e5a62b91c98700ae240ab90c4810df15c7e408876f10ed5c762b691c8ae3702842605719808e45cab8bd0b922220e44823493b92764abab8ac6310a615c4e91c82b6ade31a44b7857118a621f04295570f985201f45aa570da52a21faa4ac04f29295c2e7c3814aae130eb4b83c04b054d0fee366963c84ef09d413b83faae0b012cb6c5703830a0a441de55bbab760ed2a94d2cd2a515c06349869510b95bfe0be8384adfb1a643538778adf712a48e08466aa931a54aa456f98e760c3ab42d68513cd5bdeb7986cf0c7a216c3ba53fd894e4ff2b7ac17d07460e0ab79c6cf0e721dd2b78c69b0ee95bbe085851eadd3016c0525081add2)))) (q (q (ReplayFast.packedGroup 6 0x45ac3f2863cb22f028c8dd591583a2069cc6640ff8e861cec07f830eb2274a6c92d590f8be6496c4cb931329f54e162c592e50b1934de926841d086a24fc4a3929525a24a44c878d371a7e45d44428d409a6f107421a893f252a4a44c87924d103e250492892890c364e1469b894725a248f44428c1124b635029c2d37f2f764e1469f5911830a48bac87cd45249a331ac86c72d016603944548300b21709fc13e8410891f138c3d1848eac3f017cb0f59098fe624eac83c1352b9d64164ab88a70105640e0ea91b489ab135431e57898d225e22250c4a100c2120abbdc6c12ef536560e88d94b20317d496458ff8dd654dc77198fd8bf611a2c7dd8fb22ee453c3d19150b1f7454c8ac87a922b950660e982152cfe0564a0c58f98452094ac7bc0fb0cbe45b2c7ac00d070d63ce83182c11ed563be16382c121594f469e89046aff35fe41c78399216d5fe685c839322214f469e8912cafbb0bac61256d5804a482cb6a57d387b249329bfc64d26fd5d3e32f877323315a6e3239242a9471ab48e1880106f252eaa08d7d30e0d4c8e10481f50bcd45960ff803f05e60564b7450cfa2ca434c35d90cea2cb1b0c35e916492db194c06c981313d2239c4b6932297cf1e242a38845282227045f2c96f252a4f8c2e1887897c717cc9414be183aa52a25ebc6572e9d2f3632997dc9787153c33b4bb5a4ce552a5bfc85108462dbe1b6969b272d085e425821696ab2d545f1888317c92d565f3841d103e63cc5aa8b6f13264a54994939710fe2dfc5da878903a608ac21494a317ad2dbec698be7083a2dbc40f98ef17c219dc33897f90a66153c5e18477179a50348d28781026e21fc5bf89f724aa461ac79d8d317ce10745b78be131e30f7c96551a38456468ac77d8d317c2191c5b758edaf5e10caa64c5bb299163ae4c998e9a52a4a42c73c7e927852f965f2984d17cd63969fc818506d61fa41dc58d3910a2f945f398d316fe4e245b758e3883e63862199329127d637e42298c6b1bb50a435651a38852468ac6dc5632fd561b612f860330da6142c69cbe7110a2f9442298d3176a631c97c8b54b1b30f940c998d7903e1074bdd58d590a2631ac36d86d04a9634e20a8433127e4a549cb8be6b1a319142f997af312924ee425836d1275633e1f7922cb19b0fb4953581fb0ae264aa24c93f303e266c94a85bb2891632e93f9396b193075404791bab18f0f7c981566fa48e4e5a9cdd39b2cde264abd0c3e50be65e82c62d2512ed5630e20f966b25756306214825ab17f1d94356540fa382503ac5ec0eb01e60092929c25524a6096a4c4c43b1311481e90389909e1b165c2cc86310c663c32b87d03121220e6c83c47fb8d7e1fea5c9d70f172601fc03c8bc2ae1f5c3c62d58bb89b6122422651db86221de23fdc5a1242a476c3fd48938b42224c90a58b98f4a14642af58b78ba662bac5ad08507ea41b2c59c69b0e4962c637798af80d60adc03485e6851f0e74147561bac360a32c56c0b527fd62ae07a98a98176094ac53c013001602a288fd11f207a432c1ca90b6a23f447c822839320a1447e1ce8391223d6296009800b0149628ec51803700764122c51d03d007243023eec7dd0fc60eea105c20b096e02b2c50c1750341627e360839d006e0a32c4ec0b51222044445c8916b1371adc146589985760a32c4bc2af000a0c028b1d1630d064262c4ac3df24d9624e20f89d8a5930f7c9645891839a0912986c5f52619623e3039217004a023c25d588d90a2106443e588b844e094a440c56f1101047e0ea825d023e094ab7dc09f0c0e196c229923b0aee4af425d81a9242e03a4a194897841a5bec3bf47f982ea16843ed81a1112e1fe2c44c1a12fca114207cc01f002203e21d5c3ab22d5621e01d88f9129e0a2c3aa844cb10b1344298588386fe4b340bf820eb1031904321864719f961fe6998d310ea234aac3ec7f313c561ee10d92a8b0f319443298e9ab0ef340c29b8d0cabf3191cafc9251132a19dac3ac261239d61ce2a880db30e36154c37d5a70291578eaf1844cb0db0854108805b007e573ac35c04130d31b2c15358678b3616540de56bd8bfa06bcb5e58658fc20e02b83c3b12e0d618e02a8029027a0212c30c6b10dc612343d48704b0bf1ad44c3985d889a253c482585b85e6616610280a48b8b1514a2c44958b7a171424a53598bfa4d623a0c741061d3c0e88f90cb071644b2780cf011e0618f2c2bc96f252a148a9dcc41f108a21f44b993b8b077192cc1d579f8ca6494493a93cb255e0614bcf503f875e45ca7e7c0b101c53ece02f82d90155232e7db88cb1f6600e47e748cb806200d481f43d5903e0f520cfc8cb033d50ee8d281012875615632185510ced4e2e9c59366b0a705ec0da56898b2a166440c55d78e46028cb5b53278aae575a291c5230a42170ca254881824e5a2413086230c4e14ac2f182528a4b1e64bf74243848a090c2e285c70c32186c2929327110161460e9825f04b1613e245844cb09b1074c25d33d2521612620d92f2b08f086c1205845929249b2c21c3ed26bb4d74113967eb0834b5ca8f583f8ea24232c1ec5bb24d1401e3c49006b07706544ec45c1883e1702a81c13530114e6e1128851273619e244cc8992a05170694a8bc50b8160e620b841f1ca5564e4789593306f25c42dc8522a8b3191433b54098a8a) (q (ReplayFast.packedGroup 6 0x4b169db92c525dd613e017984eb34b07241ef972d2619668ec778f80b3434944aa6599f807e06eacced1d11bed666e38e9520b33317cc9cac1c907c11e5632d87948407080c0f885e6a4c7007c011823129e524e69ca82211272239c9bf41e7a4c6079aacdc0d92b364c32ccbd251276d5c2e03d970b26194c5698a92c88f7301648eb810f11722422380c6b5090e1e9c380844c8ef31cd43dc8778af7f129cc8f468daf7e1a3482b591d89f24ff2915c0492455618637182c332391a36ccb868d0e8e0c44a69908720f21b5c8ee90d90e360ae417582d51ed6422c8318057332a42242469861136222941e09071074e40c4015c1df0056021accac1693329665e34697bf0622415c84382e723b9665627c80faafcb1b7438297e51355664e3d286e50a3204443c7898f117566463ea816906d1641602a802f0d761224c5d81413209663e13a80b500aa222a3fcc5a10d761fe2c44c3112cc11fe60ba87f90eae6222cc6c82d320557a62fe92d48e032554380468f858a1a3a4e9c98d0e0d274601e8161298d1a36bdf90570d1a0ae417482eb05aa3dac845868f20c51fd64d887068d1f1b8c245802f0d76617c4c387552bd11a363a397bf20ae534c023906d06220a84b1196eb21161a3c34690308e131f5c1b4468da1220e24188870900721aec90a87fb112625543a9868d0e0326c4380468fadd6424418880472c46422c1508389075a0e9c83c90710d1e1c26242848b331a3daa347c7db0d760c443fa8f6b02c21a3c38489538f420da2384c7090e020b0c36e90630682423a347c7db0d7610ec396827513561a3c1df86dd210a0d1484747f58d7600bc1668953089a1d5c3aa87f513a21c224a9c95312aa274c4d887f50ea61c2290ac039242966360b098a701e9069690180390b420692cc5c05d03ee0292af5c2bf0dc60164af559898dc6647602c991c9b330b7c6cc5987890a13e4a3d561782ea585a919c0b9246566164ab88a7010d534ea698fbeb3071b0424582cb2ef623f448089d3131a1fd43468706b3035efc84652378f9248dacbdc6e332392c2ebc294d316160c443688f6b21b3010486c59078086535a585cb0b2f0b41b4189905696170c44a6986d11616012ccbd4b0baf0a525484394d300de0c448188b0b32fa41e41069906b2fb0ebc1739594b2f75c1415283a7075a0b5483890790782418a866d0cd0e0d2c2e5859090b20f077c5a957e5a3e2261a5a9cb5301b603745a54b5396a6035c6005785af0a1b54188880f100e0a8ca69835f0ef55e16037831129a65f946929784afcb17ec368859504f2012cb8282a506ce0eb417588410f9a17843bd877910ea221435287350e724c5c8f684c10b16641c29854d3a11a0c5c8364b0b8b422d5406b80db19f924de18880fa834b5f940d243cf9a0a2c3458583cf1d3a65ec49b8e23308631a41ef997c926f65ec1ec997c879f2c34585893718d2610c71183d9079d24decbd88851d460f7cc9294d31c990f3e5868b0b0c022214751924d1ada65ec09299251c9a212ca698c6903a6610c95082531c46089c94f836d2cfe4cd41bf893710760fbc7c5892d223236ec16283cea9a710c49c894d2b2ff0274caf597b882a65eacbec647161a2c2cc89843118d224fc4a39843265e4b4471186750b7a16ec8c0997bb24a3932cbcc51f1d1d65de218894332eb4c4c964597392864ea49898495892a4c32cb8d4ad137d65be4219258b2db0f94a8d56d1a3ba16ca3c8c71d08ee4744b68879108b24c42a69d3b71d2e19542fb822113664f2c711818529a557c620f966a91e3191c11080d72be1148e47a89f911e225c408587890a4565ae3c0887eb2d3107cb35927a80ef16ec0f4407180ee01c2cb3c26f04d6074ca1f5965883646561ef9194b2c7505c2f35961844a0902cafc60932bd5b2e26396cab03f607ca76595f87de0852caed5a729dd656e10d82410866171c49f8941252a49449b7887aa897512c939586f8c8e035cc375959832a1692cabc41f26f96556b86925aa7934f2443443b985220ee2ca9d76b0c365502ca8c1853285510e2019442b29f19342d3594d88a612e2ca4c19307ca6524ca5c23324a25ea2ca4c143328f10dc9b5d36b03c164f62fa880f32864b540c2844532796516067888b129a1142ca1c80f300565063919920b27f4dcc119593d91ba0782ba4c6550b2a5d24c6d934923961bcc8e151af8ca203648d75931838264c2a85c6650c9a164411093b710a2542ac9dd35125cd498610d9260b273237c9289295132a21ec2dd8674b26f18241f68212b26b074c12e9680b267074cc98c429287d64be404974eaeaf197cbab533fa67e14c2c21c609308564b604b8212b257203c9ac5929880e1034116958cb24f54dc392586fb0de19da9f8c43702960f5c9f852c182024b0412d548d8436036429d948ca3f7017403091fab24b0494b48572da6265cb2baac8c5128d4f5630293d4a46b648c31c86270aee48ec91a96fb02f6614c074975526a1648e31c86270aee115c077850aa957197c3b994aab2431814260586d83a661b2b83c6d52e0d625e1d392ccb09f1ad4c2749918dca1cc4c4b468ba3e2144c8eb868b1321647e17a87249f4b647c85782c51f49647e14082cb1f49647615790cd0e054e2e263938b0a3d3d560178f54b237196c2298508ac1358244205919b022) (ReplayFast.packedGroup 6 0x34de6638de51bba1d3479a8e031baa191c69b8f391a8a26544cf825d24a22524963982b030a529c4794de58e9a37947014f398c121d347018aaf22ea19d433b8dfd0be237a404f96fb1be6153c29b8e07333637da79acab1155e610c6a2874d1c06379469b4df18e3a66726f6c1b1328537966f28d451bd7074c12e92fe9bcb1824663864715622abc10d841b1c164ca48c392a92b125f4c40f899311ea37f42f88dd50cee27e40d8880f1bd2060cca1853310fe16cc6f9878108b614dcb498df69bc34bc433b4d379bba4c3c7054c37883a4ca41ef927a8e9b1d346638d371746098c61b4d3d8a8e37823a6c74d0c3a221c7038601263637cc2a5877b090a382c5cd92311bee22042b78d450efe42946fe844723e61e8cc614d3782761d3261bcc3f07be30da3a6c8871c162e6c3a692ba986f34dc6a288d9186d34de0e28b9b249530de61b81e100de34dc1308ba300f601e46f488f30e465adc6fb8b9b086224fc4438e0b173e381a69bcc373202187261bc185032606546ea8dfd1743203c917474d9c0e2e8c94a8b9f1bee4ca46a2874d0d062e823a6c1372d221d325d0c25f187e2e84c6a8ddc974310a41ef8435127e4a545cf8df7026e55dc40f996a973f4a544b787890a8e603a5cdc41d1c1525b6a8d8cc68e9b4e5c6ee461d97361d346f2861d12da2e7c442821b0c062e244db80fb17462e84b4686851bee14cc2be8de11c0d2e865d189b71be60364311867b1a7a3f0c29d96971bed2e7e4b6861d047a15fc04f8d3707ae0f7499b88f3173b178cca0496d8c3a26dc65e8887198a25b49c3857f0c461964663877b0ea266c24b6cb63136e32f420f8cc50aa6148c65f85692d1a424c3118345298518764db8c370c3a32f45b1896d0cb2331c4438cc50ef637aa4b6cc3716c626dc65e86032d1a1a1465f857d198a22145f38cc68c3b30dc4db8887173e08644b68b9d16f22e84328822b110a18724b6c887186e26dc6f681d31a8634ec4b688851a8937b679a8368973f22144db8c37110e3eec2998569173e37b46a2825583a6094c1a182549bdb211479c8d3b1be237b40e982550f12104c4f24b9f973a2de45d08b9f03a6094c12a87890202104caad897113ea221443e884517453eee44389b7186e03ec30186850c4618fc32c8d3d1f762e745bc8ba103a6094c6ec8137173d3eee4228f391a7637c40e98255082627943c08789298637b279cc96d1a860da40e98f358146657a69ece0717464e4c6f94c3786c24e1c32c8627136e34f461b8d429bcb2e6c3a68de51bc6221c7048d3d936e4e1c32c86271a7a30de97d8c369bcb2e6c5d289b71bea03ec6f28cc89bd7154c6f3c7512d61379606c8fbe9bc761246644de1883e148a69ed3870cb2188c4db8d3b1bc24dc469e4de19a8a322c3288d471bb314e43a8884530261e245f289de9a735514aa5461d97322e7407d87a117461decb9b954b10963ce479a8fef13d2187426384d9173e15a48a84c37986e30f60e9812504a530de3bd8d451a765a2cb5c842b228130ce21b843307ae104cc3645238f12148c08582429737221c65d88851bd230cc6f38b9b0e9a180c6f593891a72074c4b68de10cae1a142b18de30f123f0497f8dd892db1d442a9896c9867379c4428de90e9a57846f0877b307d1d363a68c33110e379a619c74d186630dc6f08657187a2e6c6f28d391bd6180434285330ac63eec6f14de58e9a30cc61b8de10cae37ac30088850d0a37a429985631bc61e247e08dd907be37927e0c845083227926f2d69102021074c2b927a987b1d3461b94271bc130de3a68c3d1a7230dc4428de9186664946ec954b07be61144f54c3d986e1d344428de9186637ac20f8c3d0ade378c3c493b9043632ea61ec74d18661dfc6f2983b197530de3a688851bd21d445cd85531bd625b465d4b4f826e5a423a6c9b7187a1d3461a8bf923561964b4691cf188230dc07d8b4f0f1203647e483451f8146ae4db8c3517f2194461f8751188240dec098fc5b1d2277a7ddc1c50216107c291824493cb4cf443e474d987a1e844db89e52d1a473c07d88850ef63eec3a68fc524de66d27e2d8df17493eee65e8cbf16c6331c5f38cc89e9f489c4c3474d81f61e843bd8df3198e2e8c06c92b906d21d347a783df1f793d3e15c91ab05ea0b6c1798fc51f763d3c4c392272bcd279661e89b70cb25b844f2867b31a619546fe81951be6188ccd999b71bee14e481b804525ee06dacdbc4772b6966ce32c96e113ca26dc33d98d31be6195431f8623336614e49b88df6b36737f40ca85ef1be61e843bd90a51f861384cac8981113a4b22c69cdf301f62e8c9c9c55327252796b7087a1136e19643bd86550c7e19eccd980fb336a1d4495c90a51f8e634c26e85ef32b225f44f29813174966ce4db99b3336b637c6fa59b38cf61e844db86590ef6188c3a890a50a724dc4c6f8df8adc31e844db86590ef6188c6638cbd0ea219ecb708b633363429429c9371197d66be4438cc49f8310747e04c3d910e30f44428e0731be3822650c5f5194166b6ac5953a91d7194406c821b11d645e2932c3df24c966ae8d9954cb3534e8ccd088ecaa2b197ca8a43ab8fc20eaa3a2c6250e89419e83382c920a546069979180a05f0f94817534f87b64d3ab25d5b9070e0ef4006964aacc7598c1da5169817245a2cd3c3df0392))) (q (ReplayFast.packedGroup 6 0x19dc2e281850a66546c20c9506aa372884b328afcaa0f074c93c92810fd20f5c2d9821104ba2d52532c645087e29d453292790fd23cd4c0d8a528ad7273c2b58b49146e4e5c4fb92d12a0e545e323864115a1541e51795d115ea19dc29985450a8653ccb328beea86728bc2a194f3146915ae517843f28de0044011801f003215ac53192690c8e4e5c4fb92d10cee220ca19456b882a15aaa79ca2f0a7a14ccb33950f15e9531621f8b2328de2cf2a31c5812a1d50ce2a18b22a7eb21443c4887ca4932cec9548b2e962f0f7c92449cf962e4fd45388ad114ea4e5c4fb8885139d4fd658b99a731aa49a621f8b2f28de2d22588c43f1621498e1f28ab0962f2c5c425903b31be634459d503b83ba2ab4c638b2e962f212ccd398c714e92c563c4903a962729ec53f8a8506ce195c9314b11966e51bc58f4ad1887e0044011801f0032298ca378a70939f4b4447393b722ea29a23fbc7f72a2e273a55bc3e7086d2ab621f8011004659548598a61901e06d2517cb1714c228bc9344a8190ae4ed2517caad31be28ba4bfc5ef12fd29865568a2f162617cc58b8a6115fe2c52530cb17155a28bc58985f314c2496ccab8995132e2a049289313156e2b4442b93b50cba2c449e1c19525912ade5568a2f087e4edc9fa49538bf6254a556ca61156e2a0458b8aad16264e8c47a89f9252249a64428b14956f2ab458986690c06074cb54843f156e2c4441290b2956f2c5c20e8aad1626097c30181d30cd2221458a96a9103650544f8927524a2192c93487f3156e0fb45308211030a4f0c9638ad0a7872ab497c8b12a4d32c5c9e18a6095ff1074ab14aad8c12298432384430b2e50cc540866d03a65aa458b881b083a49a458885eb22ea558c4c98995162a4a549289289272e186c568968315fe5dac8d18aaca4d3107421f946f162a49a4c0d87e91e6a2adaa19ca61087e086cbe9841b156e4aa45889421901e3cd29fad46f16214ed6336822b29e53cd62fe8f34a74b0bc4c355393b302415a9bac6330c5a179a9b8c5f127694d0611c81470432518a980c65d25a94bde0b380faa5db263c48c52bb8e52664a95cd1ed25b54a961cc977a9b2711bc2238d92a51b1b54c18524b864243628f9c2ed207d23c62ad88f088e311bc238950683cf17b40f3952ca35f06c49a051ab932a4944a915197ae8616eca0a4fc9a7024dd27e0c2730dca26a2224c44927fd3ef6a9b88409c17074ccbf4e078cbe4d22498ccc9083a37dc61f822f1986649465c939713e627dc98992d11c0e2fe42f9893122ea4b24bda8cb7198206149008cba9c0f649465c8a4b149e074c09282530432381cc218cb69c0f21445b74e038f122f926fec5430f12607a6fbc22f1be7220c6624931903e24c49cb4df184a618e49764de984c264926eec08d034e375601294ad31f1351699e93969a6f1074c174cc797f2098c5b14ca1883a2e7c93d4c3f910a08ba5d1c193328d2e6e09b942092b311bc4ac4ab1b29e6564557c6bf2ed925b642889e48e9b0714b5a45a78c721422117c74d1c06169c6a2822f187e601c70545a7956208bc61f85a71baa0f6c0e4896c926324c42b045a7998e169c55782611c06382c1178c3f07be4c02557caaf15631d347014aaf845e30fc1ef8cc70b4e496c4cf894924da64946ee4953901e16ca2d3c22f187e1d3470185f317460724663864724b626544cb870b2626666447983eb12a637f40ca99590b4e32840f184450fd260346f44953845e30fc3a683df101e08bc61f8e031746331c92d89972626666447983eb0be607249fa8de925ca37cc07d80d904de3ef22b0c1c906da4a92117c22f0e9a380c8ba899f1292382c20e927d11e6264c94a92890c2e4e5c6ee896f0ac235140e98ab1155e10a4a1f8101026e60bc6fb8dd52bbe060c6f494ad035a5f623acc1ad27e115aebb091748ac3331c117874d2f46380a117c74d1c0634dc5d1822f1be661544ca92510ac2553466345618ad6351410d8cc6845f37f4663822f0eb23772117c56b1a8a37f45cd8de9198e086c3a68e030c8e48ec0d481af030a196c2298d3717462ac4557822f0cee57e44c980cd178a37c42b094cd1bed08be69b8ba30e9a380c5588aaf0a66156c2a2988f1c0e37dc11791968ad71d347018d37174637f4663856b1bba08843ac8df30f8366acc2a47598e9a380c3238b9b1bd248ec2298185274a254a2b5c74d1c0634dc5d18dfd198e191c5cd8de915622abc3ac87c11baa15ac0c281af035225446f984530cb6254c4ca9251046603346f885751c0e3eee1ec98409be350ccc4749538e9a380c69b8ba30c8e2e6c6f485fd0cee547c2a28df11c0d254606c9855236608ca2b5cd371bfa1f046ea81d3173637a48de856b0146254a3e0c74d1c0634dc5d18cc703a62e6c6f481b1247646f46f9806f0aa26154ad395a48eb30fb41eb874d1c0634dc5d18cc70c8e3754c20856b03f64bea2b5ce070e9a380c69b8ba3198e37f45cd8de9247637cc07d855101b261547f58fb5132a15ac3e587c10fa206644b48df71fde3fc47f691af0e521ac43ac8951089d2e6e69b8ba30e9a380cc168cc70e9a380c69b8ba3133e25242ab8fbb173637543a68e031a6e2e8c323899512d249442fe9943101e37cca6285b297372e6cc174fbb933e25240d88dd51e730f6421b4f35836216ca6f2d5f12519) (q (ReplayFast.packedGroup 6 0x10fc32d92d532de4ed211fd8eb0ced07962a288450cde273c9cf867683c728bc2a281e314c228c40f284430b2e512cb418a372d1653b20f2ca2f0a8a298451894ed13262f145118a27043653320f1c1e3145e29842f985450cde273c33989972626264c33180110046007c00c81c903ca298c52d859108de260c40f8a7483cb07242f992c9032a2bc41ef930c83c719bc0f185e904dd078e11f8605289617cc51785450cde10fc00880230882273c5308673036e265c98981e304ce0724ccc81e5148d099e30285f3087e11040ca81c933322a740f2c723097e01bc1ef81e883c7181421f844108524bfc81981c103c6079403784bf0e461a7c00c82b7078a40b211fc5e90cde28bc0088023139e298413381b7152a531411f8a431506065458a423f8be6151433789cf0ce6264c5e2823f038a538410d8a6d0f1229d254ac5f30a8a19cc4c98bc50022008c0db866f04ce00640538f5d038a538454a821b14b53d7653e8a43150601ec7ae544b945e15ac2f48a0f28962b742a2963513262bacb34c41d173d58d621f94ed15aa51bca2c8ae2aa1f15ac56e8a2f141e543c4c9982caa1f11bc2a2929512de4aa4575544b8bd215aca628acd2896295aa62c5752a1d512ea258a0e9ebb06547ae544b8c8e26844c9929511062bac9488ae2a5c71e24a2545e98bd215ac52b85e90ad64b8c51483df03922984a898ad4a5c717a4337856b145e59cc566846f0be214f44e78673132625bc94a8aeb25224aa4571966915b94aa620e9584962b2a4c51786a50d3e1e7c58a8a8695871bfc9c64a65903e2a1c544841d0f125c34a7645e98cde28bc4e78ac30bd24b8c53a8427103e299442289ed0be25a32532c66f139e58d456845e9958619bc4e78a2f14ca17a410d92691627106c95445e98436109cb2e9329300e4aa42f889930bd259cc5894a659586086c33789cf145e2e2410d94c514ca19da561cac3145e2a4c40f866f139e1074b49967314fa11bc2f8853d2ba24a0c4c98a8b12de4a54b349585150d5a4e5218a2714c207241ef95131505298621f8011004617ec32d92d514c2597e32d965e95872b0cc92568d94b617ccb398a22ace30f7ca894ac3958619bc22185972d0622228d8c5f326292b0e21f825d0cde273c22185972d0628bc56197672ce21d1c8d8968d132a265c928927526265a4cc098869147e254c9b75693946e2c9c2f993c2ad1b496c2f451b18cde273c53892e314ea516442291b09587097433789cf0886165cb4180cd2d1a2b0c53898df14e95a3651b85e92d1763ac51f4ac3a4b626549288233030a06540c989531586650cc6f8b269587637c56149538326254c56556758b42413aac9c079029508fe0e2810b0a8a564c11f53f3a7e619dab38c43f0886196cb3a55458cba10fc00880232a8a16ba800c53b2001599e2a2854314294cde0e99336accb1054bc054ffa9fe4edaafcc653279623a44f592aeaab7214420c954f8f122792aa2d54525a9522e12e954e891f150ca768997275226544b486410be211bc2638447091e522aaa2c815036934e64258663098e34e2933d2673025546e03e8f96aa2f0984bb75507acaa54f485954f3901e4b924a9c43f030a06544a98b2ea98b14f42a18afd28c62d12971c53d0a86296ca318a6c9e075fe478152ab8c12004400c882d0e3e1c74924c0a904294266c009396a0d7028c3919670951310fc0088023003e0064541946f1511273e4e78a690ca619345884b13887e2bc4a378af4939f1914a8b48a984c24c6a42eca5d2bc22812071c84b0ca6548c9e58869006202cc07188a92c4915ae2b5943310b924a60e682408ad715ac4e7841512522c4c8358b331676220cc258b36a1071fcc93c506ba0d641de4438a6ca0d7097c304866d03a65aa47058885110e2cf4415865325224a9c47089f09c17221c5a24b1394662a6e4438a34925315ac4e78a2f0cc624a45198601155a288c51882210b22193454d89ff04c24c6c4428a2d146e131c4258d38953710cc49f8b9f147d24a63d0856b145e1a9434f879f1252351459d4a7b84ba382a49dc25f2bc2382c54d492984be22140e98929169229d4110893b030a5dd49e5493b910a2d2421f9655254e2cbc1f6893b159524a612f83f300461aa433683870c12074cb548789213241dc415908307820cf4835485d8ad62a14442856b139e289c5218019003e00440118a89150a10544438a8712522a0c1f986a50d52088449d92ab2a962174589493b8c966422494c43f2caa42cc52181b10fd20884329893b14f515ae517856b12524b8c21f9249151651bc541917513264a544418a8715264e6e20c93f4a49328bc2b5892925c6492420b8a2f0ad624a4971939b29ca150ca7986412989492611284170cde10fc5a4946f24914b8e9719433839a3cd2971c4152ec21914ae886770b8a29f42999665140d3cd620b9960925315ac4e78a2f144e089449486450bd22996b9c89928bd357442f486769253273c2b58a27044a105c21f8a37286651bc51881cd125117a651585330a86543c51a456b939e28bc21f856b0c8a299451f8419144649143f493972ac627c42f485eb24a228c48bd92c694cb4b8c322884b087e45d4a8388df11d224cc94a89eb10ce10549cb87e9165e3cd4532929f1595541e3048a650c8a574433681d32d52206c425843f258e) (ReplayFast.packedGroup 6 0x28fc1ef81c912764ed44218a75086e078c81d493b96921e8400886a5003e1a5c32b8a7501ee1dd49378b0c9153382c2e1c8850ad6170cc268ae28b87138c4428a2f0d4a1a7c97d85c30f421e7c4548613146d22a6008801917ce22a44db80a70f12151c21f90a11ee6184c515841d09162e7c9c748a9945a184e1ef8ca08b8722142e188871679170e44398df1469138e442856b141e286497d89ff31be2882247c751215106fe07c856b145e06fc24785c309c62214443992515ba2b8c2e4c64f1bb1138e2e1856b01f2138a2e1ca2f0ad603e40df848f04c209745198a69103e10741ef81c90b86637c58845c3a5de497c46a8af3252a518caaa8b32891f110c2cb848f04c2097456c8b0514665a0cc6f8b36891f123c271d92515b1123e300888526362c242e4841d13f22524c6f8a2d24fa24ea133c6011151078e9518942837f03e42b58b3b1bd22baa07cc0f903c606fc1338deb147e29d41ef81c912a62772133c56b15d506fe51781bf01f2078c13386430ad6170c247878915ba518c56695d113264a5420e949f11062b8a247c5370c86131ca3f848f09c5170e0df80f903c6099c51785370c86131c20e881f2dbe207c20e85370c861e242e1841d131217c423785370c86198c33989ed1326265c309896f2cfa258c0809930931337ac51a94631455170e2f983df253619ca247c5370c8616ec2e1867329224f8a133c267145e150c5779463160d099e586856b159e28bc1338b0728c62bb42f8846f0cc657344cb866f1bd628b40e489cf103e1074be2953084cf15ac5678a2f0f1237ac5168a5d103e1074caa41e3837e28bc13381e3091e2c1c2a18b0d29ee19dc3238a5c891f06fc1338a2f03c626242478b44931328bc0f185370c8619dc4c98bc5300a2622247c537091d078e53f8a2f15262a1c29b81e314c9099e07c81bf145e518c1338a7f14fa17c4ac78993252a2a4c94888831515099e0df80f928c62bbc1338b0d15fa190c2f8867313262f144c4d18714e9099e0df80f928c62bbc1338aed091f190c9904267a8c62bbcb2841e5ab9a57c44c940f9837e28bc00f801903ca099c09c848f13f603e45458b090c86523453840f981f2262454940f99412211494586a50d2e29fc1ad80f914f21df43ab80db1f6128262a2810b14fe2a2c3218a93108a0d6c53c96cb12d6279caa048798c86131ca3f8be510f2264c2dd867293f7220c247ca2f03ca1514337843f0882162c4fe885f13f6042c53f8a871512123ca768a9314fa26643c486050972271c96c49fb8cde162c00c801f027228bc0f285450d4a1a7c504879f20561e2454989fb161928263378a87160e27ee13590008e4321149454587885210e6cb3969084cf06fc5048a2f03ca1514337843f0022007c133946f310203dc21c858b0b0e19dc4c987212cd22c1a390c5450852468c39080db01b2293a390c41d1fe9161e008801f01ee15143378b0d14ea03649b48fc3020210a4cb344e3883a21fa21cc88304cf06fc0f28a0904ce28bc2a2866f08722d244fd8b09098e190c33b8993132a267c94a8969129222243d0881f083a4a2443f927d109a213c3c58aa508521c7c271909522c2161c390826e89c750bc35a86b109c528262b5826715c6220c51781e50a8a19bc2b5843f0882162c56e950f2c6a2b344cc86050972271c37d935f15d5099e42f826713fb19bc4444267945e079432285450cee264c4ca8969252a1724b6582668bd3181425f423f8c8a08fa133d29104cd17269488b0c84cf0d6c55a41e5942228bc0f28a0704ce286450292611441099e29b843f28de2d54a768993178a461c50241e58ad6283c5178a210a6e190c33b8993132a4a54928929114322814944861b2ed6468c50441e38c86572a0dfca2f087e17a40df81e3140e079450c946f16aa19042f588832cce28543398993300a28820f2c5e903c6281c5108d9113ee49549d18a0483c7512c2f484430b2e5a0c0f189ff0be6286421f9743132e4c4c0e492c907be0614b2f8b5525de28120f1ca19087e288440f841d30364a0c50685eb28422d520dfc1e30bd207940df866f04d506fe0f28a2f0a8a172408589fd14fa099c2f88a27150e06fc54586450ce6264c94a92911525289e2f897f3132625bc94a8a93103e4b8a4feca2f0b92042c0f294c520d62a1c53b866f139e0f74c204267945e172408581e50bd219bc2c68a93083a099a2e4c5c9145e26262a2841b234d172600c85e9003e079409c8eed087e3ffc304801113fa5aa454989890b9253149558a7d2006122c7ab80a907de3fec1e3826693fb07940e085c9803217a400f81391dd628bc3318a93103e2624a628a7d08de17c42e4898312e2264caef860b134126265498a2f0d4a1a7c543879f200d099ea62888314fa2a2c2f8956283cb512c2f48a2f25f6110c2cb96830a8a19bc4e78677132625bc94a81e5169210749448b9f0c2e2cf4a628af50852577c080996683cb151433789cf0cee265493a81d30456182426b81e513fa29d41338b2f0bd64efc56589890fd2289c08098c0944f0fb422185972d06151433b899f118e2654928899312de19bcc378ab5144e2bf4aef94ef0c322aacb818236944f531444449898bd6151433b899f1292265493a870b132625bc2d18f7910ce219401c86171092211c35d92c12bbe147c239898884cf))))) (q (q (q (ReplayFast.packedGroup 6 0x55fc0dc54399f263e241fa8f8aa85f164cb7f8f02a84b17dcabf541db16a41c2a01c00928b54f8e078850ea7af0af47cc4b7996f23e029e8c4c72eca4a7a9dac00b28794e7e329954d0ea20364a60538f8d921b1c96a535f801a02a299ac64713414cce32382212c1d4bbe2f983df082a571a971c6b10e52520c3814b7996f243b296cd335041d4b060cb8c06a57f1bcc24152bbab524462955c7d709794a8e0fd940293c3278421b50479066411a6f1c653108618949289275046e50e44334d43809661a269dd7910ef51586a7d85bb0ac12e66499893e96f30b2c8564ab5956a2de43f48c3f173249e455a82631a86377cc928d3a9a872de455a8b990fd230fc956975b082610642918d469733578461f86530c9e32f255acb99156a097c69dcde31a8d2ad65cc8ba5156a0fbc9554ab597322de43f48cc9187e194c5598ab53092351c97d986d1bbe104c9564cc78c9649e25cccb790fd230fc9438b790fd230fc20e949f13f2252493c842f0c960f64660880f196d2de695188f307ba4aec663861d187e2de45b195e1110e32f466287510a961bfc3d989c131d233225bcd2a311e60f7495d8cc7249a2de497d8d3b17324c245d24d3ba54623cc1ee92bb198e30fc9268b7925f657844438523082649f449f8941252a49d49488ddf1bea552c7044b79a54623cc1ee92bb198e187461f8b792bc2221c69d8d430ea2152c37f87b313824a549488d46998f0774131825f198e49345bc52bba5464aae09d93d6a54b1d44b42954aa5474a9466492a3254a638c64552a5a54630fcc2492a4a553098ca5252a5b09a351a951c3ef0c12074c12f92fb32be4a9c83c82dd05ee418c42088212b720f04838511187b20db48884f4d885252ba7a4c851083210c494094c9128d3bb67768f491e994a2e1f68840a4df0fac858525f89c23ca2923c20501594856254942aa40b56b476751f38c6216543109495121e129c287459784fa16642cb873b0da21ab2776c4dd1dd92486489892114f13c363778f0ca3d70f04787516f929a144cb1251638bae21028b0c04105da6162850c1572dd142562ca859b0bb2172c0de821285df0bbcc344f0d86823c32841c2eb108141de36a8840a0d7010cbe0505191fe2554901503b890a02b2819c39d2c3540b61a28530a0571b743835007868a096a801c1ff333d400615e961a9fff0fcc53c4acb89162b2a7fdc42908213f962eb85cb10813f8631885950c4252c42324fc38b2a166cbc947b59de6077c76745cd8b9617322afc2bd005a0e5c0ef87b53131102622684090abd2c160a08b0495eb04fc57a4b0589b62c127d9c6e52c023ec6bd9878e9f53016428c8f73ac02242445c81109ebb479cb8392d49eaf1b7401682cb091a55b47bd4f558fae163a7a4c4e11e913d2e3a88d6c9ddb137c7a54eeb8bda4cca2e0c5c11325382e30380a324ed2cf610d9686962b10d4923887c96233f8c5888fe48b274f442c9903d07324142588c4db1fc12c362a9854b17512c26bf8858e960f1cc4b0691eb06012bd602c8af4960b2a2424491e112ea62e257ac0b125752bce4448af1905e21da577c17d036d2bb632d92d495c7122c2274acf883e51223fdc0390ff52b362f298b6959700bcc2f4aab8d86621a552c0292c3915ae2f5856a953b194cc094a9b8c8645ba54ac08d2fb52a2e2f7995895131aecc5d4a8782d6616a228c6c308a12a16194920495030b1c9524a79872a585a53bc06f1ea9082e17c820a94cb1afc90a4a3780823eca519c64730f128c67d480f6945f01048f94a2d86565982515c3312b55202e32d880a8b5b19742d64a298cba5f9a513c64b29cd28562f897b488a300ec2284a138aa261c24b5c65112d6186430b978d2a9925ae32880d909ce51844b5861b13ce21a2508d95d1341283eb9284350c1e251c968951e941b074cae493c0941300f4a6349ff9896065466d49fb807a02f4b2249ed83be021a4f2c04b075a0a824eec04908d61414ab994d69313196cbeb48938d7e224a4a9c53717b524ee35e95e681c7552c07148f58be24a0a42ec5e1324108d632680d5033608d22e1c0d7029116be96a83b10b5d16d61d383a90b6915ae0ca941c8a47074ca4542458cba2a0207cc54530dd03de07b824501f228bc5498887150e1e2429188851515148e422841d13c9123e2a38522848b03e451782450436461c5e288f5127e27e424786532522490c0c28953147e106cba8927d14422aac13194a6891f221c24788851691123e8c388f513f2106c40f88852aaa2cf2122c0f9048a2214538424594ea106c0e6929113ee49542b5885f01f228bc352869f0d2e0914085885d140a135c44382630eea29b43cf8789091d15ae94889f91292106c95f8a2289c7192c84140f981f203dc542984914d106fe23792a881ef03e42b58a2f0022110c2cb801f037e138c56c8a1316761074534984d166e5a0c58280f70a7603642148ff51106162a271c56b09c624ec705825f153641dc55683df0392221c56e8b2325de235494a92910b862cf249dc4e304be2ab40df856b145e1a9434f87a10f3e24ec3c4898916aa27fc502841d103e0f7c0e4942510fd26263c4825f0a8e184c514841d0852458a0f1c1e3086d24ee5568a75165e28fc4a988d98bde22a61ef88d92591170e32c8a8089c706fc2b5888509c6170c4548aeb25f6) (q (ReplayFast.packedGroup 6 0x71c5808d670cde1d646b792fb1bd610a4cb38889085208ac42b8e25867210326b7cd791c4a2d543238d6f2a3d38963238b0f1adf267c4a48433083a35f2587c6710cee35842a18d8b1add1d763ae98be8eb3191c33788831b1e08ac0e992fb1bd610a4cb38b55020204dc07b8e2503061d6433b86750a8a39cc5878f4d035a0264c9b4759830603dc6f58b5503a608ac304899f1292231c93f8b2b1d563d342a28758a4ff267c4a4924f883a10ca6e1cdc306ae08ba712c1371bd62d543238e250a8a19dc4cf924f12923ce47194e259c4a3aacc0d8ea8a49f267c4a48993252a4a4469b8e309b1f191c3378d7b1eba35f494883ed083a211498189f113ee558c1ee927525a217c469686771ac21c7c2998d8f01462172753c1ad249e64da705cea70e46382a83bc543283e35ba7aecd7d1a9a606c6bd4e97a97e251a74ac6cb20ed38be10d97d31c662e247184db5afa638ba67ec53101ed2c065808db50be633f468a974313264a549488d169d2703a49b14e918bca174c1f5871f1081391e2f1943e9c3f03cc07594171e9937bebae861b179901c63a480709b6b19bc6028c7918a2191c6da822b0852494c2f28c7b0cde107442292912606558c4f883d70be249d46c78c5a9b6b301460d8d6788365842580c1c71602359c2488d169acf33f4580449187be124267ed2b724b5318620e8434960331ec4418c77103e1074219893f128e4a54968887f2aaa28543c08c5b2e7631aa248c41d0be649fc21a860d2f5d071e0e38e91160233f20e3c8851d2a613474b41c3886e25144618943262601ec7ae930d03c2053424886fd0386071c0c8994496070f6420a95c724da16f42dd9181127d2c063378b011c8e10546a28e9696033a443238b011c3e0f64b2e8b5530823a4c74b981b2ed92c067488e972e563a5420e8db51ace2c0c5808def308663c46304def9b6a359c5aa976f1bde03ec06b84291fcd5dbe6da91a31acd5cae748841d232d597674b8cfd07b23a446da8d67083a55449658e471bd631829f0c84b17313a2696b97429b6b36d467e4e6b8e3a027c9f04db59b6a3a4cb958e911d2e4984bb64db5ae563a4474b8647159e107c40f927d26525974a748db5132617c43c4951f1cd63a24a0f8b54aedb220c74a572b9d2e33f410d8b89110a3a5293fd28907be49fa9d9c4332502250c2e385bb27653d7603d9973086d16be2d78f5ca7eb455c86283191fd916be8f385ae97cb1e24422864f0ea2131c5f2896713be5caa212c42527e95d9e2fa807f15853d76ac58f5d22e65f0abb2c60304be074c107575b8cae4d22ba8c383223d4f3e9e78f76ae6f0afc87055cd8a925732b93cfb5209e0c5c8215725b10219d2b86c4292e195c8e26f8b10ae07048c2659702ae1b1e64abb4ffb90ae3feaa07c5fd03fe503aab8c5952ae25f1ab81c009002603f29a9c0570dc64d4ab70c5cf0ba21be2b6fc857081d05fe0bf81daad17110cb4554798916520a775c441088614a407b45718882110c07b857128f1200e05e830e8fbb215c1bc88030fba1f9a324c6491dd55b2e01d96998d86586ab45c4412d1603dab49c79901ee1e4ab46c6632d315a2e2b8852aad0f003c01081bc84030804c3390fcad0b005400481bcacfb52b4261506f8d1a41ba504c03d141262aab39c19d032631eab34c1810461489600681812449599e00d800d01e9565e0059596acc307e401f81b4aca31b5438d564580820a82b1ad0a7213e121c8525067875e568a830d63520ce4182b1ad63520fe0aec82d5635857e0b0c82a4f679eca0afc7b354e7a0f23dac166908aa0e3195cba5438f871e41c498f92292c2d41c6a73838fa0f241c41c5838f071a424482b9707206158764e087aeac2f41e482b83972061583e32f97e8abe327a44738232a9cf57c4b8791df001a539aaf8c04b2dfe1a54153529f90ae511a79ac3790fcd34be32d85fb25a934ae2bb87730a19349e3008684920f1ae44834bb5976a4e5a44dc89b1a5e349c6448d2b1a692e6620a929f173260ba695c2210c8a1984425881f0846505484c9563327227c42db85f10bd64f2ca9189651a5234b40c284d9247634aa44dc1cd30923cd23adc75b1136234a79acf3519491086210918711da24d410b836b24ea194c9218185249a5c9c95755cb8cb6532a9f0c60727c1139e2a9875109cd572631c862701de159c093850b008605c29d6c4cb275956b69b78868a79b0fac05093cca803191cbae843330de0864a00472b90921cac434540182025002ad5c3ef2b1e525aad4c2132b1f0834ab9c1d304d5465e219893f128e4a549689196aadb194c2a980d90ea2139caa65541aefe10b24b0c9612eb954c60dc8aef0769543e3b68510a9f70fa4c964225844a105cbd2473f8bae1cfc98854138ca6504a958d0b3256248baa36c25f03a66332248c5f527524c4ca368490a9cf0ea48b954e18d7600d422654cd80863f82a62c6d1065a436427b94c4a9930e240de54c5865a243c8ee82eb0981530635b82cb1ef552962f3815d1df552461898f089e0f1a447835483858a520aa46c7fd0fcd522e32f850ea90700a4b914ee38d923b8cc7e85e686f70dec3f3547f8d1a3f1c837831320b9518e2fd85e6a8c31b2c1758724a8b7197c28553c98c0a12ea273c6190c364f24273544b84425d6240bc81725cd51262b79422a87b) (ReplayFast.packedGroup 6 0x596c1318d652eda027c2bf8d35173a657ac2bd65b151556b644495ad271221146f4985726060f74698c35d1a61615ec2c9856a4cf4a443a89266b0b357846f4864d108a4a4498189f107ba49d4c098bcd30fe0d5c55a5857a71237a4c2b98df183d304ec6f8c12b0af37a4c25c84531be4a4498189f107ba49d46078bcd06ae3042ad6c8892b5a61246f48d5507da098c83c83dd06ba34d2ad6cde930922a2e6c38c232b5a1d443a98d6d1a8e15e40788a8a9563213c55858459c7e3b1c5a38b490bd645d44c98997178a4c4c8c393c31b12610c643583f87b2635ac1dd29524a260de9b7928896272c4c71c519584362c4c20d9195190160c660e8c2315fe3082c0fd80d18963124622980f883a57b2c06c3df3002544c20e8e38a4b349646435801832a17bca3b57f9908a3204ad6886124c95fde2f59563253a0f7c64257559d8a631c63e5253845610a49295367aeaa4d9abf8c4151acd57f63f99412a9df1564a7751d98866250493a893f1266212c95683f910d21fbc39691d8a6c7494449a936293d31dc4afe48e78c9a186c10e886913d2279c473891f04660c7418f819b331e23dcc4d57ed8836086c3ad57e98aa203649bb57e78bd663b2a7dc1ad29f54ce64a08219267137be92892751bdd5f7e32b93df8ac64f7abedc3e525ad5f5e81890870b424242be2c4ed09fa18f2bdac3dd25391c0636e8700aed30f646225761aec231fa615c3dd185558462f585ef1839249e1ec8926a6c749d4b084da187ba36826d1c221082a4e426d0c3d91b412a6649f8941052224cc92892752ed1269e33a8993133e2f144a49187305e3542493c3dd1b451a8612e8a7b03a618241f6935d319a523c34c86a104f609e40c2936320c24b1c54c439f86da269c1cf89272f6716f42dd9180af5f05b4286527b87ba49eabd2c3dd249924a620d8928af231054071c84b044210cc49f89411266494493a83f92fbe038abbdc19d0fe65decc15578d833a0f643f9977f886e5deea098940aabf0674aaf5775b34e2eea9c8d37f272260bab32d9652cc95dc60e483df258a544c72e576facba397abb6c3dd086d5da620a9610aecf049cbf65763882a5dd49635761b34e397a935c12724d52a2e0ca85ef0c9a4b24ad688d70e8e1c2c286844515155ce61ac822eae571d44ad6c1950bde193496488d724a249d4ad656978a7e5d9ab3bd3c7188d59c6be98c44accb35fcb2ec1c92ce123660ca88d8a8ef0f7ccbb46e1a8ee21a236fc7070dbe1b844c15611842e63949e555f3883a6692abac21b082e5e02a19c413020210e2a04c2212cc92336b1288cd31414fe63419134a7e70f7c9265343aee210da3fbc1372aea466a1b8c6530442212c20a934324da2e6449f89411266494493a821707f2548c9fc886906e21cb4059874b0fed4e7621b93912ad937be3298deea6e7637c75d41c38ab2070a9abd92324154d0e32997df26674d5c21b4e7b8a9e152473d52d383aa0852591cd7716463ae28d3c9f725a261528cbc54f264141de29b85391d6d395e2a68f969c5f2a6c6e24d8fad82162a6b0c6370c72102a69fd27524a2654a591d3891d752c864438ebe961f55447164abb84664dcc0a64ab98ca62f349a1975c91e3049c07b436588325e0211fd561295a0962112c225234e08fc1b284150c8e23c4581841503a6191c12e812504a6089c55c825d03a60884c6681852eed2ae67198ab915762144981860907ae59fa580cb211646610a478cb551ce6359c75f4365847e220c1b284150442191c580836116aa395c6ff875b81ae5e021dcc6b907f20fdc396875b31410d960e3823f234e08944418b01082a088432388f107da0d945aa8e571d822e6c75585c5132626544cf893324a249d44a483f7258e4fe493e836b030a1fa41dc8dc491e32c0c20a8e33232e38c244dc0a32b5508960e3823f044a469a210c6250c6e142a112c647044a108444d8d791afa34fc20c88f108662d5458789469137105c999442191064e746c784211c5d08969698647044a2d549f99408844b5844323822507ba2c0c1f9866f1ac257cc9ce9433113641dc6bc55f381e214cc32f87732ec6522cbfb86372be53586b0894331ac215546bc56118442191c33b909913265ce46be4225844a3d246be52d387e619bc215836504d64b4a6b0d4331ac14e76760939d1af5571e8d98670961f4b4458754bf964a2c9cc2154099af235f42ad9098a7e7191c9ce8ebf0ab64fca9b1c09f2ced469e8d392ef047d4adebb08676a34f08fc63d8e73882a351272bd33d2511355e110975c992f5da41db4b0190a2212c76047598a8a19ca11fc1c716021d646718d57192e08ac0e98deb0852096c5aa8101026e341c2a2823f1a26345c6b7c545103e10745cf95550f12264c4fa98372fe508fe68b8883047e34526abc41b1aae2d546b78d130ab6469c6838e572652345a72bc55b117a264c4e0982d2a3e33c4727c63f287535be20d8d17265250244c98d07305a132cb4b8cf09aaf345c20d9329127e49f41ae8cac8eb3071c3ac8d6f1cae396c323841d1aae393c5aa8d67aec2547a6abc81f0c8e53a443f8d5713ee359ca5f4e4f8f021e24bf78e4e9adf1d6472d8e731aae0d845aa8d6f083a4a44ab189f70be24b4472085c5233a393a739c21b171235be4418e589acf156c2aa854316aa39046ce8e4e8eb3))) (q (ReplayFast.packedGroup 6 0x1ebc2e188610f0204049cf98db1ad904164e188bf01ae063c0cd85910cc6151c3d785c3029a146c08281091192222c2f6889f13d905de0bb831d86ae351a0bbca8d152219343a980d71bde239c1198941117e270c30d88471092237c47188e511d210dc219897d123e27ac1df83c7063e21940bb86c1063a35d4aeb8d650bda15642d28abb09165f4218ec0d70466239448f831f063a151c55d87af0b86015401687873159260e97c86e7b0922e1a1eac6650b2207242f7881f278623544c1841d07be4cbc1ea86e724ca0f4c3ed88d70e164a54326985b15624a22239c47311b2131c4448bcd23061934a0c94fd30ae49341ee942ca9fb10748d08843251227e44a4927d285b0d5c6175419883a30fc219875b24bb24fc30d925ca7a34c4442053b787ce01e4ca3518396b6387e20e9800979b2364643447388e6613446c8c8488e7613423949e781d603cca0b94ae9303195c19985110a1e15cc48748e781ae57c45e644739112131c9db86df08e64edc21989410c224944ab68def24ea193446c8c4118d2312c2cfc42911ce167a239c4730dbf612446c8c2288e7104c32684731282250c92892751bde4c4cab693c318d23104473859f189618460ce95fc8b3f0c1451d8a3f045655648d08377108621a4a0c874718620f74b5683a11c3e0cca239c4130c025db421b83d707be0f641e483c71862312c2cf86df13d627342398865230622f43f4861110811b7e618859f147a193447488c72ada31a430886df0fd221944f389c706ae310447388612eb9239e2ac854718be5444639486181ae1ecc2e188e702991b7e2cf88412306270c6f793d08c231794a1f8101026e31cc2a385c327a111ce618859f13d6506423988648b3f1d4c9e844739092185c30889cd12de30c451c8a3d0c0216443f487eb0fde21844c0859f1306460c42085e5287e040409b8c730a8e50c423987b3285a1b7a8c1c6fb0e461ecc2ac8c5e93031fa430b860113024dbc42088e50bca1784461943f2306040409b868318e6151ca18814b18be01bcca05419979a4f461ab8c40930327344c08a3b147e1bec41487110e321c8c8e18c5f1e6a1564a9689d70f621ecc63487810e8e5d129dbc8d916b92abe8ba89950e1617ac55753438c9a499e20e8d66a4c7616c71b4aaf93762abc2d251a1845610a48d04eb3826e64ca753c18303a608acc998f4d02023a9a550d52b0bcd27fe8c38b8692b3361c64294fd1d89249e0ce89fe898f2a842638889124e098c4ac8c4e9d3f59bc93e4e5187ba34ca4acd5e10c9a16444408a7b02b225643328e511cc638ec74f8eb30442106442893d09ca310bc4288221272e55444f88e212d1a38a26ecc1d30c124a9cb439418885f39446d5878907ba107440f9643085d25660ac81d314f6220413195e11d463ad46e78ec91c7e14e409282530c4e4e1c74386ff12b136a61c78abf2cfd357ec2d8e1082b3074c131860907da523c0ac82530c4e05b46934d3988564212493caa1098e22244938263189f10acb5c9084989b61246c34c27b092357a493ca310c9a29ec6138845189e4a4498189f1189a249a627c64d189d31be4228a7b189e36a4632c3dd2605313e44095e130364a4420e89f124ce313692886a0984f098c44095e1146219342c88c27186b212c1108a7b186a2d04c218b991c7930d61e7954b1a7227ac6df89492ed9309e53d8ae73086384c1c787f3106642425dad5511c6d2a2e942917490f7461c6af486b976a1064422929113e227e493a8949179a49f461a8363184d1cce62a8c4d1829131e54593430c022a8426387331906315c110886b261e3082435c85111020984638931b27363194633473395424d0c54584c7189e08849db841910a2542c43588df11c6494421e8933252a25f44a083f907ee09dc39987db0bde193443d8431103a498a627caa126862a2c2638e63083a207ccb293c330ae235444092952aaa3942263c60131be313c1108dd9098d3196b4689f0898f2114332864d0b224e249488c1f13e22204130896518de4c6c2638c649bb3193409d94fe989f18043268c55189a4e2460a4c4d91020984627931b1bb23132545caa11516399ccd38c8695172a849a18a8b1cca553ecd38c849517180432685912a9e3164110984915165b6e440826118e64c6c69c83ceaa9f1804cb28a8b04c24c6cb9583cea6872a849a1954f2b5b5d848ba8993132a4a5492895ad272e315aad6d3b72edd553eaa788452eaa1074bfb554f82761934c6f980f2f22314aa7fc41901c54d3e7338ec729fe321a9a1caa12a024d0c7339761190e4d3cc225501aee232129a1c13b0c9a5e44730965d18b1499e42292672a9e3872954c64d0fe660f4a8041598c120fb40ac948e97831b146cc4b9d903e19949d181cd1781090620f821b32b609040c281c1254d2a864449859173a56b451895e10c9a4d0c10d932911be2a8474f976b06b22ad2550c81f29d21e04994893f083a1e2493e8263248649340c283d7255208349538aa11b7a024c0e8856f2db5616e0ce983ea68757846f48d6b06ba34cc1ee93030c360d649a18ab4b0b322245ce95ad30b222229e1c5ef2785616620e8de930ae4ca4cb2893f24fa0d746175857883a600461055ad9bd2362420d9187178a24fc93e835d1b9d2e764448de92b5a138c0ce87f3282625049df85ed30ae) (q (ReplayFast.packedGroup 6 0x148c0928441088603dcb5484130a5614c440d85330f0212c2264c4c722ea267c4a484c925c22ef2264d175133e25244ca92510c9a1324b5c84328993074c350825d319a5ec457544c78c9a61242638d591ce6360a263c4c7176e39cc5f644c783a6148c12e812508266334129818504325dda238c1d50112085221ed849082f105c1ead85b1a9d0f361e6821b2cb62c4a1e6cd5507aa360a0cdc073020e0f340cd843d089261245c0443d97da53ac4ff419b80e6041c1e683590335105e2f5864d04ed066e20b843d0c9a066c238447390ae20841bc948c88e361246a0881f083a10cc49f8941252a4944944887f0c361e04bb597ef1ad110f621e8449a4fe45d221ed8491ae2207c20e933d2aa9105e20b9175133e25244c98bc506ba461cbb68d34882f61246c143cd9bd664cc0808137078e0f34c2d8bed07ab45d41ec92d6879b2eb45d98dfd17550f1ec99813701ee04c442b84290456642c0e983ed0306202494f81ad077a0104c9b410780e62214083836f82160dbc8ba899f1292493c8ba899f12924b8462c436f98a639cc64041cb8cbe4b7a085c1c907be60049629513083a3982083c073110a041c0e5810b059f09bc214841d2109072e0e582ad91b21934c249611183a09de20e98ec839719348d192530bc623640e5841d103e10cc49f8941128e4a5492892d1251255548ba861b18da5dac9358c62839730ec0cdc41d2fcd042e0858b572ad22d32085c64d032a624c2488b80820b215cc8588091e6a0fac0824107816e215c115842924a6642c2e985e511b2320451f9175133e2524bb6843718620f5c1ec8c4b10123cd4082c40d10820c344eb40b7a32a360cb2e8c2280e701cc05b81051cc639cc7644103aaa238ea05bc073020a222426380b7309a066c5f88b3f16860884326859104ee361c3338417167a611caba8433020e042c08181cb01b2035449f8941111e16fc93a872b099109de12f82ad1b9a08843268415272249f41e38e3c8337399456e8adb0c9a138c94893891c1e27c46ad946d24a2074c12f8185035a069c11b94ad0432094a05bc073020a5b94263864d0b2202dc110954f0cca10640cd875b12da10ccbc092ad127e250406c87eb12664a5449e927504ee505421e872f153a2074483419bb1be2d6205bce6531be3152039c073020a2224263864d0b22066c05b82cf04420dbc110864d082a4e4471f8415044224a42198d89078f2504470946c859f131c444810500e6066c7338d5f083a61242198d5d127e2504a36929524a20614c1b40b797e62eec20c8a19142e18049cb955113ee27e45d892551292461c93e8b85172a02dc0e9825f32be53ec6ee419b8c9a16440cd82cf04422f341b7c665083221444b6978108661d6c3c1878901b2033c49f8933127a22641fc42cf98ae399c56f8ae107a9066ebba8b5a80e7613403940b783a6097ca3692a707de2e2a039c0b7020a222403986df0c9a5ae4219893f128224cc9288611184e4ab410b92c70fd20dac0c298491aaa0fb41db40738c9a01cc0e9825f055a066c167944b06de06140ce92a71b4e388c41d89b721161bfc70d436f8c9a4b1cafc92510fe6250418ed76d1b4d0b3e6d6977b1c25066e12f86010cd20fb4a369915030a06b4a4781d32ec62bac5738dad033608fc1ee98c900c246a477b85e70dfe20a483f42ad83a619341f7995f322e4a9c04b808d030a5d8c722819b0bda64549df8e1283372bac5738dd480e701cc49382ad033657e43f98c4b276e369a156c927055a08844258ab906ae57e43f98dd6855b236462c428f8a1a143c22a944c833731641478dac80e7066c039428f832a4eda039c64d11b2316451e8a39186208844259409082a49f41ee8ab901aa033c956893f1282250c3f587ef1266494493a890d07f2085c963886906de1d24b12891311f62694447828f055a01cc167419b87d6236462c82211096105455c84331532310205bc4c7020a22243738bbd334e2d7442582210c9a02dc5d98a2724e25ecc4ef40b784be074c5de884b1442287c50d8a1d0c0219a42c883ed28da6454c36948f030a06b4209806f295a094c31386350452349c01285333192023402f990317922e5c40d8821104a20a42f686ff24fa0f74adc913922263c944bd90e5127e25044a190190fd61fbc1e6893d24ea258c05b872b08e1041644484c708e604140cd8bef1d924be46c2841f043619349d188ed178a494449f975d045e0d5c93e8dca8337131c4448473020a0c740cd92f9078e193420e881f0a36086c69e924d039a4ca4a7483dd232222f446f89670f021e0c3c28aa3153e36f430b884d046a16946dc80d90aa64d2c8c484e5031e041c08184488b4b16442b184cb2e7614a46d8846d0bda2e7228dc81f083a34cc728927d194224fc4a28d73252a230c43f87810a3635ac2a991892b4a040403e919f1ac5146ec6d973b020253bc6b143c98eb630fa1e3c64d06ae506218ec19b25f2362410d864d230e23b4928975d045e5e941ab8dce83372fcc97c98e3170905de2b1940c820b22242398105309a4be46264105b09a11cc444810525f26124bc68d54820b131c444847313064be41f68105309234d41ee939d1ada5ab42ac85471aca602c6ba4105b0920e240bb831d151a2a4415c87531bde250445f89c3086e10cc1e383c9020a35d4aeb8d650ab2) (ReplayFast.packedGroup 6 0x5d0c4cf894906be0c7221ecbf32abe2eca1eace392f1a3b1a0a2c365021601cc0a28eb307a9105e20e978124ba10ca1eac35f06b61124214993301ee060c1f681d3309a2fac6e38b35045e0f74a56841d01ae06b47ef89d1326d0516759814481f304041ad80f8828b060c0e9866d047a1934c998101026204ac1ad81450bd60d7c07c80f717e62d1c75a85451d4e569c33940f9ae86267c4a4976d172e23cc07c8dbe828b040407b83ed0c12131c59c8eb11c0a009406b94fb035a3724c9b83dd00de0264020969f1db605147418fcb2e2623042f685411fa64ea415f938c879b4c2caf68da086df38e4bda8da686cb37ac08542b19d0e386caaf8e82855b2114632410b80e6221c08541e38e3a18148e8410b8216220c039410b83c6042c15882ad2b590ac61b282b1190d0d961b2934f0bd65d0caaf8995332e384a1b2cc811d8e38e473085ef30f9042e0f1810a839f223c4d281cf08ea258a085c10b2b5a1934422927931be4a443f4930313e227dc1eb9251126a4b448ba819b18a5042e326810b18b2320420a97e68563312caaf8c80855b0ab4c2d841d103e637cc0f8c450b7a4a0a156c2ad190e3b1cc878e3e855b0ab4aaf981f0392312a156ce3919025fe44bf41e380e6078c20e864d1c3e6134bf38c7e84ef17942e9927926161fa4c0e41e386c210a421c81370202494c1ad81c103c60f7c6408b5d18e603e462041e383c6321ca898ec683c710dc0f1894719024b442f5974284830f7c1ee8c30847713b407d419b8442214420c82b1258d0656c9a88f13085052623988090cbe46643b6918b0ebe4c443888840820b0f9421b40b78de64712039c073110a02dc0398105029206540cd836f1d8a361c9e38e3c833706540cd844906c9066e3268ec51c7a45d40ce899524a24b1c1198e6501ae468c7044195832a066c156841d10121934bf38d7f043666a4bf68e992e9e38020cdcec52f46361a0cac1950c9a11241e381d307da20241b386091cba2ccc598822108321d6c700843d272e583c4f899a11d3106561e381d307da20241b386090c9a3b145a28b411cca45d411089952fd249447508d571c1210f4b074149820a02dc0398149047625620a4c13b04de066c1209500820b02dc03981050292065413b836f8c9a0d942f5841d134d0d96c2d8e3484ef06540a4827706ca45d44c9929530b64e5c70743658c222fa213bcdeb30b62eba0cac149032a09dc156c64d055a17ac8ba8993252a4e5cac48d5a855b35fc9878e5c84ef09dc2f5864d22ea264c4ca929524a216949cb8bb884ef2fa45998b31308506561e3841d0c9a06542f5929d2b120f746988b82832b61246bf4105816e0524082824104ee065463e9677183d06563268195312635fc6a897db22e909de92981c130b660346234105816e01cc0a4810504835dc463e8a8b18a90416082823bacca107463e987b183d0416929822b0852174c2f2841d300231f451a929d020a0f7461641499d8a2fc40a49175132a49444c98bc50c9a08ec71e819d278e4b1c6c38deb1cc908ee3048b41168a0fb49ae91871b0d05267629175132e4c4c9e18c84816f01cc44280b6820f61246aa40b7820e08ec05b824126860522120c1491ce616fa0a4c64d0292359cc2083d9082a384a0a4ce611b4638e205bc23b016e041c039814904824d0cc2483d484831934c99813724ce1074c2d84331c4e2e7c49f4149879a468cc998101026e05248ba855b30de267c6eb89491e7105267028e391d62035c0ce8547327e052211dc0b7020e01cc32683ed04ee08ec15682410b86105a120c64d0b8604ec13582411a820d946ac42ad8c9a0ab42e183ed10120dba156c64d055a170eb5c8d66855b39846c18e0501ae55d211dc277016e01cc08382ad0476193420e97e7082f202420e8433127e250494a925125124e5c30d88432a9a583c724423b80e6041c05b827704760ab21b2c0d704420d9211dc13b0c9a1074bf3841d086624fc4a0929524a24a249cb861b047608e2156c2ad07da2024326836f22ea267c4a48416887b2024319885510a656ec14e93af26223ef220bcd672eda10541ab8dac86df39841109409082a03642198e9d127e250432f87731266494443b92c710860ac60c28c96855b074c32682ad22ea156c4ca899f24a22524a0097f11bbd0ab67308e0501ae502213bc0b707da01cc08383c704ee04ec135864d083a41e4219908507ba24fc19b8345067a0d0c94a906d211e418c7fe92890f061e14903861b0eb509de1e383ed027609ac42b907903061934c2483dd1b062a3c5498d350bd663b4bb98413078a511c1589062816f01cc4428277055a02da13bc073020e04ec137836f0337215cb48822b08523892083c073110a041c0cd8277087a45d44c98995252a494420b85c304424dfc9cb8bb28b872e9cc2d8bbc882f10f42e19175132a49444c98bc5082e21ec110937f1626355220bd7a3082d170e2ce81d30a460974092841304a6089c2e183d7253910f621e8bb7175a24e45f6443d8c2210f471c965b1b0518462ce81d30a460974092841304a6086411385bf0b860f5c218893f12824a54928937f272e38e22e1c25d03a618246ec8211002206f22dfce0d30b63982264cad715b2610a263cbed16722cecb3f8d8284ef041c0cd864d098e17ac13b84c88b4b0d9c30481d30d42)))) (q (q (ReplayFast.packedGroup 6 0xf3c11585af09c61b9e12e8c3c8b5f135c1128523b1b238b21e7c4d7044a0f3c75c885716362c7c115984318ea207c20e83df039210dc49f932f260d0f3e26b822506da606c716436d96362c7cc2180e3a6e631d2064c36d0192148c07188851bd2098477c86552e9a2204300884f0dce0f3c64385af1c7d0f3e110888704c20f3c328888101ee18044258c352db62e6462346e798b2384c2d7ca7b0b5e1b9a427c6550b2a19b40ee83df20f220cc917942525624ed411386932e02551a071c36d019222142918de9110e09841e786510caa5d3444080f70c0204ec4078785262e48bc34c818503664f04209884f18b2321c0718c84909f51dc2fa8e871c8a0dc474246638b2a5e548f7452380e60db40648885110e071c7608ebf0a4631ec53d8dc52eda250493a954b25f2396a291c0c9110e01cc75f88851d8237a41b88e5a81930db403980c92c81131e2f992c88193217c93480c9109e17ec69281850cc606a412e8647187a148c10c8413046e49444a08995086219d41eb85f1266e131a331c66310f734940c286470e3e21246349251132a220c33b854f1909198e69288070cba17ec33180af90ae08ac78a80ae909f217c9348b2b10f6610c6f5884e90f731ec92d899f12924ad463d40c990be49a475d8b391d3a3494a378651030a013406481d314f60974b9f81a91b924a8450683e3004a104c08f93390861032669281851d3a194464080c91cc24b1c430d25103572504c4a40c99a4a201c32e85fb1672198c057c66d0cba08ac2ca88570c7a3494a37804d100e17ec23991990356535c8f6979526221ab4057870f004a210406483a32dbd213e75d8e331606396a424c71f258e316240ece9d1c9a4bbc63447ef9c46643c63447eb809e12f23c5c9950cc11d662a78677132a49444b492750eb11e1e6218b0318a11e160e9825d036263323acd6b30fd21d443ac88688f0714ac07b4759a60a4dbc222917a8e5f34fcbd4436d84ce0d841b645bf8e561cbc38f81930b7d1cbe62c8b0318951cae7308ec727c238e2350c71d2ea50db603986a11112135c23a923d0c1229ec42f92693066097469281a91bd6061409d823d0a4630f420992cd04320db4323823724a225044ca84310cea0f5c2f884c795f259fa1b6c6092e7e39847628dc91d06131c37f836d107641ca373c38f106654a497346a180e6222435084d708ea3494c1981850dce320462c8c8518be191cae392c68dcf0614373871fa362496a373c1851cc23a0c2fa86df882a51da350c65f09ae19b4115885708ea16544038667a8de47fc8cc4663aafe05e492946618c8e496c33a85f118bd193692892c72826399a308c1850fd2600a2e1c577304916fe9778e1286e301cc1ef83708b4b4b943924581a3da1dda271c22518e913260c2819332862624563802488eb089475d4449908a25fa08dc0f702350d2e1a591408217027c2c0992080e701cc443810a879b49f46dc410b879a01cc0858449083e4bca224c449110661346c0443da4fa36ea1e6c0730216220cc248d89110e0f341ee835f1a690f366c185eb1d110e7ec6f8d8086df0f74607410b80e6220c085419dad26110ca8280f6829709740e986090422523c04981bd004637620a2c3191f7d042e0398887021601cc0a2814b073e0dbc1e6843d0bd6193471f8e67033a08844de92c71d4649445cd89950eb23ad21e6c5eb2e86264c94a92910bd65d0c4ca92512abe19347098d5706b6375a1b7c39f06de0f3421ed17513264a549cb8d5e879b0d845f9436f8bd65d0c4c992952abe4a4421e8a7b0a46104c1b7439f873e0f347638e5f127238da1e6c64d079a16fc11084190eb64aa41ad8dd287ab27c494843cd8c9a38e4730819d0fe6278c96385bd0b76460446f439f873e0d845f5439f873e0f3420c92a906c22eb21e6c4e31c190e7e326859d1c722cec7308bed033a1fcc12e8dd907ae0e7a18ed2510639052e0a58145021601cc1e6917513264a541ea939722ea267c4a48073083a49f41af8daa87ab603c1e6d84d1cbe193459b8b3530862fac20c822107871d6c0c7431da72e49e44f887e9033508d611a83ed272e49e44f887e9056349440cdc935033508d62648bb6839f18d412d414b8216051403982b10296399c1108b470c120fb45a4935d17e65fa47518b9b1d6a15149bb80d7031f0d6c117414b8bd65d0c4ca9251021619340a58365063a17acba1899f1292265493a9251132624cc4cb86610c9a1644bb68dad154e2aa4b7682211aae4b1ca8c92af24da105410b886907f21cac11a818f019e1fac3f783c32c4a073c489436583a60974092825326c2633218ecbbd082a63b2158c1451d8e39840858b3b1672610c5f68221082a01cc3d0864d029637241ee89612a82036406791d882970d7c039414586ca042c039814502960ac4c07810b32663acc0809175133e25244c9929512de042c0e986090c9a207c20e985b251249f443f8ac11c522af430b884f109a36943c595df07de2abc70c81852ff50ac6931835f083a0f320a5c3d5087a0c7423a8dcf1c7e06742f5864d32663acc0808eb526d215147518673283628444cf84450562231c38e857529e2052a23ac71f07de38fc0ce85eb0c121934c998eb302023ad42a286731ef2506c4c989950fd211144b7925110824dfc8bf86192bbe0ac218ec5eb2abe) (q (ReplayFast.packedGroup 6 0x186c27284450b661fa4433818e8d4303e40e9865117e61a844ca8d3f0e670d6c5d246a1944228742fd86750cee17c4299853717921e445ef40f981f20d9606c86510bf661544a88995030a49444b492752a9a186430d9171088a16cc3f4880f10ce38fc0c98c8681f309bc5f98b5d039217cccb680f91765056609580d31d8e0564c99810117da2ce459d8eb31d620d9474184c9113637249b3976c86cb14ec237938a82b32fb41379691026e3ac429d896b0eae0d6c702412b81a61ccc0ac812b06ca3a8c7598e8f0b8a267c4a4976d06be36ea264c1a9035e52b21b2c0d30e6604ac0ac993325f63acc26485330aae15141b244c98202191c33b986f133e2524bb684c906b62aca264ceb301ee040432d880b0b2a08ac336878509920d6c6fc44c98bf6165433681d30bce11b432d822b0eb20d7c6e74365a90e39e40fc86a0825709bc0958ea318d21fbc2f980f9a4a65a4409b836501f104ae137969124a6191c2fd85e3025619dc33085330e3a6532095c9950e7e04ac0eb81d914c217eca0b8a3b09921c7a39fd27524a2191c2fd898908be0614697871f26de49620acc6470bf61654115866d17e62f5450e8a2102b2202c32d879503a637b43c28bdf0bce2ecc23683d90e7e04043ac85330a7a2f24972923b08a64af423c87ff0352623c8e1875d22da572a3acc6470cee264c3dd89948e7f08ac5108a1d0f2a2f7c0e984392d02104c218894725a219dcae885330eb22f22399c0d31d3a3b1c5f685870e6637b471c83d90e7d1e164119311238650a239fc1d304562cec59c87951d62196c40585fb0cda4bec951873f0f0a213c41188212622470c3ae9744909f040459d8b390f2a3ac432d85fb0b2a179c2368437127e25043ddc96f08b6147a3c2c5330a823a0c3acc71d2476114c0fc84bc8e7f17ec3dd87930e7e1ffc42047338b0e3b1c59c8b3b0bf609bc64083df0852494c09581312ac2505c264845f1a5e16be3f4977e89cf19445f9875917e1138e0e9822b2a3e156cc20899f07b225244638ac727e206a40d78f4c88b7165430c84c51bc618f2217c73f238a1bcc2f34195a692216c8e193112f9905665f68bd516ba072438f996d030a650c5d9411f88b616ca069cb5501a611d406c865111063aec5aa8ebf1ace50cc50940d381a62d5423a8ebb18f6194406c855112a261540e98185132a267c9288949118e5db46e284292b5601bc9a0410381b2139cbac40d396aa11d475d8ec11c5e15444b5875706ae37fa064c0730192034c6f4819502b20984ba682671102221444384e3023e320c73187850205047e20e811f14f61e1421795511d3e369208fcc7118ce047c62e44e3910e28c4300823d0ca64a444f8979f18de1cca0acc07301a622140648de9032a10742718c791cb20564110885116de38c2271c0d304ce01cc0648de9032a221c27181590b5e21ac62841959bd2099c1308881110a061cba683df083a213c0ca888f901e64420c3d8df31aa396208fc41d2461034e064807301a6061c445811e9037106440d488b9a4a21360c28667883a199c219481b8c8e2144c9c92c68ccf24fcc1d8940833748f47398c52823f034c08f819b1036074c12e92a114f617ec40f841d024a30f4313822711125a2c3338da907ae20cc9d897ba9037034c08f819b0b8e613462b8b031891066e069811f0f0a0ac4323819b309a315c617878787ba3d220cdc2b10c8e107440783eb309a315c42893973272066c4f842b1883a314c63f930b056230aa08fd6410f0e3494a37804d0456215c12281d304ba047c0d492a11e2a00923c3d6411a4a51bc026824510ae08ac092842924a64634c8581d9253d199e98582ad30360f5c54b89ee8b8f31fcbb4930a8b77189c10c933a8a4710741e7c3df03290dd6c6f98d51cbd0ac6329880f07d60dd440d9415056227c21bac3eb101e17ecb044187819212440c340af848a02ba1b6c7d311110d964078e911111061e03980c9030e06440694195af72052a0c8c81f083a0f7cc6f97bb030a064c6928e36830f01cc0c380c8815f203c11585950cda215c057865d0ccd061e069881f083a0f7cc6f98c708625eec30d860d1282061492899431a4a08e474d80dd2e71052e94084310b8e16ec9b640d381a6061c0c8841d103e06543c3860903a6097461e814b2542089c1eb86471e925eec5698ad5030a4b620cac22509ae191c20e819504ba0d941f6925132724cdc4ca88511c8217c4b92419598a242647a485490a6e0f744454191830e034c58f8b1b18ea3954c218b0e830f10741ef991301a6635472a40d3830e034c1b683cf038e10748d18deb1872310cc178daf1282186cc62418781a60f7c20e92cb0a45034e1b6885704563c540ca80d3079e071c32891a31872037420b40d386da20241e781c707be10749658b19163a2c7c0e4881f10ae08ac78a83890ca20fccc6384312f76186c426893f128206140c88187265e49441e9976b04720dac1ba8dfb01a60eeca0296df124a0a6c184920911290db61b6822b09be138c3738c7889c70ab4c0d8d9f14f6310a26fc41d07be637c9658eb886db138c1b694bf18f10db620e83cf038e1944422836d25220ab4c9c956313e227dc2f8927525a221a433b84df0a6e08cc0c2888b03a60974c66488b98d630a4a0f8c5a8b5f2c0463b44e3b1be124475c43cf89ae) (ReplayFast.packedGroup 6 0x2ecc5ae8a1d155a08ac336819b02562f220cdc6010ae6114c97287ff105e608c0ac412b832604aa0c7c80f245e42cc5ae8655110e06141ef8bf30b2a08ac3368bf1031e5bdc5ea872f0ea22e942149559074644a20c7c80f25ca2f24095c5f51151038e7608c7b07be038c719967318f62d5459099490ca62ca4596860102064edc21b81c703862e8c6e2893f1282251432b8e7f00de1c8c4b792511186271ca1d8573098226cc1198eab08da1864a1a40e398f62d5444383df0ca62cac5978ebf020610dc0e3894124ea37bc6ff822b085246841829559108618dc1bb886913ce1d1c4c040d3819201cc06980e30256063c0cd82351a4a061440d8245247a34940c2881b083a60fc3238d671106383a122cd25030a48f4c1f8ba6846b063c5aa822530aa264c94a932b0f81066e0c7819b1a4a061440d823510361c7c20e86471ace220c62a42358e3e2d420cdc18f16aa191c11280d930aa26549289519092231420c7c18f11162c3c72a418f831e48f47398e54831f10740c78d25033606141e7418f9caa635463a412b81c6034c0648073031e0914158812b083a61346a2841d0c8e38441ec983f305e03e40c289471c9648ec96889a11c8504ae11a82b102562eec5818bb08257107432388452ac60ab4c0d99390be22e9c5c593cb02562ea2158c245046a37b4444835f05621074c2683b9272e392c6d59855253249f2158c41d0c8e0ac45dd878717290ac63238665108a558c94882ad327216dc4f88b8d171e548c110909909b2259211ac41d092261346a28c56831f038c03980c901a609140c7984d176a397a0c7c18f1bda28cc444823506be0ac4167c0d9082d0ac674d82ad1b6d08d611a8bea84ef17ec407993a831f063c1ba82b0848b2d54122822530aa1f044c98221252a4a4472c42459d72194c72a93972616606c4f883d7063a38b2071c0d3019201cc07182cf03a6215c13b82451a4a06a40d7819084ef0b3c5aa841d23463acc1e39933020209dc112855101f261bc1ec8dd084ef107440f8e2d1d4a60bc49f92952aaa220c75b40e381a6032403980e307860db413b43cdb0aa1ccc4a88995088a061493a98e70b650ee64fb89f925a22524c2a83cc86db0db420e881f0c8e08ac2148eb3326610f41dc84e31b5e0f64c17861b108624fc4a3875b265e4b441178675060a16f4996841089c7040407b841d157e38a426485450cee264c4cf896f252a2524944927d0c2e3694a18889b1c310ee608080f7083a191c50b8bdd09922ec46d7982f0c2e24fc4a3896f25a2577c33b8bc70a6e48ec5e9436d883a207c3239291055a49e4c0d928313ee1fa42f892d11d6664cc07b836d077261542e28e1d25ca385a1dccb8b14162ea4264889a86db3acc07b81d3036250840c19359077264da13bc0c900e6034c1e18277083a09bc2149691026e22242488b5b18e215143eb909284ef01cc06480d30786191c929836d04ed0f0e07182cf087a138c20e8eb3309a38dc7578daf07b2328430d860d07863b0a271cbeb30362eb221ec1d3101e06c4a10818326b264dc21f83b98c4a010c0c8c22b0852138a0c7c1910b8d038e5aa80e303a6063c112855130aa26544cf9251129250041129855133e25244c99295083a4a4493e8dc2831f613475c40e396aa038c112985513264a54948849118f1038e0718eb881a7032403980d3031e0ee421e85bf247a191ca3784451a4a061430887330d424b1c58192511c462654c1989a11c351a86441872a8c232ef45818bb28b7f0ee421e8e612e7e34940c284e7882a2e64bd3982e887b10f43238d25030a212443d925130661e2a21ece6119022fb41108d25030a1b7cc4a85f512823a0c92898332a9a3a721dccb5508ea3aec72d82210f81063e06480d3031e1a842df81d309ce191c03988890f420ee421e822116061f0471f8e230e7e494493a92c70c224aba39fc9950b8a2e6c715443d8c8e17ec733843d1c9a61544a887c10e6626540c2861b088a49d4bc58866887b10f41af8dac887b5db44a392d11736171472943b983ba191c1c481b128420fb46f684450e663a8c726884b044210543ad8df50e7e10f449f894128124ab4499925124ea035496383b910d11cfe14897d926c639c44ca93348e67036499298548e5739947dd8e1289cf17ec5f98bbd109608845818bb31bda2f54273978f0e6516fe06480d3031e1a8439586470b7e203c1b2881d32864b940c2866123662122395cbf3177a63445ae46a181a6063c06486a117da398476386530e5637b474e80d928111a86069818f01922fb46408ec70ca63984110872b312a2504928954d258e1396ca88e9c87f33e444204217882a212c110865328121d6c5cc8433019e035449f89411266494493a821707f24f2c4668868831f034c064807316aa11d475d8ec11cb603642a891ab28b103e694d985481a7032403980d3031e03e2271d90b295d063e441818f03a634940d484e50c8e1a84a37804d015e09142fd99330202138c1158b411e991a86a378d25009a09141158a1d1e991396692818f0352074ca37804d048a08ac59c8f4c831f51bc692804d015e0914be493b5282e494a0acc5951016196c8e198dc8257061444d40f980e60324069888902560564350855101b203e40e986510bf661544a88995133e0614928896924ea2524aa694010c32))) (q (q (ReplayFast.packedGroup 6 0x1714c2a8d651aea5cec6b6421f8f3235d42a285c5133e2524bb68d3507de41f210ecd55083a0f3492295631a961fa42f892e51a91041e06980072c8261240c782170c8e061c6b39841083a0f640834187970e2e14c0d8b7a8213061c12081088257106c50740d3800e5904135807302560ab45aa821f01a6087459140d39af635dc06991a72521087e6be8ebb043b086c167412b843a087c158880f0256191c930995726422d6c11f855125ca319a10fc21d021208dc4078235046e17ecc6f8109043e2d3497283cd183108de26f8c1a843b0874158831d0c8e08dc5f9924311d60614ca18ea2846f203c10d823725ca4fcc5ae87c118d10c767638c8108362fb432988eb09ca2762158c21b16aa0ac4167c7c104490ac69f98c74843b35f40848b8718460d9410e871e855b0fb4304880f036237b4a10820d296e0fe20c6d7d31c71061e0c681868483090411a8245b036304a120cc23321e3552085c09f0e3a5284085423f846e4e0c643961518b908de93092f10cc108d62488c2084430f7c1b7421f982e17c4c18421d830a650c6b6412b8256086c92683df1712320210bcd511b0e606c6c241c3b03635920d5cd6d3036352a0ccc1af1311065620395530819063e6a78d813036360a0c6c18f031a655c0e2996d1c7d063e930951d2fa6312a0c6d7d31891061e9f9967082b3637c6c3412ba7e631fa084cc1d073e360a071c0c91b6903666bb97d31c59034e1128475271235da064c54f1bc1001e069888501a6032403980e304be04243bf8533000e036409581871ce63844c1f83d902b1061e7338e3f07b2139c0acd6ad030a20cc917412b8212001c06c812b309a194c0ac81dd042d056612f877f0a6619540e996bd01b218045738aeb1c2630cc11f83d912825ab41a19251106616ec129412b8256061cc0d8ba682572ef49f08bb28213001c0848b27164a3964760966f186504265aa800703ba613410b8e5a81c701cc06480d3000e038c084812b02b239cc62b98d90a46223c70841599cce321c11083df03921054216893f1282250c997925126261584aa6930d1c7e3a8ca798e8682572fcc5dd98d516b5042606980e300e603240038109110e001c095984d02b1061ebcf83d482b3085c62c412b800e637c0ac812b2f3e06aa095c6531c2604ac1ef81930fd210dc326894082b3203c9178185025621849e5412b95ca399457483df273a39340e192e51c89042606988870192194c0848b5d16a253fc5ac4109b1be2ef41b88bf081c701cc06480d3000e038c63c81871d81038e069888700e603245aa80d3000e038cc6f810881c701cc06480d3000e038a084c21718a1038e0398e5b18f60dc475f4007a5f2001a06cc1b128d9001e071800701b2221c0958595045605640848c83189210741ec982f1b5e32844a0861b108631c4928975b2a9a319a084c18d31b20424710418db1b20634af995111c31063671d86131c5105665ad98d9176104ae407884d245d038e97c888716aa001c07181c70213194416740e396aa001c06c8c791d7a184caf98ea92a2239f206cd84d000d03564a48ab6819f132c038c429026e391c2954007a5f2038c095818f00e2321c00388871909001e3298c4b147628e451e8655155a165411586010cda040c634819b18be156479c893f128203544b7925124ea116c0c2818d033248bc3f487ff10ca219c0ac874b0e92186c42188470db608e4bad89a9019e31cc0038109286103565568a3b0ca6040c634819b18be15642ca865510161e146258a39147a180449f894112de494493a941308b608cc9b7823710d21fa435c87ed01aa033c10e8749245e509400a81790bce0654236848318e6147c36d810927fd01c6071818f0256221c556822b0cda01c45a38e3f03260f9421b8ba3128201ec9288e870466066c06c8ea280e308ac33683df00e208d40c9821f048a65240c983df0ca619543008437276e22a40818ba3127e25042dc8dbb00de25bc928845b0e4608ccb5b813d32f108d63298e3d0206388a10fc1c907be087c750959b1d09087e32988a9020617d47384071955a01c491d97c9033501c626b83df00e2064c5648ac51c7a070c70d407187be16bc40581c907be195455685950c0248bc85994252f92111400a817302f21e142f3819508da120c36d80711d0a38f403d85f5261a652446e407187be194c21b88a91282250c2fa925124ea504c9898e1b15ee2bec4d9936f10d21fc43f681e1043e01c20c7c887101e04ac32a8aad0b2a08ac300866d031e321c51d8c850ca6040c634880b0f0a0ab41eb823504810ab66428653020631a421b894124ea37bc2cf8c40846b2104c0b87111e6a05620c7c80f21661114917818507be07240c78ec9046a3a8c06c855328a25ea211acb47101e195430092e51d0e01ec2ac970b327a040423797491d69063e1ef880f245e061411a818f048b3a8406c994a831f194c08193b7086e36ec4a0894307d649449898233031e078211ac80f245e061497283df276e10dc4548941128617d492893131b6608cc0f083eb031f050cb56412b910e063c5f98bf116ba2ecc1f2812b17aa1cbc5d287510326287418282350bea2f242d7865528ca10a4556859504561804336922f284a56040bc84110fee10bc42d91c3262254dc23c92390df108d60c9865326aa4b2430d86e08257) (ReplayFast.packedGroup 6 0x21ae8568867862a4372430c20703e6179a427c013001602aa426c66d32c52126a0b825a908f4784532481d880a1f941c3478b81621e2a40dc047009e1442031c13900c647e23ffc02901091fe605480ad0c12640a3fbc7290355018e03181388fe33d0479485a11de51fbe28989908ccf1bbc41f86668967017c01e816309651fb636e86e521d91f06102908c8f7b121423347bb8dca3ec4b0647b9851645223c8c03d02c2662a105c20b0f211e2e014813d0f151ede361803b057a015c244985d2bfd1e5602a814102211e4e24682248f2312d4397998d01591e2eb0088ad01c1056e02d815a8dbf12d436f42e580be0b943974787805202c4c31972f01c11d76102826e8eb700b4aa1831c8eb305a419780fa8e9732f429b8cbe8dbf1ef436f474996c21544654473f8f6e5212399c7d5096a1b6a259d98b015212ccb89472f807a058cb18472b92a62f4238fcaab12091c463d196048dc31b4419690d88d7302c409f86b882b7056c05446df8dd20bc49e246b9890e1ae236dc16d0b1d1ae626e86b523c51aa6367947a8d432d845fb807b194d199e41698ae81bf02c409e80de8cc300f4b744653882a1074675436986220da2328ce6d1cea152c745464d9a0a33e429a8d0e8c8f552ca8692c28c2310645be45c78c9e604a2e2c5c5198a34043ab8d1e8b8b171461f87551a0517163a994dc8b7f1ac4cbd45bd81ae03745e945bb8d2a1a8c3bb45b784c6027c2bf96a08b5f59542fb8655112d167e346908c8ac33f7485c831322010516846814520ad148e7ee90b9063244a228fd7950b01146e2fe93f7335a57a2273c56709965e649a444e5a18e0e2c88d44e382fa376a0ccd0c91fe20c4c88641598332056226fc4272ddd1366110821488eb05e4abf445b8a722f9221ec22b1e9910be01c87f8885b07e483043f980160fe2212d2eb23cd105e20e955488230d5c07d43f9899e52c2069d3af01a50f56a549970879f14dc43c43cd8072224a1e4ceeb2af10f1e406926e8787216cba243b9826e5c321cfc65f2a1d0dd60788d2a86e300bc582436f8d6a2b8a1b6c7a7231d086e364821a86cb176456641038882040a18ec02d29810b3e27094e08563216479a424590425232120c32d32f908fe0178a88833317f40cc42398092647211bd64b070108d634898fe84675e74a234225858a5f92110c5df1b29087e05a87b8843b1adcaf5421b8faa5efa10bc06f1f49070e3359756835f470c3c99746835714647d9419da7ee541a0cdd1ff2165064e0d98988831f3e947cb418d92e610920c3c3e503c105662ba991b099e48ec22985750352623a0a4c1d304ba4a8496c41038d2e1aa40ce40e38882110c67e40d3a30a4d32064c41d1d3d001e0648887000d01ce341914e800f0324039800701a6612432a992b01c6221410b40e381c6221432a992b1b12354c40f841d1b5e60bc30d860d127e4a54aaa8d730206061c1e483570a35040e131972881c71954c95860110be038c3f492871aaa0f64081818710660562081c6530caa040c21b89e1035624fc4a089430c36185c4b7925124ea504c9d4823910ca061406687472caa48ec22281491ac90566131907881c7194c42f86550cd248bc8598185088a038c0c381030cce06ac6aa845307b2070c21b893f1282250c4b7925124ea4ea42dd823326de116c06688690e8e05260a493df1ae905262ac846f2862147409e87a30925038e91781af030a42cc32a95e104c64e1c95881ab23ce535c34a875122d641d482e90ab0cce0e4c6aa40d9a46a066a069d8490192221400380d9042e001c06c807301c635546118d8907b2064c3298437115225042fa925124ea504c6b2936f0fd24b94069410981424862071c245184263646a940d9800e03646c28159183d036600380c900e6203c917818501b2148cc258c2081b306144078c231b120f7c32988a9086e17d44a08d6524a249d4972936f01a73d2c4344073819222140038073309235ecc268d7c8193034c441800701a601cc06480d901c6086c084411d823a5c72084c88b0c8e35546c383d930822e1c08483591a8d04266928185086e25044a3925125a208cc50a80dd1aca60cc6b640e39a4a0614071818d083634940c2995a81c7353cc1f8d8281b3032406c8647044a038c6be841d044a191c6bc8d4d0a9e3a5cc1740c9821203240a4821b1a4a061491e818f043a207c11097ba843b48f46928185083a063a0a4c149043734940c2969a829334940c2923d031e052438f8c1e829334940c2881b07d651bc22281b3247a17ecaa2865d0b2a191c40483670e3e289460a814908e64664a2f94d718325e54420854f0bca208c9888677230a47b44ca8c11241651440908b52831f1c7c61140c98212191c112818f043a086c20d899b019249f46e0421d9af235f4696854f083a3a5c93e418f82120894323818f08364df410e80c91d7e4c8429990771c1639ea064c6470192089210ecc7b232e31da0c7c2250c8e35e46be854f083a4ada084c109031e106c6928185247a656c9f98c80831f48f469281851b06148c60e41099aee106cc708eba820f18340a540f980f23da2069d641000e01cc069810730920424135818f1eba061c323821d1aa636241ec841d307e60bc07c8185128e35ac91d92d11342358a10ec6470c1208741ec981b043e10dc4a392d11342)) (q (ReplayFast.packedGroup 6 0x2ffa2d2c80b0b492e0e32d95e88f574e6466b47878a721e1c3c489c10f55046e094811a970320e4c93411d823a03dc2b68eea96fb18cc3169537275d2de60038cda96df17f44da958b22e657a25afd0e3226a0b147c74b5d9e064b342c94b5b888210fc25c4b5981225b725abc08d25a52d4e1de817d07692d465a885e308fe26fa5a8d1ad0a6218e44244b4d825e04d49a84b478fd20eda58ec60516392c8e5919926968b153c6544b39967232ba5a1c3ad2f852d066828d210ea2348a59fc69507052cf63f196f49677348c64e98071815109e0e684272632364259cccb517ee601c6444b378a86156c5b64b3587063c0a599c1b10bfa203c5938b2f2fb21794c674b2f877a2cbc1db4b31af3a5b52212c3a7084a16ca597c3a72da12cb639a879e965700549af4b29835a2ca41064a95826a2a52594c041007e0ef23c9c1ad0f252b0e03e8ac2952b11fc54a412d8c121c74a908099011e009409684d328e52c9e0d883ed101e50846f691e707792c9613f9380964720a49a24b21824e37c258fc2270dcd2c7641193e496370fac14888092cb256ec3f1922c853320241f5885310aa56ec4eb829927a11e4e14b83bc8f0f14e470146678f4e1e4a259c13d0f0d0b8617084b285c70b8c3334b0f8dba2c3a217c395085d2b763c1957a8d17001c56e4651857a1a2a29ac6510a69037e01480de8e231ac438845c38c0a170a474d7031351198616e88e8829f053c330479185e61e421b2c5df06c91aa628286a882071aac081424590a609123c2c5d70f090a3ec0a828e9633006c9124b13858a4d4a100c03f04012c3e3d192e296175314a4a438f87120e3a2afc0570abd2c1615889d710812c0e09b80f729592c0642d94e287ab074cbec81a7035a52b41ea4afb8d1a425a572c41f15c92b3e20f8ace95bf4b448ba985515be3452534c00714d12be60038c9e95ef001c6754aeb800e3472574c00719312b9e313934695cb10cc567c93f159e2f1494a860f0c1a59b2571c0071a452b862488c0a95bf37b468141b38c82359a08fc1b30bf2047a56acad50d4201f45ff4add87be0f645fd414b883221441f2819702952b6e4288dae95b32ad45fc46498fd2192256bd72d27292b560ee80790d412b4e0038d0c959b001c68f4ac9800e32724b6c41912d92b1e37f8bf6958b1bfc7b1479d8c1e21a2159c79d05652b0602e806123992afe4428d1e89bf183426f4abd87be4d6a546d8df15192aee3a99036957315e42864ab7a9b20a32559c65532552ac60038ce2955f001c6474aab800e2d9a554c00716bd2a9e0038c90902f001c5b445af8c0619540d888170b5d2a8e5858fc6953f3a4c286495b8dfe256cb4b451f8b2a147a06cc66901b12a7603e8f6e95335584b3e418d831a51f254bc78918052a460038a9095273f142e34a91b09a348207cc3e701f1184620f86108b8f1d442e34a8f9a462a36c6a8ce8928704940b84077838a107c2198943262601dcb5a4a898a5e14b42e786230d0928f651e900a94cf001c51fccb5309a32ca51ec13d1fa1285e35887928eb313fc3ac48dd91ba285a07dd18501f528ee3958be894730e841f84a35a0220c4c8044a1194223d42519c24b04d10dbe017836e944b001c5334a1f872e449250ec6f3098114d67378e811d3214d47564a1ba20a410c2d0910e942f453c7cb848b2289284e9d787e723091946aee865094233e241898f76941f442418990c4941b01041534a0b815a4f743028061097127fe0eb988a8f071104221878293df12bc02187251fc2576411a49ed817a4cc24f5c24906a9278e7da8fe90b423fca4f0c5d90425277e78b94911db903ee00e918b01f527668628fed062644224ead0bf22060c4c7f349bdaf0a3efa4bdc97b1ed526ceb4294bc9353002400980f48d170c543454327817a0c9ca8449a780f63daa4d2d1072b6e3faa4d0c32b2a11266e242858e93130574846498382de42324bfc343228124ee0b2908c8d171a2c47b893a92f73efc09e8ffc907f001c5b9483580ba46d2413caf520291fe641388350ff120b6416883f33161fe69a287f892d70c4407a45a78c4e169a3ffc0570ffd056e02086df096a1634054815b301125a67ea8fdd05823d424b3cf6b1f7e050c8444965859a0b1487049618bf6181448749598c4a27524a9c62528d525460038c08927b189ca5a493984d624d60e9825a9253001c6584927800e346248fc26f04ad241e135859e91e309ac9c948ed8d9647d2475cf891f360c5c7a847b58f6a3c7a474c161007a5b0a473d10122520c5485c48e587324552471d5bb0701238647099a321c1238647082bd31de42e2470cf7705763e3245ec1652725223e44788bd224e0aec86248dfa1920c5488648dd91ba451c2468f9491bb121c2448f989137226c8ab48d982c202b2466cf771f360c547c4438d919a42dc1c6903c919b0e2c1cb9044837705e40f881ba917b22f4447487990f24542464c8c9218a3ddc16690b89193232416382c91f31232689382cb1f1922fe88190bf062a450245ec2c3057e42e244bc89716f122b68118fad06324022454d0bf22820c647f3486b90d643ba44dd0c5062a442244bc897057e0b147bb4899a0120c548084897a18a3e6415e90ec91271654a31488fa1da42b416490e09117454486183191fd521ee8608315220921e688383152185) (ReplayFast.packedGroup 6 0x217c56894ed1332271c4c99295003229d42a7800701ee004422180230d561104b47811b14b614c43c081e501da290c06c91a3311a295a081c11b0f05038e053801f1111029e5188018803f15c400cc01914d2221c00f4019803e065c0f3801901c6040c5034019832e17cc0f081e72e86038c4cf88c7003e078c111810301ee110c2209711020219bc0088019014e10fc1368a7d00f6155c0f48d97028e3db453f87cb09c23dc20f3c1e1003e078c0cb80f70886110457e8a210aae561c4cf88c72e22040499341e183c2007c4418b4883c3007c07b843f000e0784a8a8a7083c3001c0f0859d15a1078600f81e1110628620f0c00714ba078400f81e702062a0a0f3c1970cde088c0088019003e078c053843f03ce01ec2238f6d020609b20f3c007003e296c0f1c0f7087e078a0f0c19701c717cc20f956f0f2e27dc43e87811dd6038c29981010b8219e20cbc223032d007e111801f032f001c5114187832e061a00fc223087e0044011801f0032079c0f08185000e29b41998a630a2e1804302826f014e296c03d8f6d106216847ba4517800e145c534849114e9145e0f3800714da145c52e8553110a297453686a50d2e29c43ba8de68a2f088c07b801100461aac2208bd723962c0c132445b90122222199c1e7044610fc2ce85fb155a29842d98ad1066629743f489950ea25cca0f3c0071409078611180f7087e0044011869f0d2e00640f380a5000e29b452383e700f20784989899706662ab4b9a81b714b61c94562433394d2273c2f9855b0ce5079e11180f7002200640f3806f014e18143918b5b0a6615a453489cf1b19079e003822301ee10fc0088023003e0064536833304de2ab4b9a81b714c6296c03d855907be07247b081e70ac62972199c22301ee10fc0088023003e00641998aad0c022f5cb9a81b714c6297481a8a5a866729b453489cf0be64c54a8f422388b60ccc30480f7000e29c41118bd7110e29745368a9314e9088e1118a6888b7001c442845b14d2217c5218ad129f229d222dc88514d2273c42f80f7000e116c53a433381ee0ccc12f89cf14d2001c53a822308b72b442f593a11d66295a111c011003e0064011800714ea107421f9563303617ac111942114c50cce13586830f060d1c7754243870e0eda117d8810ced088e0038a5283d303dc2b287991dd5071619995a101b10636567937a83170f9c086c5eb0c8219d44cf894918c1036600380d9083a332206ac0d5133d036628b8cbf045e330c2c380d90afe160c2bc8cbb198a32f46648c3f08b61e2429c40d9845e330c28b8cbf048630fc2c3813b149e29345248a4b0bea5784133888717f2322c66281c5199221140c68789300a32e443e93b9127e23544fa8619044625c4290851d021a16e42378cbb01b22ea41ef927d2592062c0f445f5845e330c443822f1986090c61f885f0ef617148a845399b262ea228bc22f19862b641178cc30b0e090c3098cc9198a220464586150a2e1d1c29c87812cd6587229cc4cb2892161a28bc22f1986090c2c3856f1102322c3098c3f0c02332428b8615263617d4bef815131b614e48e54615987e217c3bd85c52d61184e11788871985090e1178cc3335e090c65f822f1986184c65c8cc90c8e322c29985870a2e152c65e95e117f217d42c3822f198657845fc8243197e184c65c8cc90c8e322c61f93eb2fde14e6236878127721854a6745178b0e187465d8263283e2fe447983e732d21e04b6b4243845e330c61f86131972332442286471916161c5278a4b110e331429c853f0f1232f465d887d01b257844fb8ba917f249542c885ef0486145ca6746479bd2161a309c22f1986161c3098c8b04c2220430e8cbf0a7e66ba309d9af187e161c3098cbd0a96191c5fc82630c39184e2c395e1162e2fe2117c613157a08bc6648b052ac617ac2f98ba90e962fe2582ccc90c262af41178b052ac6161c2f985f117f239ac65d4b058b0e33142a78555197a362c65d49db93b649f255ecdf30a66150c2a78555157a32fc65e8cbb1916132ca6198330f022ea46f28cc8957b161c2a1854f0aaa32fc65e8d9d19752ad62f98679157a267a498c3eb1609184e6648587149e292c309893119161244c218bf8926324c4c038bf89263184c498964d045d24c691e8b9e8c27207c65b858714965e845fc86130bd617c45d48cbb2df632f4321858730364c844988c8a8c27161c30989310cf253dc645493184ba24c2309c6452d91161e55a8cc30c262d8c2c38c8b19924ca44c99855305a2eb465e8cbb0ab65f546624b9fa9f22ea22c3ccc90c2604dc55a8b9f13264a549cb858719712e7e55a8cc30c262d8cc2a982d197a544465d4ab5999230fc4228ab5318e2fe2309cb9f197e2d8c4438cc519922ad43098bf8973f32fc5b18cc30a8a33245d68993252a10749488b9f1bed2eb6a769459305a61545d4822f197660cc65e474b997e292c2a2853d0e962d8cb7d8cba975724fc4a3896f25a257d25d4c00719812e9e24e84ad0bcd2e96493875517312e8e5cb8b990a722e760038d089733001c67f4b978a86153c0038cfa90231974408938f08ba1b625cac65d2e3d2e3e0038a6a94a3001c5284a45800e29125c6c7a70f4a435c87d82bd1f4d2e2e07484cf29152e260038c88970f05bc3418f54970b1a34b1a442587521092405c5f30be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b6a504c31114112f1e1889204977b0c4469d4bbb86225be24f2c31113c927ee18889fa97730c4495c4bb7862230925dac31125ed2ec61889236975f0c44a424bad862248ca3bcc3110ef12ea618890d893a30c444e84b9f862266425bec31133292dce188922a96c70c449fb4b5b8622598a11bc311046d2d5ea5580d896a30c44bee4b4d8622568a38dc3110e351d06188874096930c44a9d45ad862216b25a3d74101b12cc618896d8960b0c44b824afd8622552256cc3112df92b4618894b281cf039c06c4ac5862258da55ec3112bed2ab618895ae953f0c44b114a99aa4a0362549d63301b12a0e18894c694ff0c44acc4a7d86225652534c3112a7926e61888fc892f30c448ee474386221d0a4a8c31113711ab635680d88ec71d8c06c47618ec20362198c33101b10cb619680d885270a4c06c429b85360362154c31105510cae19580d8865f0cbc06c40f381e60362194c32901b10c8619080d8864b0c9406c432386460362183c30701b103ae07580d885230a4406c42a386220a8a152c31105490a8618882a086b70d6c06c476b8ed603623bdc3110ef51df6188877c81fb0c4407e430f86220c3a3b8c77101b11dbe3b780d8852b0a5406c429d853a03623bbc3110eed0d8e1b180d886130c2406c4773ac1e03622dbc77301b1168e0038d12884f249c41f842712a2001c690888531be2b32213c927000e34845348885159a57840038d0104c6180455983ed1a26109c0c281ad0b6e33d4a9698e912f1109e0038b8f13ae326c1f6864f294e0834494809f25220f7467a89f1084e111c2f6870b06d62d1c2d140f181e2036253ac0071a4129ce31a862f0c7602ecace81eb041929ae8d180d894d329a444280071a422b34c0d819694d31b9c4938197000e0ccc69040f5935203d443e80bd08191b9e0038d21032306440038a6b193629a45b989d7032e086600392fb0dce08646734a6994d222243048acd03a6001c53592f919ce194ca4f89f9129249f465883ef14e208440cb92cd222129c60e983e929f608445ab81a7160629bec7c802494d3001c4428d1914da264c94a92fb272e339a0c8c0071936097c444819101b2468c0038c9b04be346412e8ce7107e4a145364191800e326c12f8d1904ba20fc536899f12920644673841908650646003825f1a32097441f8a6d133e252430481d310ae29a469b8197030653ec0c84a6d800e45d4c2a982d1a263404c198cf494d309741b44a6391e62986503884094bb05840f54a5ba1ce3e4c89d913f0d1e450252bd2c119a9294e5af82c1059a43d2528c68d20b9293e0038b608fdf47c43f74a4d8302100cb4a837e94973cac1464a49a8065702008c01116f9291e00896ce948700445a64a4180222d4251dc011317904b6008812c9463004459843d580220f5214cc011053124c600889309447004454c4a138022284a07dc01101f5139e00884e6909b00444264849802221220acc01102b1034e00880d2829300440a441af802206ba264c01109910646008819093d300444f449e78022279a13bc01104ed1e160088784944300449ab4a1980223a4a503c0112621281600894ae887b004421e49db8022505a4ebc0113085088600882208467004411949cf8022528a4dfc011311d26660088d9a81cf004407348f38022275a472c0112cfd23560089456918f0044ae7487d8022482a261c01109851c4e00887128f5700449d7479980224aca3cbc01124ad1e0e00893508eeb00449ae47698022470a3a5c011137d1cae008918a8d5b00448c246ab80221ab2012c01100491a967cb87a71f311a7e34c97868d2f172c2ec82148cef0b2c82a46758cea0b24b9b4675a15a0b0c85c44d98022058407784d88ce714440b485088c8f0584bd745b380222a7a1fec3891e06164c8b5861d009a0ff42d981d3037217942e9930125aa196c77896e28beb178c2e993d88b67164c30e80090b6654fa1fec59307122d74781861d008a071420185df0ce664641fe86550c8d0ff61c48b5d1e06164c30e8045038a0ff402680090bea54fc0e285d3067206e4980964108710c1618280d88ce70e2431185930c3a01342e992d50c8f16cc0dc461d8712164c781817d0bea06d230ac33b0389184e47290c28beb16cc2c945d1800e324a2e0c4850e4916ce0f6931e849b00442f3884d049a46da2c3c6cd305115c630488408acb0cac16a96208a7715c42b285870a76151474c4587947615c65ec85710a86151c5e7457197b22f2c2ad8e8a8acb3ab439585511d1914e62e885e1097e13dc2604521a80a2c0a28bc011163a495a221c03f2f95110634690a4887f1da406c41e583ca2944003981b14e50d662f983e52179086610c8b7e86af001c52a41e583ca079e0038a6e83cb0794528800703ce29cc5208333883e2b3cc1741e5800e09f413f81e514aa08ac7fd41e594a22b6c0f24223a5ae5fca0f3c1e503ce28920f4c35701b1079e52880073036221453741e5800e29ca0f1d97513e50786ba780d8832f001c66b41478c4a559a061c01104fa030a081d2292dfe1f9443b40f7910a001c66a40ed839a106c2f589da81c756ec7e498f50549029e64d8c09300e3482011cccb199a214421187aa803f13fc4de401986b20362008c01901ee007c2b386ab0022008c081401f814e29a4071800714ba007c0038a6d0a9e) (q (ReplayFast.packedGroup 6 0x30ae28787432b41309e25e84b900c246e2612cf171e6e0c547844c239dde3c3c10e8f309843472459583c8983301f472b4c098cea3df25f6c181076d2ece2db850c971f1cc405a830280cb02e4032802493772d544dd8beb198e2fb24f0c5cb13c127be36489ee96f701647b94b799e8a3d1c2f34ac787de078a53dc3ef0ae1298e68d981b1a3902ae24280aa8813121c01a86b508111c0626e8700932f07e4137440989ba10223adc0070eb513ee27d924084cf001c1334995800e2d2a3bed1ed0d9e1df24b0c0071819256e37f87b292870c1cbfa4831a7361e244fa897124e51ec66678ccd3066334a338cbb3083e2dea262c007199511ce0038ce486eb1b443bb4299861e08ac4244297a28206fe1e290ee830f15e432b810482cf63acbff41558da230720a4c1cb14564eb2084c22b0852555a082c50d0a161b442668776815f02bc0238041020a09842bc8942820b001c33886fb06c20554057804f008e072ca3781670096029c0df826704f200340a48109020a061c40484731326267c4b7929512920a5c14c85d30bca21041eb83a1086a104c329822b2aad0a6614c8ca719f2062c67842998dfe32ac65a846f0f12502c9cd9585020251046524297958e2ffa0a4c6090291061e14c81cb04ce0a5c6068c03180a1e240c34299999a1bfc6514297afb60dd2082c04f008e072c1b080a704ce29ec14b84c519a6301414c8104898b099ca76899f1292061c26287891806041466844c596f204146064187a9da265c98989950e16264c4b7865f0f5e1d1c2888953098a21dc3f495352fc6061cbcd8bfe830f49cc2458c03030e3342084c36102aa02bc027946f0cbe012c0538671008e072c0b381bf04ce344467981090dfe1ebc657874714f60a5c4a98c0714ae335443b83e5208d19c61b08155015e013c02381cb28de059c02580a7037e099c006827902aa197c053946f03961ecc3d887470212254c43b87e9101220c40a486710f123344601928f1a0d19c65bc8c0d251e345a0dfc267138225bc94a86711a3a34240df8cf28ce3272c96889c112de53b468b8d0719e21e24338860b24e511ce1338279052e275c1ba8c0529da301a1bac26712c2099c6848cf3195e04244ad426784ce342429f8cf284cf15542a18cee82cf0d840aa80af009e51bc02381cb00820034004865f04f215dcc3a83750b6612f43a386d10df61c3c391872b054611cc0038653014e10cc4a28947138e4b443d687b3021245d42a18d06821334743c48d08815f0d840aa80af0aee181413381091012059c4bc80a107d64f4a0b3c5770212202413c8167279a145e36882a482132d8c08482a084cf15dc32f82790cda16dc0788c191716256431884cd13b6145c3b9415584ce2222057c0af04f2197c0aa85b701e2059c4a9887706c645ca4b0c80b0cf10a6640597fc82ab02bc13c829902ce2d2432f815482cf197c404815590ee4eac0a3895302aa059c07489db04a510962e5859914c50a66368811986ba0a92057c3610cda243c2ca95170cb6222405784cf01d2046411497f50c7a21bc5c58c09060d02be1b0890f2a2e258444486d704f219b44ed8b8f184630845b18979015e109414c8245269a1cac3af848189022afa610c961100e196c2db80f1184225649a689b49847201cc0189610cb61b5c13c84f7181230844da9709269a0d640088840984300541488a7b2afd30262ca84e92d0613dc4b0827916c625e414c934c971f09e4487865b0dae09dc5b18363054d2cbe34d84cd11a92afe50388929523221c68d4a758df21aaa539cb630a1129b613c80251432013c285483f875a0e84a0246ad8d6a122c589463f860e032a218c5fb0cc50d66410882304331eac356887683c752242b841918bf6203c59783b7077a1c8c212410786aa03fc19240a794ea2e3c0038191107e109c20e8107014e339c10c8c090be64e842f980070c8219146898d1f1a4a06140f193968433001c4eb8c9b29ca18fc320992b1a25029e53a8191107e10740838427000e08641ac8c0907be029c057929d1a250d66003923d1a2619045394219832227f42134107832e001c53a81073036347a083ca750322109c5368197000e4a742188d13159e349464d8185043230240838358843306440cb8a75107e097410c4a73800e17acac48deb193529b61ec8196832329d4539866f1112001c2488c0914da264c994819094e7249c0038a91157d0c461888a7281eb0c4407a470986221c2252ec31114b9307e188906690070c4440140e38622038a60ec31124191a7e188869e98370c44acf40d9b25e03625cacb9501b130669f180d8982f556406c4b3386222cca51dca3b01b12cbe1888b2e946328c406c4c15862251d258dcb1b01b1304e188978883d70c440f5451f8622147a509ca1301b10076188801c93530c444d449ed862227b2608c3111e85303e188962084770c4411d4bf986224b3a2ddc3110b752fc618897aa8a370c4428d4bef8622513a39fc3110e7d171618885c497d30c44ab8419d86220672069c0d301b126064c080d893d327a406c49e793ce03622c0c3110b012f968d080d897bf0c44be34bdd86225912474c31111d12f661888f0697ab0c44c7b4bd3862256725e8c3112a0d2f3e1889650979b0c44a84437586ea03625e5c3112ccd2c661888b1881ff0c4407f4bc98622) (ReplayFast.packedGroup 6 0x3c5c0038074833f1b4419682a5001618d43198bbb066e102a03ac6d1054a009c2ca82cf121e09d479487f11dba3c6c7798bc7087633c465680b302ea01d403f819e876318842ca82cf121e18c42888c72859f0fa441785d50b960ec426082cf0dae2ea41678b0b07630fa416784a91066176451883b1237a0b3c2ca94950ae615dc6364a31859e2d8c5ad43e9946220ec1678a310b2a52542ea85cb18fa2d8c4bc83e905da31ac2608efb0ae609ba63ec2cf146231f42548b0b8b2a525431885d50c42172c585832b0a1d31f616786d70b2a52542ea85d90b9613042bb857305ce26d4b84993718d931ae2ea85cb0aee5c6a518c2cf146216542ea85cb16163cda518c2cf0bae28c4916897894631d1c5184b5b83d226d2518c2cf0bae172c19591f310810b3e5188b5b053a0b3c1d383ad04f20c841968c6b1e1a31d678f91eb1e3531ae51882cf07620eb47f24b5b8b9628c416783ad07620e9c8b186cb16b50b3e5188c6b075e176416791bd0b96175425d8c6f1df50b3e3708c6b0daa2ea463586d5090a3ca479b832b24963b7478b82cf016645ba635cc7518d617542e58a2d065612fc0b0893698f3175c2e5928a98eb3d043108a310b96175463a84bb097e1f546358389090a18cc63c88771df631ee341888898f35b9c42f8ef30ff63ca263bc0071a2931d63708c6b18e716543f881c71e6e497c76e4c71ad4e16543f887b5180928c62ca859b2f6e31ac2ea85cb146212fc25d87d51df605bc6378c710d0609aa638c6350c621764bb2858b026e401cb604c6f82de51a2518c5d50b964e9425c816d146251a477d4a31808218d453f83210c6231bc13c859b011e0094065863306862c0c51896b91e4d31be2ea85cb145a0cac53f84be98d731bc63585750aee18c42ea86210b9631c42888c730dc212fa639c2eb06d131c6637988918d631bc2ba85770baa172c25f82e906d131be318862106560cb42884c6d84de3bea635c6310baa18842e585090a1612ec25c8abd066130160038c0498d3410c189903c9103153c2ad8b6a8b7b22042de8d0298cf317c5a9817d1e06008a632cc6519da155c5b54c658aa215245b44bed830205ec1db48c790fa03044638bed046130367978f2d23d92a5e54b8c0c98c75d440114b318776447c0114a73966229ca626c69b0d223132630cc5923da16048ed886f2445317e1de8c5d8b26008a62cc8750a0e1dea62bc3891e06487c2c94c558f521e9c8ae4c53a2520c5c7ee4c4b8916613c0179984966f312c59b85471a11314638d94d2989b17ec5304c4b966e2dc2161cf991f1a0b0c7c04c49906a0292623d129058643ba622c30f0d261a8c0714c33b1e641e25a6c38917e22d34b87421da116418c8478ffd0f4608725fdc5d90baa166c61945cf8b9e174c0364bc3936e24da44cc89920452efe34690a696cb455c7cd82cd2251198633096c30082071251aca351f5914ee29d8f00967f21bc2c04b218da2012c15249e3a7ae4312440c5bd01b62dd2418c589177e222a3d8c9e3062e286a33cc60126360da2305c2a10546003459f4543807a01141064197883a10d449f8947252a4b440acd2972511049e20f932924f503de39d91da8047001c07b8023191a2b9466d40f7800e336c07b984d19b1008e093802306c2065a093c007024e3364c268cda824f001c5b2854319aa05646678023032e1d9c32f8cdb024e332c214919910ae10e419c992882b30564003985530e6264c4cf8101252a252466d841d272e10d466599330d15150e0118887032d0566011835b032d049e003939713ee4b444288023032e0794c639855305a45d45fd8ccf199a05646694023800e008c5fd860b19aa17cc0938679133e25243458436882f207c20b41278a9e156c2aa8543199e049c5b2460b800e008c5fd8007110a336cc6f8cd8879f10548974127999a36746684023800e311c2628cdb272e27c44fa89f724ea230c4e392d1004633440938b65079e335412f860317ae333caa5888519b10f3e003855b30aa60b4a8f8ccf1c9e3332093c1d3000e09744408b2119aa049c6664023988e13140038cdb272e27c493a87b116ca008c66a80f72bc23112011c789098a001c9cb89f725a221443d081e50a860f3ca768ccf19a65bec0118ccd0c1620c23d8c00719b61e2462384c5272e27dc9688851082a312466a8bc3079e28548ba87b0989322142a38c47098a001c66d939713ea271c3c48cd92ca603240f48ca29787001c5e14c47800e64cc6f58eb325f204045b28cd119aa35bc66d4bc399b219146b346438c862f0a622cccf2a963362093d4d503ca001cc1695cd16ca333c09385670996094c4ff81232b920092621d36b086931066798d1127f6346a61fcd111a4a346a5aecb5316b9294e0378a52965f1a4c5974425905a1092530c82d14c12cce1c4942e964b0e245ae4ac38a7e2b0a356c02f0d5920463b6881082a305448b4406584f601923c9c3e90f25284e1f68b32905b2c940f24785ad7e0792105c27f0fc21aaa0b1c16304150be63b78a1285e30be4416415b85e2056a2eec5dd0f092c662cd8b1896b72c945ad4c3d836e0eea61dd45521412b5609d800715a930e63e681c4986b001c67b4c3380da0092618c3a7160930be8b68bcc8ceb42e43e987cd1192449c8948675063253d47ee4c2d8b263c0c0dc817d2b05))) (q (ReplayFast.packedGroup 6 0x2006b48870d800e194a2a1c7cd06b605141e1c9e1035f1f341b0835b06be221c1e1880f100226e46078311003a2f2c137979327265a5419b8339066a06bcab2870d20c2001c59c43119372221c304835b06be303c400836706c200744d496930a86309447881d312725c4c3138311049627aa49cc35b06c2150c612801d13522f2c304880f0fd20d9c441835f03a65c4c3eb882510f2179c49c8343085222649c99695237206144668141137524e60e98355140a274402294a08a870cdc19c80bd238e2fbc2a183b3149a24e24dcc88706c20d6c4dc81c5066e0ce45a58b93126a1f5c49e4b9384d605125a5c88706c22a8e1ad8a3784de05124dcc35b06be25e43eb850c87871f341ad835f105a26e41e187e501c606bc31d8625105a1f5c2ee870d189a25640a393e728a50f0e1af835b137220b43e68aa3181e28dc62f8c6706760cd405e8045188a00941e18379140e1aac386972095471f5c41687cd06b60d7c286893d12f2317c0e2804d0fa62a8c23485fb0cb621042ee8c2a95470d6c1af860527ce2984410830d01c528de1af835b13720d9c4418361181e317c6128a37008a2f4c32d8aee946f30941b3860913524e4c0fc81ed2e26001c4708a3e9463303c05e8bef18bd19360038cb3309a1932501c41d083634d24f0c361126e0d6a46cc9790a19219e214957c8fff0ed401142cd9eca0b3482d47f18d1a2a8a3dad47f1f72417482f905906720cd47fc8af520a51b6e9e782cb057e3e02103c20703e65c4a358c6e30e0e122c4d689b1129e2294c2780db0ffd191635a86b30d62459a314c2650b3d172e8ab8acb2291165e43390ee8a6f412c875901f22aa430c8199152876343148a3915b209a4144c4f438d82d224da1b7c38d2e2d090e02d8024825b001c337812d169609ac554981b2526008c1568b54825b090c42f80070cde28045a5841d30364a44ab1802313ee17c42f5818325a2205c5aa94591bda22245b5812d0a6e2db2121c645000e10745b38b4b1e922b6cab183dd03a6008c2f885eb16c2205c4a58b54833f001c501408d811a009203ac2cf048601d41748161314e268203ac243065628b40238075033e278484a8a6918f1067e1218a2d1f86067c03a8595059e243c7948ecf0f6a3cc42458c5a8487090c0cf80750b2a0b3c48786310c4214440e3836f0762165c2e585a30c522784602868321021d444428c768c5318842e58595059e243c03a819f048618c428881c706de0ba40b680ad170e5a922e5c5cb0b2a0b3c4878075033e090c31886210a22071c1b785d70c520ba40b680ad2e0e15c2314c04b0b2a0b3c4878075033e090c1d886310c4214440e3836f04f2166c51b816f0b12291c31882430c421654167890f0a22067c0e3836f0762162413c85d50a620d0419d8a308b971654167890f00ea067c12183b10c62188428881c706de172c2c4816d02de18a40258a368c531654167890f00ea067c12183b10c4218c428881c706de172c2c4816f105e05b463845cb8c66165c2ca82cf121e01d40cf824307621b2c17591f50c62188428881c706de09e431a859b0baa15bc2988339068604dc523840d0082012cb5c89e117263b4a2cbc595059e243c0cf8243076218c43108511038e0dbc31485d50bae17642e5858f0b0a529429885970dd251822cbc5cb0bae0b3c2ca890f0486067c31886210a22071c1b780750762163c0b786db0d2e21044448809180a06e48408eff09c23b621d8c5950c62188428881c70fae0dbe7768ee51dd2136c7734243848601d478f424384860f7c03a86e113c2067c2ca8c0484870cb403a85d70b962c845349082833f165c3f8836f07620cb41218951033d090e1b787f12a5e165c03a83b10b32166c12147f186de0ec41968595059e243c318862111b2142c3f887cd10e61dea46ccefb076201d41b786e113c231ba2cbcefb0b2e0cec46c459780ea0dbc37083b113c218d42ea85d70bb2236419c8597066e096cb23873b065a1f245e48b0b910a09a246cc3b106de1654167890f0c6a18cc20787f110e64a321d8c36f0dc201d42ca859b00960ec446c832d16420b5417582b90dc21654167890f1f86059449b81dd09ae3ca47678f311e1e015c6254a378b2a166c46cc697036d0ec613c836f0dc2012c1968b2105aa2364518834306de09e402583b11e4e18d42cd85d9140a5ae2518c6350c6228c246cc2d505d617542eb859706761be21d8c32d160a0e9c31a86331cd259221b7c5950b360dbc1d888d89463032c5fd48d986de1654167890f11b20ea43f848d98b3616641c1836e8cc32f3c19543b180960e9c0de436f9e6e0dbc1d8866105aa5c1c03a82cf1fca1bbc3e994608cc318c43108595059e243c28880750cc2236476e4661866a0b5403a82cf0cc228dc0b596a491b31654167890f13c2001c79487b52ebd10be1ee8ca887d3001c60043b180ea31d21b7c32b145a01d42eb85cb033e29a4420419f80ea1654167890f1e3e1fc478d86d50aca47aa03ac07505ce0cac0238a2b175a3cdc03a832b05ce011c152869318360e840cf88031e2e2794b758a2d0b2a0b3c48787f11e823c6c7798f311dde05d4794842f0072077446c8ece807310ec01c836f331e25320cfc6350c663b3203ac0750b2a166c41997b705ce01d41d88a7d065901d617383ad07420ebc1d8832d033e) (q (ReplayFast.packedGroup 6 0x299c1ad81d3044e06bc348829f13520adc3e989a9112e223c504803d150d0a7e0d7822711061f341af8a67038a0cd438a83ed111d089e1af835b110606bc36886cb06c203d43b287d70c12089c4bc86990d220a7c4f2804b17e206c44cb81a7184e2c0c5338b6505860cd419e82b7126a26a449e85bd06210b0e0ee82c312ca2d945299021320a451a14fc35f06b606bc36a86cb06c203d43b287d703a618244bc86990d2a0ee414f83ed11be0edc2b885e109722cac21e838687730d7c1ad8883035e1b4436a86cb01ea1d943eb81d30c12089c03a89790cda1a4c34880231836182c5ee82a1000e084c25e8009001620ac99182b714ce120c38183b9026e0c3cb938395222e44547ed91190d72404a3b2d3bd044f0d7c1ad81af01ea1b2c36a86d10d321a4c11387570ba6179442083f1053e288c19b859e8eaf4bfca68830f0b3d089e1af835b06c206bc44180f50d961b5436889790d5e1a6434987a10c12074c97d859729a20c3c3eb850d04aa189c11395e90eca096419e87f1291e0c44020878f137e16f6003842f0eae16f4bbc8fe88fe318241f689e517ba083a3b2d2fb06861c34ad94597808e2f345d698a881eb1d941af835b110e0d843fb826d0b2e1f5c07a459780460fc45a640f586be0d6c1b081af0d26165c3b286d1110e1fdc13689790d320a7c3f88803126e051c07a47f18eca06bc1af835b06c21b4444387f704da1b2c4bc87f090075ae44018afa8fef06bc3b286cb0daa0d7c1ad8979110e0d8430487f71836011c1f685710fae17942f084b904d626a492447f7835e1d9436586d106be0d6c4bc888706c21f5c13587f1a9a60ce48458fbf1ffa421c84480070d711d963b2888706c20d6c3e68b928f6b1fc40ff8b2b18c51d963da8765035d1ed63fb88330f691fde443836106b623c40d7836106b602f44b580490fa61b623dac88706c20d6c3da8c5f008a471c47847f198ce2cd401147b5835e221c1b0835b101a23c43f88bcb0f691fc602291c68f6b008cac6836e8f2344947ee912b2252209c8704703a2b63e7c16290f28b2f221c19b859708560fcc1a283430fae1f4c38191272256440489287f120291c0e1ad8361035e0cdc1a187cd0fa60cf435787a10e051e3e877902330c2455a381c26b0d1a40148349861214d165e44381af06be165c1f8880d08560fcc1a28343066e0d841ad826d0d1a1f349c9906f2152401485589e507422e3c81c892120e9165e0d785970e061d961ad83610eca24da2cbc70306b60d7c2cb83ed1835165e1a1833d066e104c0d786af06b61e8444c87d311361f5c43c83ed00461fdc14199890b2d1c0e19b836106b60d7c1f68c3914fa221c4834701912e0f0a37cc27b2c5e266233ad557066e5b7a2a1c8e7181e0c466299100835f0d7c0d786f8843b10dc4a392d1309a37248ba8dc4835f1f5c2a1835b050208740d7836106be19d41f687cd0fa6148c4738a31066a0c444f68c088d670b2c15f8f848ceb150c14081af06b619d43e687d30d6620ac3e987cd0a8608741b3836106b60d7c3d080ad0e021c0c2428a0b13a21e446118ba68e070d843e688870a860a045514701866a53d48be46b3912e0cd446682cb1135150e44387d3043a1ed40d7836106b60d7c38087a12172150c86288330f861f3486590c9218e1acc36e8729161e1c0c4d5898b0f1e14648048343083a42fa464c33706722122086cbeb17e604345aa47b5843a06bc1b0835b06be1c0485c854307da14cc3e187cd04de23243da470192f2303c60882a5004e012c46f826f210e3efc3e187d70fa6423c84487012115237e1f6958f326d23261ad836113520d7c13793dd1eca1f343e9939320b60cd4151c2c520a508761ad835f00460a8c10e88c90506150a464c35f0df1200619c81c48df3001c65a984d0c9b220c65945438fae430a10ec02306b60d7c151854311060d84003864d0df219bc2ab85450f861f343e98801119209ac478908d20ae0ce419a821c91932e6c8ce8c649003001c686981b1a1d1fde1ad90bf0f861f343e98337068610ac86490c5216a22641f987f186da4bb45c746f98046001c441888714c519361af83f111060d843268007110e2dc2326c361000e0774096cb75025a2dda2a1c35b06be0a8c01181af050b150c1ad90b905060a1432687cd11cd19363d0833b06720cd4895901521c201640d5997b0e52449c3e491288a871f5c89243c991be45720d7c1af07b2008a1e1cfd51fe21fdc7f741af910e0f5c2a1836104de0f5c3e681af066e1fc41e181c4835f0f5c2a187cd06b606bc5d481f907860ecc0e288a9149a0ce449a86f92d7106be1ad83d70a860d841af81af054a012cab99936835f0d6c50983d7035e220c3e6835f07860714454827d06760ce419a88e10fae222c46481a7035a54e41e488010c992326c9b81d314050f0e1eb83c28df30f5c3c286090a8606bc1b387cd06c20d6c1af8b01140e1f0c3e988410f321be45d481f311920cd44f688a9111e280a464cc25187220d458e969c8df30f5c3e6835b06be528437c83350fe222fc4648a02927364dc2f2857090031c7495547f186b60d7c152804b1822150c1b087f10c12084c0e9888704d51fc62a18361110e09ba3a2c6230e89150e0d787cd06c20d6c1af8543181e1fc41af835b18220cdc19c8335210a0d7c4008c331405) (ReplayFast.packedGroup 6 0x150e33e867b2f0655f211bc8892332219ca69826903ea64da0c8c0f505d62edc1db86cb0322045411b419185d62edc0c886cb054a25e455e82790a8612141c4800b188a038c3ec87b11351150e006800b00121b6c2d981c70b461d544dc816f279252846028c4507be150a4dccb29210230122d9c5770b6526a6827915f079a4522454c1fb04dd19ce266867283d762940f54677a0fe19dc7b445518aa615444934831836a2e0c0de468b8cbe215c0f281cb009a619c2734243807a02e4121434f82c21b6a176c2ed14190d361a7834d04b119c613480af04dd17262ac951a8b2f158c2658657136a4eeca97850a89071a7434a87ab0ee510be016901f200243aa141c4f900922b42082c105110a221c0038023085e0a0c24185970a7e20ec41796788b2f5784417883b18590a0e2b785790cde04ec213853f218e0a0c1ae8ca9195632cc2e48cb489070cec241442f910a221c0828b63030e2d4419a8a7f0a7e43bc7cd8fef2292455c16286b0820b041436d833b05d60b9c21786830907221c1e1d8fb014d0416082819d8d060512082c887067222b419b88a90db60ae419d8335020a222c0ce8c5527ea1c8c17a88310a4655dc1ec8b0d0ce2156470a4105910a5f7c08286db066a0cec19c82b9115a0514341888b033a31549fa882f0fe21c8c01196790ea6120a0cec8870cde109c09f83c2820b221432b888716c60414341819d05ce1c22224d68304c910be442842f033a11242cb877f110e17144de4597889206742cb8887110a16ecc0c8c5c8b2f11240ce88850f9a16ecc0c802322d63c0a224c19d085e4e4a0cec601085e06746288e950bca112453f949288931a2c3148597062106760ce8885160a221c2dd98212e1e008a217c8850db603d419a842f004611244d485931e0645ac2dd814493531b6c19a8023089203d40a289978d9a0b0a224c0bd14ba2fbc17d882f0b2510be44280f5066e001c19c8335033a2a1453f8b5116c6008c193897b14b62d545ba8b770832112420f8aab132a48fc55442c38e761dda14fc603042907d607a816f03da07cc0fa85e30ba600641ae829f097625e462f429f83da07d462f81f506ba0b0c0b7815d0bc6098c476852f014e099c892816f0586006413185e302ba0d74476852f16a207b4a3080a704ce0e244bc81dd085e135c003829e885f029c5ec91510eaa001c21742c383ea0b0a08ac6950d3a1c92089c4cd103500160898005022925966b0874287270e4c88d47d18fa216324a5c5db097d251eb2f8d2f101e4872490c3bb03c9241e853909f1ee22b2c83448f583724b9452448f1a92a26dc48745b58cb616d246fc63b0c5e18d4313840301fd22761ce90c68d67570c7bf87a30d664172413cb1109ba5c8c89946b18d6a1ac2406c5d50b3229d23bed1ff0ef9200e07a88888fef07ec90f465380ea30ba307c2f30db5183626b8aca8be304ec36d44c7898e1ea43d390da898f434c3d190d4896322742588cdf19d6207c3298023098e33a49488be3250627dc5fe85eb0be24b441f68ce319ba615432181b116ce042c05344c7898e338c441860e898f349491e8185098e2ff2258c4b119c617ac67586530c1a558c4418ce88c1b12c43078ce2896333ac3fb8ceb10062d9c4068ce714aa5bec66e84b10c1a4a244fb92d1142912c62f8880d19ce15544018b6719d6207c32984b12b121e043c48c8f2ece3382406c80316ce33ac40f865314aa220c6748be317fa5bec47a8cdc900733ac40f8653100633a4c0d8be3004637b45fe48039106088a307d175133e2524307976d1949183e111835d16cd088e673855b0446323c26f8cea8447183c6738bfd0be60f7c111460f8c1e338c2f586410ca663b2307c1d319ce156c401899f1292194c21a860f07b22c9c0114803b05a6154a2c8cdd19be60cc674460f886a49f41ec8ca51296008a26fd3210c1e137a3fbc49117f91fc63e982f506d11fae02386cb05511ed636492108f1f2cf4a5c4787a87a181c2fc81b88ecb1634703858e89b32fbc0b284d88eaf21143a887868e83001c59b471593b62812305c2d70c151ac624586b08e07001c65747019bb62e0c90e46db81ea0da236cc3ed0d7309fc007802118791a8688783131fe518467bb8f8b07263e7a081d1990205171627f877a8b7b20aca49453f800e1712241cad30a7e30d2230cc950a8e326a1dcca472da600921b2c25f0c0629c21b0c30f00310d7e02087ea80ff2b544ca8817000e01fc350435ba046136c80e429fa2aa412c0d29144850b168450d83172291089e308962a843b215c3a041d78fae1f3444541af8c7603fa086c26b137903d6443829f01ea06bc349836106b61f34086826f0ead043644181af0d2a1a6407a8227050a1f4c40687cd0db20ee4415883d053e19b4348836106be17640eb8365021a0e1c598804d1892225c533410d835e1a441af86950d3203d411382850fa6220c40687cd0db20ee41b281d707ae1f5c3e1836106b61e842418049008611840e2888b112e0ce410e88ad021a04fc3804483845610a4581979710910ee6add83bd16a6013421e82c38ba659ea142c29f044e0d7c01183f107b20a1214fc22701ea19b444181af0d2a1a441b0835b06be074c533829f00460f641418f0921721f343e9882b106620f486298af0db21b6c5d387b4853f0d7c1b0888301ea)))) (q (q (ReplayFast.packedGroup 6 0x44a41e2897e8a8345443c0915731f61adc7ab43cb86da0454863833f21de0f2c19c910a87970af43f788f70796579a1b6d151022a182c19c90c7022a0cfc87782bd005a00e488581c5017202041b687f122510206b068909114a1cc402b8087010215042ac87ba8c17431c0169151022a1e0401c915731f61adc36e82cb091a1c144d688f931361b6c19c81c50cce02e487782db061f44a41cb830e86db00e40ef830f97de413a172d6b104dd08e618e828b22ae08e48a442e185c244a20cfd6b104d5045608a9023218e00e479b8f3b033e3e6c01e830f0646442c488891311f622441b691510c32182c87782e52d8a0b848ab84a922521adc8a482c900763dea30cc2b905ba2272305cf371e76580415d82bf2252058c8ab436d833e3e6c08a830f0646442c81189111232263c1b69157122622448638f3f204643bc3059600861f1e040cf8f9b022a00f48118039069e0c3c15c82dd05ee4544c7d90ef03561cc48e3910a861f067c7cd81152046431c01c893716fa0d3c30784d722920ae416e912900761b0c87796012c3624141c4839709ca253c82784e30b3a11420cfc1152046431c01c802d061e1b6c5e589370572135c30c819f16fa455c8a486b70dba122ca08984e833f0ae416f90ef2c02241447c894f0472067c8a4904f0d861144022828d0b3a532230cd0230f0200e48a897eb028214640038b6c861f0c8c88580b51222244c48b88fb11720c748ab830f0516452411c9151081314643ca430f8646442c488891311f60c74187915687971b0441b915e861f0b1c89482bd21de3cdc79d82e2833f0ae417a82df047244a48779149072e5a6208ad023218e3fbc0e28409022a3e6c02a813d016200e419a90ef057a580448488a511722a9408781dd047a0626132908c822b06243ea81c5007212d417b8335165604548778aad060a0cdc8a08387079506260e290c722ae062415f830e831306248a491571fde07140cf8f9b0916618c44f91f12c020c3a0cfc1c5066a06248a4843b218e455c35b8fef006602c4138803921de0164b00961b120a0e2447c888d280e05cc30791292cf256342724189a2ae00e430c81891f3612a417992472119062686380390596062444f88a123e223e4b00831d21de0b6c36d418980723fbc09e819f218e0b2c02a86b701622a943fb904f031243bc16d86db0eb5062601980b104e25804b0d8905031222323fbd0c705963fbc55281dd027a01540198039033e1adc0588271009a249487796012c3624141c487f71119249619a81c48c33431c8ab86b71fde00cc0e29129059218647cd830f027a431c89482c90d6e00cc2af961b2906413cb3c8727890a526a30cd129218e00e402184a92d8a43bcb0d83972cf212cea4d904e881309f48118fef01621e0401c9151027e14642598f9b0c32455cc7d84092292010c393912905923ea487782dd112b30845c84727808600e41798c2101ea2f6a30cd0231fde454409f80b1066a43bc7d4860b85762342259d02322a23fbc09f80b122a212cc15e830e8967408c7d4830f866a43ba139c48909ba578cc31403984e62624811893b0072071419a90ef067645748638fef016204ec15e8fa90c1500e630586191f3600e449d8fef1312408c00c835d12f2452426e8489000e12ca01cc03904e718647cd403985722624811893b1fde02c402a80290072455c365898322160c8419a833b12f22d4415290ef22ba4524005804b04e60b04372843b209e44a460f83a122be446c35f81750fb64ffc44a8727124a3ffc18749838072455c15c82fd0d9624ec00c82a5009620bc11b403980de0ae44c490230df60b145b290ef066a442c01c80188c17260c8a8403992f2307c4f2914922be413c2d0803902ea446c1d0860a913b580487747f782e606d21e5c3cb22351b1e1c4889d0fee413a105c6c7041526a61e2914092e3001c6764939a3ce525442e921291a320ec89447ff945e0eb4b3a915e8f1312142458467229118660b5908c8a3b001c680446f84f209f44de4427800e2ddc443866f084e4be4555885108de4a240038b6b25f22aac4f892752a9622145ba446fa5f22aac12f800716ee221c33784270c06280432b8bd7136e5d2c5b688170a661e249cd846f13ea25c428e861901922dfc5b08365004514d62ed866b1e5e650429a47eba452100c20284fa8f63175c406472d9e123ca47778f3d2d963c3a2dac15302c2173a150c16505420e6e16a86da85430a8487685b503be0e6c82645b5854243b42da839b874e0e6a2dac2a121da1cb48ad816507ae01bc222904d0b420a841db89370b6a24e4602472d87520e6e1e091188543011ca978bcf05421fac1548b630572456c34a86af05ce29fc16a91271f321ec43968a83204106961cd81a48e5b451c3d890ed00ae00bc21d91c721da09cc8ab91090e5a02d43ff834522b21fb4b00890523d222344c28b8f02e61f6c1f9838522311ffe1e2913e8f630594845475587da15c233ec48d102d16ce78187fe8b470fbc36d454387d61b6a142c3870d460c3a11bc0f5038a0bac36d8abd16a20a1441d823703210a160e282eb0db625e455c860111a21b2c152800916a20d9c55e883b110a06441888de92c5a14fc2a185a304c607144bc972711d63fbc8af90ef03be0a141608c288b47003400480751652473c0ed953728c1) (q (ReplayFast.packedGroup 6 0x408c2e5814109f24542029cf4f063900ce17382388063423400190ef00620cac863803d0002457419d910b00723cdc79d8347068a408c8a080331066457c01b8687057e0bc48ab4037a18e1b1c1c940318002457400190ef00720d14307803080670f14894400380020d048ae40018002014c019803907350006877805300721b6c0ad80df1f3600048a8803700660bac8ab9177091a058c81181ab1f521a240018b1282c700048a880df1f3600cc1759157091a056c0b194831fdd058e029803302b6037c7cd800122a20bac8bb91570d5a45240278bac82b7037c7cd805300024544019814302823fbc81180471759043e0ef808081bf014c019803901c9014e0009151006600e406f8fef021e014c0a18f9b211a016c8b083432252450419f81be80a700cc0298f9b006e00e41748a4e80a7056c87780330642014c885415b867e043e06f8fef0002454401b80330f0200e481180b10a3204fc5bd90ef021e3e6c02a989d0485043e13c804105b2225206fc32b00650006019803900020c8406f8f9b01cb0ba436d40df8066000419a90ef064200e436d82eb22ae037c8a48283009e1b5c7f7810f0f120392087c03300020c8401c80df22920a0c7f7833521de00dc26b83392046001c3c540e58672520c09e902281bf00cc000832100721b6c1759157066a43bc306803300020c8401c86db05d6455c19a90ef006e5cf43588fee800314cc01b80332216423400082e705d20bac16a91291f36455c87787ed00ae014cb068909121622944c680df01ca452435a816281cb00dc0198039009e1b5c5b191f70f1200ac82781b105c9037e019910b00020ba47cd82d521de00dcb068909114a014c17587ed05ce00e426b85cb09f23fbc0188343204604f410f8aa5047a07743144031935244a2000c731006600e436d832b1fde02cc1808913122e224445780df1f36000401884d7000e0392018d08d0072037c7cd873100661b6c1958fef01660c0448989af0d0600dcaf28f550e66452424291570d6a40aa000c0370072000401880352bfe413c8a490ef0952587a06fc731006600e436d832b1fde02cc1808917115e014c877833f2046001c06f4053806e00cc1958b0701663fba01bc033057200e40c48041006e408c13c908d033e043c0298059014a43bc0f9833d0e95043e01b902300660ae40c481151fde043c09f9151211a00e436d83212216244448b88b90162067c11e81170a2a081c07a804104f200e4137875d0b1616340f9815b011e1d2c8ab833d188d081e01b902300660ae40c481151fde043c09f96b0833f00dc81180330572062408a8fef021e04fc8468039033d043e84682b90072062436d8037204600cc190910b1222245c45c81151fde02c4103989d021e146411e819e840f00dc8118033057200e40c4908d00823cdc79d805300b2029410390ee831300cc143818904870c84885418980660ae401b902304860a1c7cd8fef005204f402a8039016a2444c4e8913122e145428c88a3115e22e48a88fcf021e135c11e80f50b12121404181dd03110a1e15c80390db50686a6d82a4806f00dc7cd81a1067e43bc16088d0834300dc7cd9157058a0682121c03904731b6c1954037857200cc01b8115869e0caa01bc33f1fde00cc01b82b900721b6c190910b0166454402096e900b602a42428f371e76581c48991e10f82311c8ab84af229200d426e844d0d7e42348af81f30ff100de7f782b9006600e436d8321221602cc19f8033057200e436d83212216016c02080a90952452425a9157090a311cb038a2f22ca244c8af8847209d00ce8638115006600dc11c8f9b00b6200415c8f371e761cbc8ab82bf05920b848774239857a0682061cbb517965f1420291de806f431c01b8f9b005a00cc08a8039067e0ce487781c52c1a02e448288f90472030c8a486c3051a0c3c86380371f36045419f90ef2c1a241447c803900660ce40e282390186242c4c686e5229200e43f891570d6e058e2458706818713e40248c14806f045402d8033006e455c17b872f100100de08a8037225200cc01c80c30e120d0c16e82968187431c35b8115006e44a4061828911ee0cfc19c90ef0fde442a01bc033022a431c01c8f371e764594179860f209e00dc19f833921de442c0e287ef02c623dca039156806704548638781007245441b68f9b00b600cc143916505e6090c307904f22ae63ec01b86b70dba501c480898d0e0a121424380a900864522143d0c70486455c15f81a0848700e479b8f3b0672071401e82f080670454863912900660aec0d0c33f21dd00ce894803306920452019d0c70066413c01b8785022a0db47cd9129018645443c08039038a00f41218173050e455cc7d86b70dba626c01188fd12020ef4467898d0e0a1214243945d2292077436984690b3a0682143c03905160bdc47b86db050d00ce08a836d1f36016c8638039007e00cc8ab834b11ee0bdc05486db095e1ee21a5c03322ae0db47cd811522520a2c1a4c34921de0f141a5428b8a2647c408a803922160cfc17b90ef0db62642019c11506da3e6c89480c322a2431c35b86dd0f4e55ac8638289051a00cc4e88fee8187016c863838909ca0e5c0f2904f007e05f4061824303890a1e89490c70516501c143914922ae59e41cb84af09650db608a90c706da150419f83cb21de) (ReplayFast.packedGroup 6 0x20b201ec0d90a0a51bc27f80f5014e221400f88090eda1d7c03f8a07007a03a43aa9793077a150c50c88e904ce07ae0b2908881d301fc00f80d90a0a51bc437880906ce197c41d8839077a5e4c26c876d0ebe03a45ea8425158900f63af876d140e1414a3784ff10de20241b3865f007a20ec38783bd0e565e4c022859922da26fa01ec6050eaa210425e84b907d600f40f580e9242d07f61b3859b03fa318210fc269137907f61b3817b16320eea0f1c22b085210320cfc007083a106c64f40d980fe036432f801f101221dc429919900fe065640485432b7503be302870f244101c6265953280a35ae421589d4803f007c03f8051014e1d9c45e8c3880a3221400f807f00a201c4067d5bd016f05bc4de407180a20714437887300fe277c3d0801f004601c42c98f0302fa02dc34581cb1c0e2ccc026869d30a606f40f1835d0b4902de03f8023003e01440e288730b263c0c0be853313be1e8409d865f04ce12149ed86050f0e06f40ee809f004e648c0268443142217d48dd85db016e05740cc8a350a320154041889f1166044405a80b11fb101c602887a100fe20ec4ec87a700fe06640e2886f019e01c41a2819480e301fc0cc883b13b214cc0e2886f0ebe277c00f81e50cbe1a743cf835d06820d1c265943709ce01c41f880931422225c2468db3318634a2067c07f068a1c344ea4051803e008c03f805102d221e4067885710a621b459980011076034e3d4889a819f014403f801f02d221e43d0865f15e6034c44d40518f4221cc27984ff10de1db400f802303ca01fc0b0816500a219ac09195b5143217540cf8c6080a313fc0f28051019e099c84440cf8a0a13fc43984bd10762c92028c50509fe03a4077908904ce170c30284bb0e56485c1be8244803f01fc067801f03fa21cc0288505110a51bc3f8860f0b4606e425e826f000e2374beb8cf080a3033c03f80510b4609bc0c44051843e033c03f87f10c1e07f443788730eda1d7c3b3801f03ca197c917800700a22764ade80a70f4e06641a2834713aa089ca58846907f218e4206884911ba5eb45534227b01617fc50e879e80a301fc0fe821f019e1fc44ec801f2b7a183c3b3805108ae029c3d38199068e284411c867c843f033c03f87f113b2007cade89df0c1e07f43b3886f10e6029c3d38199068a0d1c4ea8243043e05ec8c6840d0472089a121c0a70cbe0024026945b097a18ac31c84cb257e47143a086f12166080c0dc421f8b4606d2067c1fd10e6008c2c98f0302fa033c2828700819f087c0fe8767014e01fc00f95bd110a1d04067826b031108e650881411469087e0fe802310e62c920fec02300fe197c0fe889b0fe2087c43b919910a62cca10fc07f03fa20bc44d41fd81ea01fc00f887901a6029a00fc07f03fa1a0c00f9392840f00044358acb10f5007e03f81fd0d06007a0fec02300fe07f427f8c25272613e4a3784ed04d62f2c13796831bb6168c1bf836e83fb008c03f81c513be21cc275818904d609bcb4185a31649076623e82b2833f2c640bd911e831326f403f40d9917a0712032d56104f60194261407f8312036403f85b7038a03cc0cf81fd03b2288c62741d980fe067c2db818901b2071407881d9110a09aa0fec27f12410766442877310a616dc9d580f104de058c4f3940511c60fb41c0419f9012067a0dfc007194906ae00091270f525ab20cfc0d900fe20ccc32836f004506260cf818901b201fc2db81c501e2221440483bd07761dcc1f6885304de037c1c3419f81b210aa0c4c0d900fe008c0c4836f30ca164a0c4c1e51066447c241838082b73dfc5c6818e81b303640f0807f02b616dc0e28a6b110a58a20adc8332c2e008a096c6832c51034e3d4800080ff16dc0e2812d00fe079451d80f3037a201c0cf877280ff2214404877303c2214c0d585b70ee6214c42a8189025a071407980f104de06dc0ad845d08a6034c51d9467105a0fac03f40d38cda005c0ec848101a506262db81c501e22214135818903c2313a0d5c3ed2b75067e42a862d037a48742fe881103aa12043d541898b6e071409680f31012201c0de416383ca0fb4416415b81e6251c0db412d910a04b203fc07f1ed504b60bd817d2dbe16dc0e280f103d204b41358c4e825b05f412280f5014e05e40bd859b0042005433680df165e46e4454826f03fa069c0d4800700462ccc3cb92392a6e30243868703149e06cc65640df93fe0d0cab0408d8d6e0afc90d4053aba6650c7c8403983060232001cfd5062e4372000c0390006001c5bb8001083a45041a2915c806f04b45b84031847a09aa001c00122ba00dc02980311fde000c877800122ba00e409f813d22a242347cd80df06420ba436f910b22ae0d140ad8c47040a491c5179161090a12a43228015229200d40b1894d0a260bfc51c96aa82c728bc8af8a65089e413c2ce87ff2005056e8a0800122ba1b7c8ab86e322160164157890523d20bfcb5583c52252081451c40df800218548ae4053806200048ae80390db6014c7cd82e90c29014e0188fef0002457409e8037868e408a018c031000643bc894800122ba0d144d4403180623e6c846800122ba0cec885800321de00e401990c700a60af417a86db068e20dc811915f006e1a1a029c0311f3600e401990c7000643bc8ab8053126e00c47cd800321de00048ae84d7068e))) (q (ReplayFast.packedGroup 6 0x1c01b92f915520734b5a8b768217001c01b8887014e2ddc1ef83d9132a008c559888516aa2dd432582f082130a5c0844037800e2ddc0858b7516e2059c01b410b800e2dc45bb82ff155211740858b5488bb2aa40038b7729f22dc217fc47108ba215c17f4471800e2dc45bb849113291176555845d0046001c56d8b7688bb2aac0038b7108ba2d542f5864127422dda22ed23d089f26541ef800726122dda221c5ff02b110960038c94883f44d415d90f4880b001c6874123904e048a1fcc16103890f4e12f974a879701f47cc42a3ab860b2c1514037800e00da1cdc379080d0e4e5b182cf06ce47fa1c7d6e124410e0e2d5881886ff1814c7e42cf8b2a0b3c4874309a122415c1ce903081cf009443e80e70612032a1bec09f02b10dee3ef87e5076d0db646e8369897a05621a7c00719c10d2e0518158869326dc0ac433389960c76a618158861f195c69343018dfe422a16cc6831f2d0b264ae937085674cfc2974289926a247a0d9c35d00fd065e3a381c482b305640038cf882b30b640cb888502b1065e248819705b2001c4418cf4832f065c003828919ba2ffc55381b307de032403f41b3832e0acc0118609000e337420c8a5905b20b24a47830f102e0c040d9880719e10c3e3048b1f11c90c0698f82e9071d0ace003819705663372144c333032e0b640038cdd00462ffcb098288832f0b64442830f00460b641648159032e0c745538301159e1974403946f1a4a466402694d703c2146c98e8436863b065c16492fa832f001c0ac830f00462ffc40583e5032d0c3e16c8885000e0c3c5ff849102b10c3e16492fb05b248f44428301954e001c67894f902b10bc655d929113f2252420e927d05c101de1f3807900ed0b9642192fc8593001c1648cdd05b2215c172815909222ffc178826b05ff078c19c993285e3001c2488bff1bd62b9455342e5910a0b62170c1e900fd0b66003984d19ed0b261648adb00450b2616482d902b2001c159cb2705650b66164825f261e2a9a164c851000e631c5ff42b3951633c214bc36b037d0a2691e8cf0837f10741ef81c9125505660038cf28217107c0038883014e53dc50a95270ab62204c198b6880ff001c65a82890e0601fc2488bf680ff01fc0df800705121c0c65a939713ee495496e8c8913f225249688a4515b645d40118cad247a17f4659926d021651641eb865b0eea1d2203fc007196a0a24381807f02b20a5c5c49329132645d46568a130666328a14bc159000e32d41448703326637ac759810116c232ac6b7984d0c9a32c20acc007196a207c20e82890e062fdc59c85f303920f7c5f18429045632ccaab836b07a624bc49692d113e6056203fc007060a0a5c5fb82b3196601fcabe810b800e32d494889f725a20a24381981b22ea008cc958cac80ff001c1598cb3052e2fdc65a82890e0610a45c4807f195a606c26f80231bda0fb459381b10e92042c44442b3800e32d4144870314d62e2499484df132645d46568883100e24a40f08b44852f001c14481dd052e29ac59c429785121c0c2f98007196a2bfc6594289800e0a22145c6831ed50a264428a3e850f13842458fec8507189c11580fe84ef1f2c2e2426984ca415a121c1d1070507f644c88790a320f220fac99721620b0a0e1c1d1034e084a0dbc54f0aaa25c20c9c267000e33d4685853d124d062e882808121d106264398996824744c489b84e1162103a61e283bf21bd036634998b2816f53348ff407f996632d46449293195d01c631e88710b0101464798a0714f500f63a980008043007c40480d90eda1d7c07a807f0cbe21bc442803d002a006c010800d0b362d4c0fe8277140e20f41f6807106f6087c3558479109900f607a80a7110a007c40480d90eda1d7c1b3807f007a277c074882d077a281c0918189039602dc10f8609035a01440b781f52b7a516c2f397cf04cd014600f8809077a06b4304882d00fe277c06c886f06ce197c238802526f2014205bc03d031201fc05b807f007a03d405381230312072c0928a3528de007c40480e9105a275c1ae89df110a0d9c32f95bd28b6099c31c85c3238a066428c80071a0e342454b8d0f031632aa0c4c0d9003e2024074882d00fe00f44ef80f5014e22144378367021a0da40c481e304de1c343c989d516060d1412581c309f61d04ade412381b2007c40480e9105a0ef403f803d13be03d4053888510de0d9c27b91ff009a56f4091810d03121d04581824b15b9048e00f880901d20ef4026807f007a277c1b380d910de47fc27b84ef105a197c0c9812309ce00941148050832701fc01e80d909ee56f400f880901d20ef4026875f0eda20b450380f5014e22141338605306621040db870f139e1dd402840e980fe00f44ef80f5014e0364437875f003e0d9c41d83eb07da150c4ec80e9032601c42bb8d8b2b7a1e9c0cc83450f3e1bcc4ea85c332421c348ff808b144101c600f80f5014e0fac1f6807f107627640748543110a01c40e58267019d01c607a80a7110a03643b6801f00fe13dc234804d2b7a099cbf7812900e20d1439589d50fba1c320c9c01f01ea029c1f583ed007a01fc41d89d901d2150c41e888501b221bc404876d0ebe650cc19946f03260e8c27b811b297656f4355807104cd03a640486b9148a60cc37f800714b100f600f880901b21414a37803d0db2) (q (ReplayFast.packedGroup 6 0x2067f883192191009e1ae84e4802707740098027009a3492013c0f50102029c367811923b6004c2ca81dd10ea03ec013828300c647b43bc8ad929ae17e443992e702f604744428ba3019d0a0e040826d86ba25e208cc1dd0102009c00986cf08be046401041dd8102009c00980f501f61b3c3bd8c1d0eee13dc229845f04da0d740ee426d94223e7415282eb0d4a029a0eec15912f20364ade848d13b1020600980f501021dec229815901f600dc27b89670d9e1ddc39b845f0a02009c2ca95ef0efa029c0ee8559049256f41328b270551020607a8037004e004c07d86cf014e09b44bd81dd0ef2476c141873916c602045084283a47a221413741dd89ee114c0ee815884db03d443a8027002603ec1368885102a48f401b826f1a4a11bc4b38a43270909b61a185950d9e2d8c00f806313aa476c8f68885021a08ac386424d8d0626f2040ca3502621a0c6c74027802603d407d86cf067258f427b845302b2009c01b81dd014d009e19a835d12f208e2009c0f501f61b3c0098159121e11a42318027009a13dc28084ef01020ce419a80a703ba00dc1ae823980fe08e444b41dd8ab207747cb423988e201fa0eec1310ab2407a040c1592b7a0084508848d18262ef460e89d9323e03640cc8bc10ac20ae407f810f0102077c6348fb4821f43741898fd4810302047ec90430286157c360882f221d03fe81e90b5021e42b2009c0f501f61b3c242801309ee129c3bd8bd915b2476cb1e97c12d8e52544ec88750f561ce44ef8a110012002c01380630c7a03fc7e68239006e1b6c09e82b9146a415c19f8249215a04e44c380570ad2242413688a503ba021a11cc16f20ad03fe3bd963d1422276439f84850d6e0b2c07f8fb5047204ec0af8a3510e60154350839d149508e6b1e89d914220b2c8ed87390ef61cfc113833f1faa261c48288f910e6627c3504227806e363c0aac68312f503fe0cc89d90dba28443bd848518d20c4c07f8873221d03fe16586b7313e274c48040639dbe3c641898f0a802703d407d86cf08d6140427680130726018c03f80ff066a3c1425991fe81ff0e4c2ff80212c71018e1ae85010d9e03d427684ef0b9a03ec01b86db12ce57bc2ff91ff04fa1cec29a401388d6115c277850101ea03ec367801300c600dc36d8967057203fc1a38339067e09240cc95bd142209940a181dd1fb23f347ea802d010103fe01b89670db613b407f82c3047256f207fc62f0c6a008413e80ff10fa2f842244063802618bc31a86cf01ea11ac28084ed01f6018c0b88155004209f407f828314420cd423d96a31615055607d86cf01ea11ac280801300c605c48d280a708ae13bc34f82c3183a56f451a81990a321e9c4ec849b09561c8c07d8a110c5e18d403f882910763b8c126856111c21094163833d00d242fc43e983880c70ce40ae8021239e2222009c6cf01ea11ac28084ed08ae03ec15282a905d614e4009815505865cec113835d018218bc31a80fb0d9e00dc4b3824906fe018a113c15505d614e417382d506ba00dc4bd8355049609948f294a114d248b2098c141027a3faa009c2eb0a720b9c16a827910e62fb4113838f0e561f9c1588c310026009406082290c5e18d421581068027004c5ac83790262173a113c75f044e182c5ac4227804a0304114835d006e25ec113826a8c170d1c2e744ed8c6618b427645ff8726277c8ff45358baa166438984c088d703d407d86cf0ef21dec8ed963d292a1ce4ade94c3014e22145d140fb8d9e1414354846b0bfe03ec3e787c913b903ee2fc877b17b22bf456c88750f5603ec3ac8be909ca19a429a45ff88d61654354850500921b3c2ed847901ea1dec56c88750f562f7a25fc4bf02b10de6439872b076e0de4b3445eb8c560d9c53945c58f5617122e5c21d1111171632f88768a7f221429f45a397b21c922bac8c7055113b631d8b3e87631b143e3857723b50e4632f821d10ed0c9e2ba8158854304ec49b420782d22f2c1c684ed09fa135c3ac800116fa081c19d91c7004e0114150858909cd0a8644b8f331f323cc48769159218a41341d8960d0d7a241447c828d07120e4488c944323bd081e44d8207119909de0b480f500ea00cc195804704ee00045be89a1064e02ec2d183450b123e648938bbf0542451a2d1ca830b3e1a0c144826a84ef09dc27f8c592b6221bca2245898f463e74878868f229516067b5908b0916421a2aac5bf1fd9153e7f486ad1fd9150e1d78b428a834084245901c8a371f2c44444f38282405207bc7c50d8a03da275d10506e24042272c4e509cf03d405344e582ca05847b5807f09c200040b490890f4a423c19d859f00311386515905705960b1c845883b20f113660e982fe898741348a385a122b512ce7848ecf057a3c3a240ca2d11c111c641d88e088bb448c8928487224d113e7ce914b09164562213cf8121d2122c87642ff93fe29ba178c77f11e10a5e14b86db12f23fb40b4816102ca12f40ac82f105fe122484e42ff852e1b6c7f6816902ca428a178c2970db63fb40b081651edd0a5e1958fec833716540cd4167a74a350c109409181220562085c32d0a19042623b8158806f00dc003810915562ddc0b384270215059e084844f1555042e9878aa88213001c084881f16ed04260b38995000e2ddc08580070e9a10745549281021221145ba41678216) (ReplayFast.packedGroup 6 0x449208bc11721e20b0441d912a82332d441b380030da20bac15280750026307447686e910ea072cc9191c4822f135c09e80b10052046420440e380061b443a3828100260bf4542963d0636072c48d891d13860d7403f80a7015e01641b686fb0f661eb428c84252652101202cc5330aee256c0ac4003806200140098001000601641b680f501c60774120811703550906002803100260164000800306da03d407181dd1fd2045c0c841dd83ba3fa48749147032204eca4141dd835604ec0b781dd211651e483141dd9fda1a3c7ea41ab8db60cec19c81ab1fe23eb47f68fd50f4601541ce41ab867200dc059813d0d1e4032071c01300b20db4001800101c605640d1c57f03430f0c01b40e380b2000c002801301c63fa40ba8191806e04f419c901c82eb004c1b6811782de1602071c031002601642138bd100060004002848b050e3fb40598ab9038e0d740d982c1224e279460f84c2816700dc09e8339204101663e982eb0db6000400980e300060bac19c86cb054a012c005833b16a200c413c80050026172c417883b11122bcc0c88623061a273c03f80a70e1e1bb402c83912b22161202cc0010a1a1e445d2852d05822e5c8754003800200c400280130006015c02c802f01661b2c17586db054a04ec0259727022e269411f848912ae229c04181df10760c4208bc2eb01ba1b6a071cab90a7d02ce009800100b200c400180050d1e02ca02ccfe9062e4412018c2d5066a1b6c018805901bb05bc2cf40b3a2120c5c7f6405985aa004c1b686cb034100c616a86d1054a0024009803105aa1b44152800901ea02cc36d816f00fe029c2bb805902b102ce5ec82b680b31bfc5e0908a806358b41b6400580263d4401888eb14223e2436880b300b204ec06e8f8105aa2c8453e8f5f06823e7439880f5067a0cfc7c98f5901c60ea47cf8117116e244c5c783f31ed605bc1b68f971b3214648e498390009045e7af80131f2a478490184dd03b9038e7c98f891f1650e41818915124629e41df8f9f04823e3206ec05900623e244758a111ea2038c7c5837901ba3d7c58283ad035503767cf87db00263e5435f86d1087600d40ba8395022e168426b80dd03461de44698f9d0e623f021bcc0e31f1600c450888eb048206ae1e08f8c81c701640188a110026038c1d48b510891038e0188a1111d630c47af82ab00b21b447c480131f2a3d447688ecf022e135c26e87791f2e1f3c0af877b15fa476c43a91ed06ba0d5453e83ff0742038a08bc0131f2a3e7c09d80b3006a480c4ab88b1022d01660188a110db60b541738f811f1a0164088cf59068606aa02cc03114221b6c1758f9905aa3e0437180131f2a1ad41738f8d05723d4401b80db1f1202cc13a88eb087600d48eb8059120a22340888f9d068a06ae1e28f928223253c8f4827500263e5421d8731171e26141f983731f1630c44a88f5f24063e7a018c0131f2a3d4401a8ed11d9e0de419c873b1eb200c45d8833b066a3e747c08111006e1b6c09f82b905d60bd47cb8f771f1a1b0cb0d8399072e0e2c7cf8f5f0fd63e2a088c37906723d64018873b066a3e0402c833b1f3a2ec426b8f510162004c7ca8035027606ac7cb85190222046645a88ab022f001c070403180260db41c7835d0572004c7ca8f990d6a0de47a883391eb202c401a803701b625ec19a8f81023224144a7844d090a004c1b687cf1f320ae419a8f810232242445c83391eb20164341858d0a2a00c408b43799ea2004c00083351f020de47cc839305720cec19c85891eb201642df444983560db21c9c0131ea200041bc836d071f06ac36d437986323ddc19a8f8105d61b6c19d83391f3a3d6457a81dd9f2e06ae0b78f6a82330ce4afd8f588027004c0008119006e1b6c0d581dd071e3d4447583191eee0b541bc438f83ba06ac08c8013071e11241c98feb0d063efa224c1dd0356046401b801300020f0e19a837986760ce44bd837907850e3e08c803702860e3c0ee81ab023200dc19c897b07871a0c141438f823200dc0a1801300020c5c0ee81ab20de1a0c4d241dd8356046436d801300020e3c0e28b6305aa0b9c07a8003062207741d483c121fe0c5c7ed439380021b6c0e282d500060bac01b85330552050c1a38fed1fe263ec50b438f81ea06ac08c86db057200dc0098001066a0cdc19d833906f20a0c1c9838f027a01547f88fd52c1a241447c839d0e9e1e8c7f682eb05ea129c7e68523005a586c1cb8a811f6a526c7f9439d8e520ae47d985150b1a1c8c2aa438f8356046436d8013115a406c5b182e703ba0e3c80a43938356046436d801300023d447c983191eee2d8c17381dd1f1a0e3e1d480e886f30aa47a88f9d1f022bd47ac42a98282050c7d642839f2e04c480f41ab8356046414184f90092004c8e38037119a21e40a08a83113106ae14184f90a0603d40248119002628b40198b630bd606ac42e82a917861a04910865304f221043cc873d07850aa65b180f508b607720d5cb6301ea243c0d5880f03b906ae0ac828309f21b5c2b28119006628b407a80370026029c2ac98fb035643ac1a283c522790a0e49b811981ea04620eec013023a2222069c00131f60cec06988788233009c08c417b8676020208ec979009e1b5c17382eb2b8a21dc42a837f14c1046613680a70026000430a80810f4a222c07dc16f0289))))) (q (q (q (ReplayFast.packedGroup 6 0x3d403d80050102000c0319009027a00dc01880af014e1d1c17e831b123a270c39d835d066a01fc44b8059176102be018873b00f60014040800300c640240588013218203d453b836d21862f2424484dd067643244398409219622dc35f94de80c702bc031807e81674494891912b0f6e4382031c35d0166018c040807b000a00dc09e8335066e403480a83c5203502ce031808100f6001400980b3006e1b6c0c8813d01b60bd416d900d15964082059c1b3015f018c001833511c220ec44b406380f60c4c001800513be018c05782cb058e0af4507910105c6043a057c07b000a02040018a35027a00dc1898013220a1b0c53b82732b7a02360b79784810301ec01880050026000c53b8339067e0d1c1a1819913aa02040af80370db6036c15c808d0626043c8828acb2c1a1b0c507890505ea23e44a7856115020a3422886a107120e2c2ce95bf10e6161a046c0db218242b45658a0f05ea0f142b0408180060ce41a38199067e01ec002801314ee0db4ade814301024304856848908e2015c07140818626043c88284dd0f6d01ee03d8fad067e01ec7d680131fd2000c7e680051faa0af40468fed09160d1c7f880812c19023600280031f9a3f5415e805700f63eb40098fe90d8629dc1a38ff10dca0abc482890911f22294146808d0db60bd47ee8a81015d023609d815f010a12247f5407b80263fa40018fcd0d8600c407a800514ee01ec09d86db057202340ac848b1fda1b145e082f51faa3f74059961b1fe20cec068cbaf00423072059c399015f0e5c1c58ff31f6a0eac7ed408d80f604ec36d84850e460232043c95512ae23fc453828d07b6021a046c07b02761b6c15c800500263fa40018fcd0d863fb4046894d12aa47c44d889871faa0d048158ff0811b00c40028013000629dc07a8fe91f9a01ec09d86db1fda02347f986cd02620404c2784d723b61cfc39c8226811b0ae4361808d051a23fc4aa984f09ae1dec42f9982811b0ae41cc8fdd05b63f54afd808192162634046407b806e02bc01b800500063f34009836d06ba01fc163883b1fb900c60028013000629dc00081c5006201ec445848901660ce41548080816700040e280b3028608fc8f089750912136cc5c817a80f7000c002807b01f6071401b813d01670ce4456407b80f6004c0018001006203d40028a770166034424280d70276057c040c8ad00aa3f340e28001066a0cec7ea8081057a038e481960c81af3f340e280010db60ae416f833b06723f5404088ad00ae0e7438f960c81a303d4059807b0006071400980af006e1f44584833706760ce4159862712f6178c12d826a81670004009800300621aec0028a770166057c4568fcd038a000419a833b1faa020415e961b07120412059c003038a0684000407b8026000c0008031038a00149fa848b02b2068c009800327ea001400080310916071407a807a815f05bc7df407b866a0772018cfe906324302014c0130061000e0098003005200c63e787c906d900a60188013005202bc03d836d016620ec4b440b385d601fa057c029000a00c47ea80131fd21b6c15c82eb1fda261c24586e30d6a433203dc5330502000c3a38029063e24744e1800500623f5402b80131fd200bc09d815f1f5a01ec7f6854f09160b14042889f23e258043d7407b82be1b443a382eb015e58f403f8059014d00a60018031000a038c03d82eb0db602cc014815f07621cec0574029800a00c400180e300f620bc00980050062000c071807b016612145a8838905d62c8436d802909ae1dec42f811901a213740ae90868053000c36880050062038c03d82eb054a004c0598b51023e12141c48b210db600a43bd81c710be03440ae97d681a340747fb87fb204d00a600980050062000c071807b05d61b6c0148187111100a600280310006038c03d82eb0db6004c05985f516422d44c9b870f00fe0e24014827910be20ec442872b048219c43ec90872fae2722059c2eb0db61b4490780d90b460dd4bf780b3110a01fc0538267035502ce0af816f1ff901ee009836d022e109c03d815f0a8101ee00980370db601f403d80d101ae036c1738175228e02cc810912722120d1c1a1844f0e62583448291e906060fcc95d8c3112a241340d2915a82eb004c36d82e7091640748918343078a44ea08bc1170db60b9c36d82b9006e036c0ba90e9201a43b435a8347309e43c44aa86dd0fe905d636d82b9006e034402b8175016640848939109068e0d0c8ac87312c1a241448491e9114a0c0c01592bb186241320bac0570db60ae401b80db01a2261c56589051212064480e912323d222948828347068600ac8a5913b20921cc4618830307ea445208bc13b02be407481094792019038e0028031002604f401b80e306da05bc08b9063027a520c845411782ea00da071c005027a00dc0718101000600c417580af022e01fa057c16f0da20bac152800d00122d441b38b2100ea09442d180af10762e0410681da84a305bc36882eb054a00340048b5106ce01d41d885770e6a1dec439882910760d5443a8b29093e47b412881da822f000c5a8836705d62c84002813d006e038c08086d1006201d40098171022e2fe45d8877b0b460d5443a8885279220ec8f694a11465090687982c1225904668a2904b0ff6455208bc005027a00dc0188119022e06ae87582c11076) (q (ReplayFast.packedGroup 6 0x2b8c0228a9115c2015c564803125f633a49cb8adb13ee008c9689175055a345202bc031047a0734571881f2652264c02b8d1b167645d468a82ad304e008a02bc887008b2b34571841d008a2b4c99e8416808b2b8c0228037159a10744448129006215bca1386010d0a2a2468186232d1e05642a58345212501164fe80451a3501568cd8158808b2b8c018804515922d3c7398ce8808b107409d803103ce23bc9948c372efa049c4be893f181601fc3008435152a575c5eb83d902b2008c0c18ab32ee634540128a4710fa01541858411019500e62b4815880632b8c01881e7008a00e456493291326015c68d826b09be45d468a806302b2268cb7d987680c7573429e8d030a4a2b4a02bc887008900e6571803104ba097c01b8d1b007233a456d939700462b7c4fb40398062097c68d825d006e2b8c0f38eb332662b4c0808545175600e44c9917530aa60b468a8d0302b2132491d4039b2660404214841d12de4a549448617286200e40ac404595c610740188acd008a015c03f927d127e4a54994841715923acc569405984c600da02bcacd15c6207c20e866500620114444826304be00dc564848f039a23bc9948ad312fa24fc54a95d7086a05641ec80231566060c68a85910bda258c236868300aa14a41a3852a80ab079c26984cb004a340c3248792808b2b8c018977d1592097c4444039a4fa10d403f83d907aa008a018c031151e302a018c0311592302c1158ae3318e0b940df4031981630dc571402f800e323c0648af8805b0f847c395928057181c0ac40298aa6151c67d4027800e2fd2009c5e902b1001604b8038800703d405380050006004c516836d02d21b6c16a8276800b00141a08003000a0cec01387bf0052167c0b28003000a0cec3df8029119a00dc1a38899028221e42cf8937004231ea014c6c501a1009e00180130051001601383350009009e0018013004e00a6103836c804f000c00280bd0026009c36d82b905ea0b7c0148f951eee3e747c68f8100761b0c19c8f592c360e5c5f78f5e8053009c36d82df05ea0014001801301ea0cdc014912b21e20f148a140298db60bd416f8337005242e485683c5217d00a636d82b905ea0b7c19c80290eb2000401590632c1a241447c97bd017a2fbcb0b402b8db60ae417a82df067200a43ac80010d7a00b405e8bef005600bc396961b0db60bd419b82df1e22438487386db05be24dc11d84fd01d22f2c05e9443050900be05e8bef0712164c1b787e100620e5c77a8ef3005d00c63f08f1f1e4200be5e580c308060e12015c02d203a403480a8ff70d8658341cb8ed6805300dc05e8bef0052000439d86c523b6135c0178141201200ac812402fb146451486190eb22a6407c82586c3143e586a014c747005200bc86190cf22a610bc1cb904a805f0504804902506b600ae80e87b7201900a62799124800b000c0098005005600a47ce914b005e00c40b2908e80631b0c01686db126e0ae417a82df09ae13fc89590f122a6015c2448087089900be009802b0062000a014c02b000a000c009802f0062004c7ca803b0d863b4476780290006011436d893705720bd416f850700423e347c08bc90e6e2f4c7af83972c360442022c00302ca3daa017c0050006004c017836d008a009c01686db05720bd416f893709ae02cc02a8397228a43ac36180572bfe489cc4c4055805a02cc1cb81df031600b43618489156d01160158013005e0db436280050052000c02280270db60b7c02a8059126e135c28380210f6e58e4787904109da2f4a02cd01f209602e45f74055806e05047978f2d20962fbc49b80bb0a0e00845dc4027804e000a022d145209201140b29086808b011401b814115064072017c02b0eb2000a015c0050006004c00088cd07920c540169105087600ac0b487d7005e226402a805922121e8c05340598b3e22640b486db0572000418a86bd07921ca413887f105be239c43586e52bfe586c4828389072e0e2c1cc898503ca410c87f910f0fb201140be9229025a4fb421e402f8db60ae40168001062a1af405c833f10d6015c34795ff113624143f888f911ce0a341cb8bef208500ae000831500262334882910709b613ac19f87b710d5001600180131eee430486490b5087600bc3988275000a000435d805900c621e45cf82b905be21ac02b86e52bfe24148f489850fb200ac44c80b5171e22341f9837302e60e1c85b402b80264304002805900063ddc0318879173e0b7c43582b900ae57fc4828909114a253c17a88e702d202e4015848514a2000c0b4801321822fbc81e86831eaa135c901882f219500ae0158bef2079018e000823f06e2253480491f102a60cfc36d886b0572583202cc0132182001400086bb216a3ddc001836d113605a424586dd0f461b6c11282b9215a1c444d5851313161cc419f833d0f1a226445f8423171d001600990c11eee000c00280318eb20db2002c0050eb2430a002c02f216a1224002900902a602e419f86db05720bd485c8bef01fd001602a80b50282102401b88b702ca228c04282b909c1000e0098005000629dc07a803100f6020403190c120120164046836d2b7a1b14068819909ba12240588055027a146420488b7116a22ec8f088a3115625dc226844b010603842ae86bf0ad50236031800300b201ec0028081201204f4046803680b3) (ReplayFast.packedGroup 6 0x2034b66827d0e761db450384f70c0a1cac3cb87ab048a48b446f82f3129613ea064c04501b619b421c8289035e02f62ec81ce810b02040424083810642bc160883b2175020e16382bd1076438a040c00300ae02040b59088810305b4001407b810201ec040833b014e0d7404198fb008a1b2c152800b043a2bc2041c0b101030cd402b804b111602041ae816d0471020602b804b1116011c36d819d0b1a020451b404b817a2974001404781c603841ae807f0096002c041805702c205a402380d1066a032406c818e81a3012c02380e102d20d7403f80a70106015c43c8bd901a24bd40ac86ff01ad038e070835d0106038c04b8bd901a24bd407080a706ba01fc0718097010603440ac86ff009603a44ec40d1825215b406840e38096038c074c0410005038e041804b001603841ae812906765c7406c80a700fe056437f833500ae453c0b680e281b3087402280d917622bc2071c16f2b85038602586db00ae020c44280e10136000a070c9370db6163c07080632b79038619d8337067255dc06dc26b21110256039908a810b1b6c17b80028097020c0428095009624dc02b80db2b7a22142c740db812a020c042807b0097056402b80a706ba01fc37f804b17b24bd406b851713b1035e3ac914e8097015c04b80cd02d221e40258296812f015c4d280b103890256042808300ae0254094856d2cae034407e89a4812b02140418057126e025457e8ad9012e56f44ef8569021a5754437887313b6078c9ea81951056030e5998022812f020c04a8ad90db611dc335804500ea030c36882e70e7e476c8f69885026e04d44398574812b020c49b86db010a018c0e24085810619ac02b804504fa0cec19b833914820214318863712ca2f7c04a8877012e222c06b856d233e2e4a06bc057008a2f7c43b809711162e1c0a2409787522d2204ac0850c6e020c318833712ca1344269863906720cec19a8f8307f658f435786cf012a14bc022866b17be000c0b686db0c1e025c15c800304fa290406b85ad014609a4577931f20c63ff48478fb72c35025e4428764812b020cb1e86cf0d5e021407b83fb1f06011433586370c622f7c19b89650e860ce419d833500ae11fc293847704660564053817d1196453c37f8536810b0ce419b8335067609f433580450a62175423f808510de038c31e4085810602141c683390676025407d8083071a0674b60409581620212041c66b008a0384265980b0106158c2b3809506760cd419b83392a0614c42f085d508fa025c8e38a4101b603fc0748b0881ff03843b687ab11aa038e43e810681b703845c9876d0f56036c46a40978ace1b6c2b184cb008a002c10e8e0701c6036c43b8af310660bec4fd8097146d036e07080da81c7002c10e80e1008a206c06dc72b11be21cc3f34095810602c4010408389960114042802101060d744bc81488107132c042807b0041015e04a815900ae00dc2ac8083016f221c053408586760ce42964083812a056402b80370ab2155c07a892680af015c07a8095014e2214041404b953e2d4436582a51012012c11b405781ea015c05b80db0676038c04293f518aa029a071c53300ae2e2c06d8391012a011405786d50a1a19cc2d3871b133a0ea433a40db816e14cc02b809502b2008406d82e901c605945c2809501d302bc08e40e38042056402288dd12b202bc43b40db804225e4323836c816f14cc02b8b8b016e00841758a2d11b102de417839080af1db407a804509da21cc02b40af921e20545b1405780ae000c07a80950a660584057866b016e072a02bc63901ea0254299805700420ceca1180af910a064a02bc0af0c721db407a80950a66011406d816500ae54bc2b28bed14da23a42da931b0325036e31c853304da516a057c6390c5e18d4022853322da031ca2d826d0041025606d835d015e025407184790b861c3c41189790042039619d9646812b02bcc1980db090a01142cc87d910a609143fe8877000602540b5809f15de1b8402288770042237c18490311dfa42441e691ff210d038e29980af01b60384022872b010a0a3a070c27904fa008206dc0af01ea602c4428741014d035e04d80a305320992068c47723922ebc302973081930ce419d91c8818711dc33586db016a0ba417589390ba649da057c885015e03d4059c0370aa2001c5cc88810a3900a60038028815f02bc02280b3239d02be02280af016705ac00140af81ea029c5d18533015e50dc8e4863906760d1412b80b302c2027c10f86e129a502cea1b86390c6e18c423b866b02e22dcc9e440af81ea029c0948ba2808b188c32f8659008a02bc07a80a717465a3c04140af8cba197c0579495008a14cc32c80370166056405ac6db05d20bac25e40b38aae15345cc40af90ea011432c865f015e00dc49b8b93146e03d42a8823d0dce001c4408b98815f011432c865f0c4614cc07a80a71746020ca61943702a61852041c159036e152c5cc40458cb2197c3118045019a02bc43a80b3038a03ec3eb8082816702bc058c00302da0392057c875008a03344d2888b00062af4046c0f5014e0cecc7d408782ca1102042c161000502060518002808b21d432f8045126e1964311808103ae222c0e280838b160ce419d96c08103011403dc6db00c70ba40014045808a05940b4908880af0b9c51540459f7e05bc7f54031800e))) (q (ReplayFast.packedGroup 6 0x7416141af803a2eca0d5c01d16ad06960ba948a834700745e441a1803a1dda08ac2e90229067600e81e0832b00745354193803a1dea0c8c01d0ee5062e00e869e830f0074609417b803a16ea0bac01d0b6d02a624280a882e712142c64171890a11a20b0c48508c90566260815882bf12e40ac415d897605620a9c4a702b105262548158828b114c0ac414388ae05620a0c57702b104d624e81588263126c0ac412d89320562094c71d02b1026e04d8158824311640ac411f88aa056208ec70f02b1046e2518158823312dc0ac41178e2e0562088c4af02b1043e25a8158821b12940ac4107895a0562047c08f02b1026604c8158820b17e40ac40ff88f6056207ec47902b103ee302815881ef001c66f40ef800e2ff2074c0071805039e0038d0481c7001c52f40e1803a147a06ec01d06b1036ebff85f303920f7c8fe40d988fa564206bc305081d03463ab803081931754b8a40c385b225ea059c72302b102be0ac857f006d02b62be8158813b027401b40a18ae6056200cc019006d027e04f8f53027e3d6a04fc14102863eba043d0291fea04f47d0407b86762902019c075003a09e402786d7059e52548f395c500f600cc2a189b5100e34941ac809f312e091405182d70a860bbc4038d25312e220c44285f90142021c58e40a3803a0862050c485003a177c2ed862d0cd6586454c992110ee162c7898ed516f20cc409d94831dc1027ea4a804f0dae5714019854305de201c4da888304f2221469291e700ea00748cc8329013e177c2ed862b0c5e19acc9096df0b1605f4090811b01cd027e00e804f0dae5714a4a8807233200cc2a182ef04f20d64692807b23ce17e403a80a10932021c9094033a92a201c04f804f0066517c4da4033a92a013c36b95c52f86027c8f38279003a0e9c019887706b21c3c17c4033a3ce027c36b82790065027ea4a91e70bf2013c36b95c504f2027a050c01d0bf209e491082f9074e560204fc01d100e0d64420407ba92a3494a4a923d009e1b5cae28b6f28be01ec0fd91bf009e1b5cae28279003a0d642b8407ba92a48f402786d72b8a2dbc1f79495237e48f402786d72b8a2dbc8f380752926633a03ac04300ea01ec36b949523ce571491e80a316dd025e974904a80f7010c03d91bf0da634948fb408d860a619203dc07500f648f4835808d0c4218cc43b408d80ea01ec04b88850119025e0fb81ef0779023603a804300f648f423280a3013e12b404792151f2203d403f836701665c4c046820520c9023621683bc80f701d47c8801d00f61d843b7906b0b6217f40ff80ae80f701d47c8809700f6028404f955d011a0712050c07528561974a0785b1020616ca04bc075008612a490a84670cba503c34a9199018501ee00e80c9003a01ec0f498a680f70074021801b03ca01d424e807b037a07fc0f7865d26ca187c1ac921280f7010c00d80750b6247dc34a8c6280eb010c00e8075012e01ec05091f708ca485436984ad037202b406498a505e63172064c30707f102b606481e52aba0714056826f0612008a056d3ab0cb21a14464826481430324045807b27d2500c692408b803a07a203dc09700ea010c00e807b08ce50ac5ca885703d2010c2338693109e02b41b083f880f701d402184ad00f6188432e95c51026022c1798367003a034203dc4ad06ce025c03a8043003a01ec8fb881310ee466431980a11636034641580191891033e26382bf21ee1e8c87c40a19026022e1da8aef0779021620f90d080f7025c03a934d102a215c42995bb012e4d3490093650b2a12b41b38075003a0bcc042808b07f209f403d408590aa010c0678084812f010c00e87610ede41acc8385950bf2025c1b380a10192033c1f58084819f005c17993e88193007400c40a1a0d6641c7c880c8812f641c24e84a9008600743b795c520d63e4440380c90bf24b9c0f2801d087e1dbc3b083f10142025c23a8abe819317e400e876f0ec202ba05acf030c3a2a82057c80714c1025e334862b0c5a18bc335964f0a75021e23a97c2810b281c6244075803a0cb403a407b860e1e0a03ad1e700861b5cae294951f22201c2fc887710aa01d41768a6080eb150c530405790de2562023c48709163e5a022c247019100ce38787aa803b03d402b807b010a021c00e8021071a21e200ec08700ae02c4797800302c2021402380b100ea09e4043801d008a24dc4d080330ca602fc05d81470dae243c0578c4d11a9021e042807b012d011e042807b00ae033c04b8a2d00420e3200ec08500f6021c36d801d05d6008449b81c4803b021c042807b008e007405a80d10b161a0ca6940d1810e1b6c03d8085016a071417382e9003a01142b980d10c0e56a45348877023a254a068c26f29a502d600e80870db6021403d8045071a2df426b80210ae60ba416a80b52bde09bc329917f10da29ea05ac68d120d007604386db010a01ec02b8045134a21e405a835f003a24dc4b5807505d21b5c2f584f1017603bc46a4087810a01ec02b80d1010e2692068c08500f60372067c9a5145a21e2042c07b010a033c0104085810a033e370800281930924125874a810b01ec0238057110a0214064875903d5032602b804700f622140678085926e162cade408185e6000a03dc08501021b6c03d873b06720cdc19a833b04fa011c02b8885019216342c5876d140e) (q (ReplayFast.packedGroup 6 0xa4c0b881150cbe05d4442888302e6132c3308510848b17ec010801d100e2d6c980411381f6044a0ddc1bb26e9044e0108175003a079408981bf032207f442a8245052a23cc1738a60848b197c0ba80210303206c00e82a7136a0cac1cf41138042197c0ba801d03ca06043cb811305810606417802101fa06040278041097d0606010801d0581017612280fb00ba0a8c156408d811a007a02ec2c303020acc15686d5048a00dc3f081e50c5613a426686ab01fa1f84412882f0bce12fc121804100ba0ba405242c3855a197c0ba801d10360b060f491728567197c0ba8631059e14420c0c2ad10da091401b888503020accbe2859b2b190916156824503030604ac64245855a091442b9864848b604444188851c0e05cc12242b38cda527477e42af82e60062156c1e5037e06741c042a5a3a6456a151c01f003a0232150c1f107f90a1604c8284853b178c0f9815885335c4c035808f02b10a5e07a8be7014d0a3e2668a06851b071444296f282ef042401c8249068e05da144c323065600820cac089032a00c2143c0a502b1037e06f81d329a2288c0128b03067a023c07f806c850b023c0124277860a022213ac137049109ce34290890ab2110a138c59b0c6218d431f802484df01f47b54011901200740df81912b76215414e801114c107f63119480831b07540c64165832a022208ac01d03cd03862ac9088813f07ec11340879ea204fc7ac4071813e021a025c1650542012c2f8801d00e2089c44487d70f9a1f0c001811513a20d2c43c97eb03fa155c5ce407180e2000a05fc0fd02b101c60b282a1110e029c34086830cae19a402585f1003a045452e82f705ba0bcc4e8801b017e02ec038966101a6008c0bd80e13032164a038c2a104de18f403885e11042208c412852b238a0ed4add840106a901c600e8031014e1d4c1e3884100e20002137c0a70bae175461283c70a0a06840af8559181909b636881b3065109ae033813884d313dc3de42678ba6178c0af42658dd21702131c0b300fd0986187888884bb03fc41a815884a720d4054801880a727bc0294211834e074410840ab906a02aa128d41d080e0222125c11d048d036e1f296ac8113022406d4249899604ea044caf70112001c4428a8c843f236c4af8494840f000c0f440f781fa179a077c05f0151022657b80ef040e11cc044881f049603dc44386570142029c1e98aaf2d72123c1a7810902ee472c3c0810110fe25ccc4840f78496081c23980f704a2087c0568039014e09241a7425181de081c23980890aa602da10fc21f08565ae489e421f81de081c10f8472849703bc10384730112092c129825f0efe41c455880f7088e153484d825102c1094e12580ef040e11cc044842b2d72221c05385592279092e077820708e60224125834f04a62abc69e80b684a703bc103847304960d3c1ab8089110e029c65083dd07b201fc1b284c48497081c2398533083a092c215912e849703bc10384730ac603dc1ab81d304be534409b89ff04a619ec31c824b07725af45588447210e0946021804d2ec9092e077820708e60d14c28424981de0224103847317ce027210fc25f2111086603e855905b1081e33780da83ef0514a3741df906a179c054813481a3637c04ec8850061024e3c0833281130224001801880b3016410e907081130274112807f0126086407b808903be07dc10380a7069e22140688af68113089404e807f011211cc10c80f72b9a267c4a4982b09890866049809d00fe0894037821d043e086423980a7069e285437f82c88127024c06d805920e1088e00e80f1034904963b580a681270224262809d00fe089404980f7024a11cc02c81df2e961dfc32c81610062001c67187f3088e45344179146824b08940b580f70a924222044c08901260d5c06d80590446074c09282fe844702741f68aaf00fe0f7420d842b2241077e37f80b683531b4c0b8418d81fe179a06dc47301b6220c0188af7252227e4003981b0961036e12e818d08e6094411181df01b6029c0e9824b00fe49f449f9295035200c49488af68353077c0e983570cba3494b5e8af7049206a440f955510fe18e4114834f0f020ee212ec0ef08e6124457b418d955e106c0c6949d1a710636239951d01de18241288af7031a0f6412e8a13098909761eb83dd07b201fc262809d052206c40e1969484a3001c67184730e1a4a748ba83d90962267a125c09d32bd09260e9812504a5036e209847301b603bc0e98223024a077c12c4223800e088a123c0fd02bd091600e80188483042429740db847e006400e80db006108fe00380a70ab62ad420a822281b7000c03780da847b0f7c56b413b821214aa054c13b015108ee09d899a82e704ec0b940a58276029211cc13b0b1504e609d8138846f04ec81d4227827609ba0a0c13b04c900de0a08036844b0df401b40f181e200da10fc57b006d08762bc80368433159c01b42078ade00da0b7c16f006d05960b2803682d305a401b416b82d600da0fbc583006d05b60b68036824b049401b41eb84c200da0f3c363006d07861ae80368113022401b41df84ba00da049c093006d055e0ab80368107020c10b419b8cd2066a0eec06f054501460b1805083b70c5cc8641d7910e19e20e7c389185907360038a56839705d42e241c782ea28a20dfc01d090506de3c794928367) (ReplayFast.packedGroup 6 0xa740ac85e1326e5c1c3aa4057809e1b5c0c686d7009e045402b8059059e09e4050976506ce0fb4c9b870d0856070c0ea822100e203140124057910e0d9c02782cf0362015c4784037865600da02bc1ed046a20a43da403780221b5c027818d0142071a008c0fd03b61b5c0278115052209e400883af2e0e1f7c0e1820d042607540e98a3b293a00dc4ac829d023a27a2008c0fd03b603d40378279002217940ea81d11476222402b81530ea9004644486d7009e045413c83ed002103f619581db01ea055c36b804f022a0a4416783ed01fa075410997070322222207ec36704f2070c01284cf0c7a030411480fd293a25ea07ec03701f9076e36b804f0319060e195895882af03d432f8657111103b636b804f022a08440ed406f852201bc00c80ed03060cac19081570c46189c32b957d17ca0d0ca4e80cb03b5055e076818306ce01bc167937904f2013c36b8157050a06366f6817082af0a44076818306ce01bc167937903b600645f2949d04f2013c0128321065a0cac36b811502ae05c44c0828f0319076e36b804f022a09e401281d503b60a140b8816d235d076e107970904290736503883481db01bc00c8291039a01fc5f2814104de05141a48f6b00f230140a580ed004d073600c806f052208dc0a4811106560cb4190893d081a03d4053834531f507060a0834882db40fcb8492ea82af013c36b811503aa4d640d883af042503f6196893c80df0a441b3804f0dae0b3c13c8625108618ec3b4816d028a03f40e680f101ea00dc4ac826d03b60d24221805900fe177408e85e702b209740e0806f02ae5fd48e5802506ee101c20981e707ba2c544b081470bde4e9a0f3c0a703720f9c9d393b30bde051a0edc8571005073607a81cd0dae09e43b4816d01fa18ec312829106ce013c16781db0692110c2ee811d04ba179c14e828683cb156c2a38b9c83b7215c44441cd82da215c19380a1111105b607a816d0522215c444807f014e07340ecc07d0ab20a2c7cb41cd81e208740e3416d85221b5c027817102da37b411b416d82da03c40e3c32d12b106fe3eb80a68377017c0524007800e076a0dcc007152d069600384608343001c5a0419d800e341a0a5c007180d051e0038d1682271b3c0d0410386720d1c0f4819913b21e9cade40f7828a057a072c4430bee05c206ec0dd003e03d405380e103d1037607a80a701ba14344da81c5004601fc4118103022603dc15286ff01fa039207bc103104601fc00f80f501ba03dc28689b5038a1a743489689103216a432d845f028a143c315833504a6225a089c0dd0a1a1a74348801f07060374286804d30ce1a441bf8103104601fc01189b501ea029c34d8a610226051c0a581b502fa3c742f392390de6056a0a5c6910d36298400f81fb04c1051e0ff88f48207008c06e850d136a1a4408e8103009a1c9c1bf817130ce196c287862b2a6e1874089c2a107e1040e37688230046037428689b50d3a1a4400f81130a1e18ac0818819106e224c9f7836e82271a74348801f0cb62064081c83b0b2503de053801f01c1037607a80a7003e0374070c03d0061037607880f300fe008c34882a701ea029c00f882301ba0474376882f1076164c2e48c572c7e080206ec82301e203d403f801f0d22029c34e80dd01fa03ec1258159028a206442083f1040a098206ec6ff0ab2453a046c0fb02bd022ea4e9088803f220c00f405d803a0a22028cf8f027a405a00fc05d110a029c00e885f003e022c028808d1066079c0038023044e42242ad8c3f180e073481740bf844e4222046c0a7003e022c02888051a4a008c02e88850cbe05d400e81e507de26cc304808d0c6e13345798797017e037404b855903cd037600e829302e20cac0d740bf869602fa046cd250cbe05d400e81a50a1203cc51d817103a20d2ca4b4051804601744428175003a217c0f281bf033a06440fe808910aa088c479808d158e0142046c007044e42242ad8559188234740a58c068117007c011805d110a029c32f8175003a079404580f1011a06fc0c8810310aa01440dc822701c207da028c3ef00a20a54781408d803a022c33080dc811701740ba81e5038e06bc0d2959703725a1402686310c5613340fe8609004a1e5c412872703a203da00fc02300ba221432f817503ca01fc045808d038e06bc0d280572b2e5a144da804d03fa2bcc012801f106605f40ec408d80ba05d400e808d0322051c4da80dc811b022c03f802302ea201c419882f2e32138c00081bb003d022e011805d02ea00740458113035e06944da808d03f9044e02e817502265c644da81470321044e00e80dd8646007a045c05d02ea007404580dd1066064488f89b5028d0376195836e811701740ba81af034a26d40c081fc80bb007406e88830642022c03f80230226037402e8175106620bc0ecc001037706ec19d911c8377029c3d183e3224d0606419836e822b00ac2fe81708227044c0fb80fb0046064406e805d003a0c8c19081ab223e3c0c0a1812d105606ea089c08b01ba017400e801900fe008c03e8321223e3c0c30881ff046d037632f801d03ca00840898245037e064442a8181052a0454442888303ca028c0b980dd11e607620c0c65f02ea008412281fd0301091608980210cbe05d400e82452e3226d428887d709962214157424580421b541228113003a)))) (q (q (ReplayFast.packedGroup 6 0x434b5c840700b2179c4158f6b0cee0b1c166406d83d201fc0068015015e054c0a48011065e225c19f815480b301a40bf404d802a07a400680a102a60524086801100f6013402c888500d9016603f866918120a7c1069493315e1a4402c406d906601ec0068149021a027c1078015015a028402680af007219a4008803307da447c33d988304860c1442c86a32dc601b40e2409f802a00340a4807b009a19a409685bd040501362cd85952d4e1a5c02681bd071200ca03dc683002901b602496030176135202cc04d03da46fca9c85af0c3a008a017c389016a164a00ac2e100b200340a98149002200bc00c949d002901660068153029200440178015002200640068153029200bc3eb806d1d9630240968059068a02f44159323044d01b619c8137047213dc27c81c480b300340a98149002200bc00c87d71d963024096810d00b20cdc1278889105600842f380c90471016600681530292004401780190fae30240968355231a09f4192830700b208e40a1802513b601b202cc531111220cc0fe402f80320034096801104f603d419f8341066a0cf40178059044e24d431c8531047200844444059825a095c5118639028614c411c402f80220034086814902a6006407a80a7067a0cd4017949d04a20164055807b1ede0b1c04f40aba93a0b347b2809f80f2009c095814a80f70b2c7b54059841a083c1d2830900670fb4011402f809a00640068153025a05240868011005e089ca4e809f03da19b4604827b0fae0d0419f8335067a290405e825b0472179c31d84f7023e60d4503402f80320034008814902a6013400a812d021a03d41a0833f066a0cf4128817d005e2bbc0da8121028a16ac1d18239310a2982017c1b7075621043aa81f130ce3bf42f34015ab8607747b3400d801a05bc006802f0022527403d803300b205840b884f90d3200540e240338066003401782270022012402680ab09ee13a40e2830501ea0cdc19c833b03d2029c0b9949900fe0364a5086ff00fa086c3868fa2815700bc039407b805e01ec22f807280f700bc0398059001a00bca4e801109f2071413e801581ea0ce400a4033801a00bc1138011008607e4102805918be1b4ccc381c50672010c008802f001a089c0fc820518be1b4c02c9987038a1e14a4e80f5002b05cc19b807a801b0314008800d015601640e2816909f2580a006c305006603d4053800d00b2166c00a802f00220cd419c833b003207a411d817300fe02a427494990cd6036435985e30bc21ed2019c0330157010c00c81e904de01fa019c02f01ea02ac01984e9018502ae01780c501ea09f4012823113b60d3400c823b02e604ccc0440338156004406a8033037d0316062801881ab039401180d50d924ff4417980302e103961b3804f07765f8440e83870c7a1a5427a87bc81ab0e2415291df0301031607a800b00b200bc00880d5047502ae0558011009a016406280d589f20c1c0e240c5805e03d4061c23b003102ae0268059005e004400c807309f213a40e2827d03d20cd419c833b01ea01fc05381730dfe19ac1dc950301b20324a4c8179015217843da95c280e703d411d40598d9e09a2017c02f016d013e40781a880671bfc170402f80320044299802f03d21e8403f86ff00fa00cc0278f990d9217043778470809f01fc37f8f91211500ce16c8f9100e500be299801109ee13e40e281e900fe01f419c80c30d06010c054823703aa180c03f86ff0f4219a48458efb0d922c8a008cb5b00b20c841968011292a00bc36b804f0f7a0414019992b07da203c44481290f861d14530405980225254559802f805e004401982910062016407a80a70ea20cb4000407190ce0222037d8df0061016603f83e917320354bff402f80320044a4a82910caa150c44380a7005e5ab4022c3dd00fd00be01980310aa60fa4c6f80e68023016436b804f05220394055816d02e202844789709002201bc1b382cf105620ec12e802f074209e40a0883f008a14840128a3b128500be044807100fe00bc9878b1712c102ae00c801100b202ac1a4804f00de0224148807f018a39cc4b040c580f20f9cb568f8d065642847ee813f202902ae02c8887014e1b5c02780e500220a441b382cf018a170437580ab00fe076400c40c58dae013c0b8880f00b2221c0538011052201fc37f80c5046e0f2a062c0590dae013c072865701e20874196850f099a2982038c21d03d60bc202cc0190022089c190832d05220044195836700b2013c36b837f059e09e411b80a5029220d44ac8823140e60d441281cb0f86098202cc07f009e1b5c02c825107420ea41d3980302e2259c0a994e680b30d0c4bd4037908204c42f3401185220d9c02786d7059e09e408a81570022076c0a48225011e00dc0fc9709034e07bc0768a3b03be133c2878763140d00de1958279009e055c00881db011e08940a486d7022a0a441b382cf006e074c0ef98cd140e01143b184cd12b218f201bc01103b604441128037293a01641f694b70ea9016600881db0522055c0a48a2f01da133c196850e80af124c2dc8496806f1b5c027818d0022055c36b806f06ce0b3c13c8149069204d41e9820510c207e4411803706f627a40c1403786ce09e441283b70fc627a435584cd0c7a143c07596688023055c36b804f022a01bc1488011006e015c0ed83490142) (q (ReplayFast.packedGroup 6 0x1d1c05385630142195c299805900fe1bfc3d989c113964a544af807b158617b405491c12522051a00bc017039901ee01892910809017e3418efa8083016433488870142195c002800d0a2218c403d802f00821a0c040404180be20ec41781d503de317c02080a88103029c180807e80f7028402c8237005f00140f4401b827209ac00b8a0680170d9c1c483eb105620f403d40058162002c00e851b001613fc002824c801700140e2804b2725001604f801d2c760cd402c85f101ea13dc0c4800b01120c2c4448563216619fc040873b034606240c3827d003a317c17d81f5007e12842eb8049005e0014011400b81ea06240bd80590be20fcc0018bbb05e6002c00d8c5f2b7620c204fc0f5014e00740704085901206aa032c1b32b79017e41c8b2280b70044085405983c203d400c801d000605ac0eb888880af20eca50404d8c4218c42854049aa62317a010c599105e20ec08e882d0d5500260108059003207a407a8049009a0ce402b817706920044053800d00fe00240e280b900b611c40ad400980b200640f480f500120124026802100ae05dc053805f0a8e038c008807f023e0d243348763140e019423881e90012012402680210cd2006407a805900ae0d2408f8177014e017c2a380e30ec60044503806500d3225c03f4065822204d485087b110c1017e0f4807f00b2006407a80090092013419c802100ae047c1a48443002219a402f81c50ec6019408890a103f208140f98785140e1ec40ef4065802207a403f8049001a01a202fc02100b200640f480f50092013402b817706920044006832f017201a402dc05b1876097c09c4057814e0404222807f0ab253bc460807d0dfe4ea402b40598042013419c8009001a004402c87bd02c21b3c369877f038a054491740598042013419c8049001203d40f48019001a004402c84430cd2029c03f802900be063c02d80a500ea39dc0e297c10efe1954331825f018204e202fc0a7005201fc088806880b300840268339001203d400c800d002204bc08485292c060a32010c0f5014e006400680210ab2154c2a3855b00a72e641998b9c804303d4444804d067207a40088049001a008403a8064809b00640068053009a017c045404d80a603d40538019001a016400c81e90012027c07a80ab00a60124006801121120214543804d00fd0216008800d003207a4004804900a6027c07a80ab211202bc053404d814e0214067804d111102be03f8227040a023c056c6ff010902ae33686c90222574c2e082370b2a074c11a409f801a017c02481e9002201967cb808300fd017e02980f5014e006400680598ab2151c2ad82411739014e02c8669009203d405381e900320034008805f06aa0c9419182e131f6014c7cb8065057a28f2032d00f027a3f5a029c6c900a604447c880dd0b81017e1708413001a016400890c3001a00640f4800900b2004402480831f2e03d4053805f31f61d1c03282bf21d501ee41a80330149019687a87b305765aea02fc1112ba620a456080a880b3012407a80a7003200342ac824100b2017c1aa806d014e151c21480891ce6101202fc00d01ea029c00c85590482002413e8307064a0cdc191805f231a1c5449e802880bf016407a80a700321564006824100d9016600680f5014e00642ac824103d200a432b83d3034a029c03f8547024e1012024c0f5014e0064006833f067a01242ac824100b20224032805f30a2029c2a381a5261e1012032c33f001a03d4053801900921564120806480db15640e0802880cb017c0538547110a03a4037840480bf07940534059867e003407a80a7003201242ac8241066a0cf413d800903d255f402f86910d361bbc37b82b50dea016443e81bb020e103431b937500ca074451d802880bf0cfc00680f5014e006402485590482151c13d81e92c4e01ac02c86c90ed22f9403f8405024e069202cc0fb02b1012600480f5014e07a400c800d00920cbc02c80ef022263ea02cc00d009207a407a832f1f2e029c008807f31f6430c41d82c72249012600481e90032003402c80ef0091016619f800d00220cd40e2827b001207a400c80590a0213bc024805f026a09c4036862d0c5e582c780406d8376017c15b86f510c24222032c27b04e22a4c43e899901961be40e8923880b300340248011066a071407a81e9009a017c03d4049867e0a0c00c400981ea029c0f48019001a004400480490086016419f8335038a01940368f9700fe01f40a1888500f75bc415b406d8ab2050c120802880cb003400c80590092010c19f80f5014e01941414059808603d405381e900320034008805900fe01a4032c5590aa6156c0a18b9880b3221402180f5014e07a400c800d00fe01642e4814280b30044006801903d2016403f804300920194034c0831f2d019607a80a70ab200a409882410a520ce4b7981c480b303d405381e900320034008807f0086063c2ac85530ab6050c014810902b2110c5cc404d82ea01d200ac82f18bd0036170800d02a6052400880150682225a00ac00d002a02b4053868300da054c0a480110d6600543418efb002a1a0c19e801100da0cd40e2804900ca0ae4026800d0cd2054c0968149021a14cc03d83d120f60fc4419882b0bce01a402c953f077501ee00a8683067a00440368335038a0124032800d009a19a40a9812d0292) (ReplayFast.packedGroup 6 0x12c010403589ce011c07d803b00b217c4001809101360ba4179800500ba56f4032833702521b3c210805f014e031401a817d18bd017e002804709ce01642f8800305d2017403286cf084256f4094803b01360d2c17980c9018e01240cd80be80bb001401d80590be2000c17484e7002a040c124804701ca01744ec87a7028a066202ec005007601642f8800305d2139c00a81030492011c07d809101360d2c19b81210d9e099c3a5806d000a00ec02c85f100060ba427380150206014e12481e4808f001402c85f100060ba4273801501a500ee02c85f100c6139c02c8559002a00148a784e700b21564002803b00ba56f201dc0590be20014029804705ba0bcc22284e70dfa156415c801506720cec86190eb203e63ec8a9845d0076586c094861280a7139c02c855900a60cec2738015000a4514c7d873b0225014e00295bd10f214148a2402f802a0014046401590760052010c0052111006e0a08272802b00540018005003644947cb802121860b1c170401b804a139c00f8015000a016402f801b004201fc06688e1067e014a00dc657005e00141e984e700b215642a3801b002a017c03f807104920ccc1a8848112d101c6202930f0849017e27380590ab202ca017c4e7005e01fc00a801b000a017c8928f9700420b1c861405f80b201fc02f80050a8e15644b080e9012625b202fc3e700f23e3201fc22701f2052a017c207002b0bdc01284e7000a01640108015046e20bc62f81f901ad005602c85f109ce008402f8025005e0014088811b002a00fc026850d0d8a1d8c417882d18be281c87e403f8222005402c85f10042006c075882f105a0a140868b530045005602c85f10042017c00a80f3105e2bb4024401580b217c401084e700be00940178005009a14343628763002e029401f801480cf005c052405f80b20464304823680a70a0c1548086805f19a400f4021800a016451682eb0be2016a00dc4e7000a016400d855900ce014c37480210cda01ec096827500e218cc0574021804a007c02986e900be1e6c017800500b2006c2ac810909960d4c078820b017619ac2218117105202cc09a80210bce165c1fe802280bf006c01780530dd201642ac8005028a017c35384cd0e7a0794334865700da143c284882f105202cc07a809f01d603ccae9813104423b8c1a08bfa80a7001402c801b0ab20ccc03385470ab6135c02980e30cd2195c0408115080a049c131409f8202006c02c81150a8e009401887210809020603d812d0c6e027c08b811d0181019e13b802f803601642ac80b30be1006e00d802f000a01642f882eb01020354445805d80964222017c0590be20bac01280052b7a012c06b401b805e0cac02e8023003620bc1da401b805e09fc195805d0046006c51d832f0002001479690c3224a0c8c8838367107220a441a80671f2e407c163865100fe0b7c875405d800a0172017c00500b600bc02ec82f0c264492017c0a1005e008c0129639000a016c3b186c500b2035c41c8829105e05044168c5f01b207b409a805d009a54da050c025000a016c01787630d8a016441c8829105e007c416865707a6073c011813501da047403f82372a3501764f486e9001100be002850d002209dc0e2402582ea001402e81af003a016c0e2833b0011001e221815e800b00940038005005e01fc0798059027e028405b807d0d0605240548f6a829301fc03e8f6b00fe1bfc301866921163bec8fd413f827e001a012c025000e028409fc05d100500960038005005e01fc19584e701e6052402c807d046e00942b182271ed5009609f8683004a20bc41d90b30091009611b80248293001400641458f422cb2032c7a100c904fe3d08172827b1e8411c413987e61e8411f40d78f420982044c0d70111044e3d08112826b273c044413387360222097c7a10aa104b60f1808882531e840c441218f4206ca08fc7a10a7d04563d081a4821b0fcc5ae410b8f4210c2083cbe5011104163d0819281fb2d3c04440fb8f42062a07ac7a10b4903c660b808881df1e840d040ed92620222072c7a1030d03861f9870c81bb3acc04440d98562022206ac7a10345033e97c808881971e848f740c987e62eea062c2330111030ea1f80888183266404440bbaf3a022205ccb47011102d63d096f081631e84b7940af8f424712055d6910111029e43e8088813f216c0444085845a0222040c30d011101ee115808880bf1e843cf4041881a022201ac40b0111007e3d0888880370ddc044400781ea007c002801b0ee2001c0e28533066e0c141e78088800f001c3eb8683003d001e00d8005001a1dc419084d7210e3efc000906d006a001a00dc0f50036007e002800d1112021400f401b805e016444380a10082158c00d868300fe01f402f8265014e3e744d381b880bf029c012c07f0dfe2a7200dc60300b2221c053807f01421bfc02085630cae19a4002800d0a6600943d9874715ce1444a658631099a1a0c4bd82550035009602c88870cae0284020805f138a243430180a700fe1bfc03e8669000a003434185bd00f60f5c1ec829f0d2e008c0ea81d1035a3dbc41798b102c60094a65832d11c101ee03f8f8d05a220ecb8489e280bf271448680a700fe1bfc03e8683041a0f5c019883b10660b4c8ea8faa80830104002805f03d219a44438175000a1d8c33f80170062))) (q (q (ReplayFast.packedGroup 6 0x7c018800300460f9421b89410e1649d4a3898df006219a402d8147004200044328655008201843f480852b05004693a88631086041a002c01f0036005c0088013005600944e68949002a10d420980b90006007c00b801b005600944e68949002a10d420989c5121a272c4628011002600140f4807f00f2564c10f82d105a6053408082ab0502033413b81c506aa012c02a8070802b0f7c00d40058006007c00b801b005600543188639004e0f7c1f586692d5e013c38c8004805700c4c6f805a804f000c00b801b002a004403f807907ce18e431b8003002610dcb5689451186271c13b8089029a00941d080cd032d005601183df01b600541f8401f910a000a00dc003110a00d400b8031007600944e1927500b2258200ad6ad05ea0252008c0150006004401040158832000cc6583df006a0046029809c800b4fe483f4003802a00bc00d949d004e000c401806728de059402f80e12535000e0098015005e006ca4e8227003a009c00f8011000a000c08e811700da04240e9866d105e20a40b185e70c4216640518802802301fc0e9866d1f2e01f4008802b02ba00fc0fd803d1e4620a401b403f9076084a015c66d03a63e5c03f807d0022015c7cb81d303f620bc0b1806b0106059c14d832b03863f8c5818050802301fc1b481590022175407f9713042d009e00e8044803f006c304822680370054017908900da0014084801f0036074c09b825504b218e4816401b802607a400d801500fe0f74026401b802a00bc8448005003e006c031899f1292009c1a5807f24fa107457c4027802a006c031899f129200bc8448005003e00ac03681090026003425f8005016601fc0cf927c803f007400a807f003e0f74026801b1536009a00fc015005e422403680fd002a39cc0348960802b007c0a5807715d22bac00a98c6803f007c01f8003000a0264512808f003a01d4036805d00f601fa02ec13709b100fe304803f003e007403f805d00ca004c045866d03a60f740394075844e1824a4e81d30cda00fc00f801d00fe0174032801307ba01d4039cf23226a00a414c8b5f21c60afc85d80110dc20cac091403f803e007403f805d00ca004c01f8227040a08240018c1902b20da40358011031d00fe02e8065007e02fc036807715d201cc07e40778296007403f807715d500fe00f801d00fe01740328a2521120014001809901be01ea00fc01d00fe0174032801f21120014087883b007e464c0e9807b95d2049c575401f9076007ca4e822700eb01b406e80739ce62baa00fc05d00ca007403f83dd224900760f48013803a007c0184003800a000c036800d0212004a038c14509cd0016002807280db139c002813c80d304e42734067800a01d2032c12f09cd018e32184e680c3139c002810a80bf0014117405d800a2e6202dc00501de139a02cc5c709cd014e95284e6809f139c00280ca809b04ac273404b89ce001405a40498162139a023c4e7000a576a020d54b09cd00f600291be80771d442734035800a0fa2017c55b09cd00a637f84e6804b1ecc2734021800a039a00dc0050ba1005e27385530ab6006c00b401f800a139c082803c8037139c00281051732047c0004017800a139c2a9855b1732039c00b80d107d1005e27380050aa6156c5cc801704be1744073812705c1005e00284e70aa614cc2ad855900522e641398623063a0d1c09d401590a221140ca400f8c6618d40204009800a606c0734005800a0084023805b003e00d4007800520e2002400b834b002a180c14e8669008e006c0268298803f00d4007801700120d2c03f800520e2081400a888e8037003c01a800520e200240fc82050f0a317c00b808f01320d2c00a8603053a19a4023802100b200ec138882503bd002600b8021002a00141b4800903d20d040344017806a003c002907109ce008402c801704320b8200bc01b09ce01642ac8035000a003c83881f9040a317c04b8023002e010c0274017803600d4007800520e208140fc8c5f09ce01642ac809700460ecc3f0878503e6180c33480470042143402689e903d248e400b807e80370014023802100b5003e007801b0069005e27380590ab2005400280ac801f139c012801f0042003c008800903d201fc1a08015112e003c2738005061e00840f4807f04be005c0a186810022011c004833b038a1d8c3b88347068a02f4336806700b1003e0128021000a011c2868125003e008400280470a1a0494187825f03d201fc007801780b208dc10c400f80420014023850d024a00940f4807f0cae142c265830f0d0200c412f8421020e1d8c3b88747009a19b400a805906d200bc12380170bc2029400791c113d20124011982b128249d4513819d2ab6051a024c84b0f321f9c070836b086624fc4a0893324ea1e741fb404780420cbc01a80b7009600841958035008e00141a081e900fe41c400a8049040a223a024c015112d011e0108005006a02dc197801531f600d400d8345008d006e05b8657000a006c02c40478042011c1958015017a07a41a0807f112e00d43348021065603cc00a800500b2029411b80610886097407b882b104a0122025c005002a63ea023c33f006a02dc010832f0656005400281e9068e01fc0a7815a80770d1c004403589ce009400f4021800a0164273803b000600d40258349004227440294021806a) (ReplayFast.packedGroup 3 0xc2000c0050026000401482e08003000c002800b12c2217c01a803b052e03a437d80390212001c00086cf0092011c18e400b803a006c010801f006201fc1f3800b26660102005c07f003e00c400d80210c9e016c00a801300161fa440781470bde08f420d939515f2004446b400b80fe01e41f3801b002a000c005823d188617bc0c28ba1028d002e00d800300fe072400b801308362be4005800d2166051c2f7802d02021a0c055400b800601fc03c83e7002e3e5cb5680030026006c00a841308362be413b8133001e03c40e4800500521bec00b96f500162e84021814704ce17bc06181010059006e00f806e802b)) (q (ReplayFast.packedGroup 1 0x7403f83dd0006007c00080050066005cb5640058062000c0008437127e25045e2927500120164020803b0c9e033c4348af90c3645e2000c001003e) (ReplayFast.packedGroup 0 0x400980188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41885 : (runProg 6 (evenMask 217) (s41885,get4 s41885 0) p41885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h87 h88 h91 h94 h96 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z2976 124),(R Z7062 u16 16),(R u1 Z3 1)⟩,⟨Z606,(R Z3978 u78 78),Z606,Z606⟩,⟨Z1505,(R Z4913 u78 78),Z1505,Z1505⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5499,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z162,Z3237,(R Z7358 u16 16),Z162⟩,⟨Z883,Z4228,Z883,Z883⟩,⟨(R u107 Z1830 107),(R Z5050 u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u128 Z2480 128),Z5807,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z300,Z3496,(R (R Z7588 u30 30) u94 94),Z300⟩,⟨(R Z1065 u23 23),Z4626,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1986,(R Z5168 u78 78),Z1986,Z1986⟩,⟨(R Z2649 u60 60),(R Z6270 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),Z3715,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1302 u91 91),Z4779,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2094,Z5305,Z2094,Z2094⟩,⟨Z2787,(R (R Z6797 u30 30) u94 94),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 (R u107 Z3028 107) 124),(R (R Z7140 u30 30) u94 94),(R u65 Z31 65)⟩,⟨(R u45 Z628 45),(R Z4048 u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u27 Z1584 27),Z4935,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2314 109),Z5630,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z186,Z3352,(R Z7380 u16 16),Z186⟩,⟨Z930,Z4306,Z930,Z930⟩,⟨Z1870,(R Z5073 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2514 113),(R Z5834 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3557,(R (R Z7733 u30 30) u94 94),(R u87 Z332 87)⟩,⟨(R u88 Z1122 88),Z4678,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2020,(R (R Z5189 u78 78) u127 127),Z2020,Z2020⟩,⟨Z2673,(R (R Z6536 u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨Z483,Z3765,Z483,Z483⟩,⟨Z1335,Z4809,Z1335,Z1335⟩,⟨Z2175,Z5347,Z2175,Z2175⟩,⟨Z2840,Z6857,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3102 124),(R (R Z7206 u30 30) u94 94),(R u65 Z64 65)⟩,⟨(R Z747 u16 16),(R Z4122 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4965 u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2330 45),Z5719,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3394,(R (R Z7454 u30 30) u94 94),(R u65 Z231 65)⟩,⟨Z997,Z4463,Z997,Z997⟩,⟨Z1888,(R Z5096 u78 78),Z1888,Z1888⟩,⟨(R u49 Z2531 49),(R Z5862 u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,Z3615,(R (R Z7772 u30 30) u94 94),Z360⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4718 u127 127),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2056,Z5217,Z2056,Z2056⟩,⟨(R u113 Z2725 113),(R (R Z6594 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,⟨(R u27 Z1362 27),Z4869,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2221 43),Z5404,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z2874 128),(R Z6924 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3163,(R Z7310 u16 16),(R u65 Z118 65)⟩,⟨Z812,(R Z4164 u78 78),Z812,Z812⟩,⟨Z1777,Z5030,Z1777,Z1777⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5746 u127 127),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z269,Z3452,(R (R Z7522 u30 30) u94 94),Z269⟩,⟨Z1023,Z4547,Z1023,Z1023⟩,⟨Z1962,(R Z5141 u78 78),Z1962,Z1962⟩,⟨(R u49 Z2578 49),Z6070,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3660,Z7803,(R u88 Z391 88)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z4752 u78 78),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2076,Z5279,Z2076,Z2076⟩,⟨Z2769,Z6758,Z2769,Z2769⟩⟩,⟨⟨(R Z586 u16 16),Z3874,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1421 27),Z4889,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2238 107),Z5473,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2928 113),Z6994,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z2985 124),(R (R Z7073 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z610,Z3992,Z610,Z610⟩,⟨(R Z1514 u94 94),(R Z4917 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5505 u127 127),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z172,(R u128 (R (R Z3314 u96 96) u127 127) 128),(R (R (R Z7364 u16 16) u30 30) u94 94),Z172⟩,⟨Z905,Z4246,Z905,Z905⟩,⟨Z1850,(R Z5057 u78 78),Z1850,Z1850⟩,⟨(R u49 Z2491 49),Z5817,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z307,Z3505,(R (R Z7600 u30 30) u94 94),Z307⟩,⟨Z1076,Z4644,Z1076,Z1076⟩,⟨Z1990,(R Z5173 u78 78),Z1990,Z1990⟩,⟨(R Z2653 u60 60),(R (R Z6314 u30 30) u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z462,Z3721,Z462,Z462⟩,⟨Z1307,Z4784,Z1307,Z1307⟩,⟨Z2098,(R Z5312 u127 127),Z2098,Z2098⟩,⟨Z2795,(R (R Z6809 u30 30) u94 94),Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R u124 Z3083 124) 128),Z7146,(R u1 Z36 1)⟩,⟨(R u109 Z659 109),Z4080,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1612 87),Z4946,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2318 109),Z5636,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z190,Z3372,(R Z7392 u16 16),Z190⟩,⟨Z934,(R Z4311 u127 127),Z934,Z934⟩,⟨Z1876,(R Z5080 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2518 113),Z5841,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3570,(R (R Z7737 u30 30) u94 94),(R u87 Z336 87)⟩,⟨Z1128,(R Z4689 u127 127),Z1128,Z1128⟩,⟨Z2043,Z5199,Z2043,Z2043⟩,⟨(R u49 Z2682 49),(R (R Z6574 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z489,Z3774,Z489,Z489⟩,⟨Z1342,Z4829,Z1342,Z1342⟩,⟨Z2195,Z5369,Z2195,Z2195⟩,⟨Z2852,Z6875,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 Z3113 45),(R (R Z7258 u30 30) u94 94),(R u65 Z68 65)⟩,⟨Z752,(R Z4129 u78 78),Z752,Z752⟩,⟨Z1748,Z4989,Z1748,Z1748⟩,⟨(R u45 Z2334 45),Z5727,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3401,(R (R Z7458 u30 30) u94 94),(R u65 Z239 65)⟩,⟨Z1004,(R Z4467 u127 127),Z1004,Z1004⟩,⟨Z1913,(R (R Z5101 u78 78) u127 127),Z1913,Z1913⟩,⟨(R u113 Z2551 113),(R Z5871 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3619,(R (R Z7778 u30 30) u94 94),(R (R Z377 u16 16) u24 24)⟩,⟨(R u87 Z1186 87),(R Z4732 u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,Z5238,Z2060,Z2060⟩,⟨Z2736,Z6630,Z2736,Z2736⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z3830,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1367 27),(R Z4875 u127 127),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u43 Z2225 43),(R Z5411 u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u88 Z2879 88),(R Z6929 u16 16),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3182 u30 30) u64 64),(R Z7316 u16 16),(R u65 Z128 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4172 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1781,(R Z5035 u127 127),Z1781,Z1781⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5789,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z277,Z3458,(R (R Z7532 u30 30) u94 94),Z277⟩,⟨(R u88 Z1027 88),(R Z4551 u127 127),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1970,(R Z5146 u78 78),Z1970,Z1970⟩,⟨(R u113 Z2602 113),Z6086,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3672,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R (R u88 Z1253 88) u96 96),(R Z4759 u78 78),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2080,Z5287,Z2080,Z2080⟩,⟨Z2775,(R Z6769 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R Z590 u16 16),Z3878,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1453,Z4894,Z1453,Z1453⟩,⟨Z2242,Z5479,Z2242,Z2242⟩,⟨Z2946,(R (R Z7002 u30 30) u94 94),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2989,(R (R Z7098 u30 30) u94 94),(R u65 Z23 65)⟩,⟨Z614,Z4020,Z614,Z614⟩,⟨Z1518,Z4922,Z1518,Z1518⟩,⟨(R u45 Z2304 45),Z5606,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z177,Z3322,(R (R (R Z7368 u16 16) u30 30) u94 94),Z177⟩,⟨Z920,(R Z4251 u127 127),Z920,Z920⟩,⟨Z1859,(R Z5064 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2506 113),Z5823,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3519,(R (R Z7688 u30 30) u94 94),(R Z323 u23 23)⟩,⟨Z1095,Z4652,Z1095,Z1095⟩,⟨Z1994,(R Z5178 u78 78),Z1994,Z1994⟩,⟨(R u124 Z2663 124),(R (R Z6368 u30 30) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z470,Z3756,Z470,Z470⟩,⟨Z1315,Z4792,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5319,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2816,Z6843,Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R u124 Z3090 124) 128),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R Z665 u78 78),Z4100,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R Z4951 u127 127),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64)⟩,⟨(R u109 Z2322 109),Z5641,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3380,Z7406,(R u1 Z195 1)⟩,⟨(R u87 Z968 87),Z4364,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1880,(R Z5084 u78 78),Z1880,Z1880⟩,⟨(R u49 Z2523 49),(R Z5846 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3579,Z7748,(R u87 Z343 87)⟩,⟨Z1140,Z4694,Z1140,Z1140⟩,⟨Z2048,Z5204,Z2048,Z2048⟩,⟨(R u49 Z2694 49),(R (R Z6582 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z501,Z3799,Z501,Z501⟩,⟨Z1353,Z4836,Z1353,Z1353⟩,⟨Z2204,Z5388,Z2204,Z2204⟩,⟨(R (R Z2865 u24 24) u64 64),Z6897,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨Z87,(R u45 Z3121 45),(R (R Z7263 u30 30) u94 94),Z87⟩,⟨Z762,(R Z4138 u78 78),Z762,Z762⟩,⟨Z1756,Z5006,Z1756,Z1756⟩,⟨(R u45 Z2338 45),Z5736,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z250,Z3418,Z7474,Z250⟩,⟨(R Z1014 u24 24),Z4528,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u109 Z1930 109),(R Z5120 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2555 113),(R (R Z5996 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z381,Z3635,(R (R Z7783 u30 30) u94 94),Z381⟩,⟨(R u87 Z1193 87),Z4740,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2064,Z5243,Z2064,Z2064⟩,⟨Z2748,(R (R Z6722 u30 30) u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u107 Z542 107),Z3843,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1382 27),Z4879,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 Z2229 107),Z5437,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z2883 128),Z6940,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨Z146,Z3189,(R (R (R Z7344 u16 16) u30 30) u94 94),Z146⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4184 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1792 43),Z5040,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2456 u64 64),(R Z5795 u127 127),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z289,Z3464,(R (R Z7536 u30 30) u94 94),Z289⟩,⟨Z1031,Z4600,Z1031,Z1031⟩,⟨Z1976,(R Z5159 u78 78),Z1976,Z1976⟩,⟨(R u113 Z2612 113),(R (R Z6136 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z401,Z3684,Z401,Z401⟩,⟨(R u27 Z1267 27),(R Z4763 u78 78),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2085,Z5293,Z2085,Z2085⟩,⟨Z2779,(R Z6775 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z594,Z3882,Z594,Z594⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z4900 u127 127),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u43 Z2247 43),Z5484,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2964,(R (R Z7006 u30 30) u94 94),Z2964,Z2964⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2997,Z7132,(R u65 Z27 65)⟩,⟨Z618,Z4044,Z618,Z618⟩,⟨(R u32 Z1576 32),Z4929,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u45 Z2310 45),Z5623,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z182,Z3327,(R Z7374 u16 16),Z182⟩,⟨Z924,Z4270,Z924,Z924⟩,⟨Z1864,(R Z5068 u78 78),Z1864,Z1864⟩,⟨(R u113 Z2510 113),Z5828,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z328,Z3525,(R (R Z7700 u30 30) u94 94),Z328⟩,⟨Z1114,Z4673,Z1114,Z1114⟩,⟨Z2006,(R Z5183 u78 78),Z2006,Z2006⟩,⟨(R u124 Z2669 124),(R (R Z6416 u30 30) u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z476,Z3761,Z476,Z476⟩,⟨Z1322,Z4802,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5323,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2823 87),(R (R Z6851 u30 30) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R u124 Z3095 124) 128),(R Z7184 u16 16),(R u1 Z44 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4117 u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1678,Z4960,Z1678,Z1678⟩,⟨(R u109 Z2326 109),(R Z5646 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3388,(R (R Z7444 u30 30) u94 94),(R u65 Z221 65)⟩,⟨Z989,Z4446,Z989,Z989⟩,⟨Z1884,(R Z5091 u78 78),Z1884,Z1884⟩,⟨(R u49 Z2527 49),Z5855,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z348,Z3595,Z7761,Z348⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4706 u127 127),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2052,Z5213,Z2052,Z2052⟩,⟨(R u113 Z2713 113),(R (R Z6587 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3817,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1357,Z4855,Z1357,Z1357⟩,⟨(R u43 Z2212 43),Z5395,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2870 88),(R Z6917 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 Z3150 109),(R Z7301 u16 16),(R u1 Z100 1)⟩,⟨Z775,(R Z4154 u78 78),Z775,Z775⟩,⟨Z1771,(R Z5011 u127 127),Z1771,Z1771⟩,⟨(R u109 Z2358 109),Z5741,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z262,Z3434,Z7480,Z262⟩,⟨Z1018,Z4536,Z1018,Z1018⟩,⟨Z1947,(R Z5125 u78 78),Z1947,Z1947⟩,⟨Z2574,(R Z6038 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u88 Z385 88),Z3653,(R (R Z7788 u30 30) u94 94),(R u88 Z385 88)⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4747,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2068,Z5263,Z2068,Z2068⟩,⟨Z2756,(R (R Z6739 u30 30) u94 94),Z2756,Z2756⟩⟩,⟨⟨(R u107 Z556 107),Z3861,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 (R u27 Z1414 27) 32),Z4884,(R u32 (R u27 Z1414 27) 32),(R u32 (R u27 Z1414 27) 32)⟩,⟨(R u107 Z2234 107),Z5455,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2893,(R (R Z6962 u30 30) u94 94),Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z158,(R Z3232 u64 64),(R (R (R Z7353 u16 16) u30 30) u94 94),Z158⟩,⟨(R u113 (R u65 Z866 65) 113),Z4196,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),Z5045,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5801 u127 127),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z296,Z3489,Z7554,Z296⟩,⟨Z1035,(R Z4618 u127 127),Z1035,Z1035⟩,⟨Z1982,(R (R Z5164 u78 78) u127 127),Z1982,Z1982⟩,⟨Z2626,(R (R (R Z6257 u16 16) u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3707,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,Z4769,Z1287,Z1287⟩,⟨Z2090,Z5299,Z2090,Z2090⟩,⟨Z2783,Z6785,Z2783,Z2783⟩⟩,⟨⟨Z602,Z3886,Z602,Z602⟩,⟨(R Z1490 u30 30),(R Z4906 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2270 107),(R Z5493 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2971,(R Z7053 u16 16),Z2971,Z2971⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2979,(R Z7063 u16 16),(R u1 Z4 1)⟩,⟨Z607,(R Z3979 u78 78),Z607,Z607⟩,⟨Z1509,(R Z4914 u78 78),Z1509,Z1509⟩,⟨(R u107 Z2275 107),Z5501,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z163,(R u128 (R u124 Z3301 124) 128),(R Z7359 u16 16),Z163⟩,⟨Z894,Z4232,Z894,Z894⟩,⟨Z1833,Z5052,Z1833,Z1833⟩,⟨(R u128 Z2481 128),(R Z5810 u127 127),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z302,Z3498,(R (R Z7597 u30 30) u94 94),Z302⟩,⟨(R Z1068 u23 23),Z4628,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1987,(R Z5170 u78 78),Z1987,Z1987⟩,⟨(R Z2650 u60 60),(R Z6272 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z455,Z3716,Z455,Z455⟩,⟨(R Z1304 u91 91),Z4780,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2095,(R Z5306 u127 127),Z2095,Z2095⟩,⟨Z2789,Z6801,Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 (R u107 Z3033 107) 124),(R (R Z7141 u30 30) u94 94),(R u65 Z32 65)⟩,⟨(R u45 Z633 45),(R Z4052 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u27 Z1585 27),(R Z4936 u127 127),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2315 109),(R Z5631 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z187,Z3353,(R Z7383 u16 16),Z187⟩,⟨Z931,Z4307,Z931,Z931⟩,⟨Z1873,(R Z5075 u78 78),Z1873,Z1873⟩,⟨(R u113 Z2515 113),(R Z5837 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z333,Z3559,(R (R Z7734 u30 30) u94 94),Z333⟩,⟨(R u88 Z1124 88),Z4680,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2021,(R (R Z5192 u78 78) u127 127),Z2021,Z2021⟩,⟨(R u124 Z2674 124),Z6546,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z484,Z3767,Z484,Z484⟩,⟨Z1336,Z4811,Z1336,Z1336⟩,⟨Z2176,Z5348,Z2176,Z2176⟩,⟨Z2841,Z6858,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3105,(R (R Z7218 u30 30) u94 94),(R u65 Z65 65)⟩,⟨(R Z748 u16 16),(R Z4124 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4985,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2331 45),Z5723,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3395,(R (R Z7455 u30 30) u94 94),(R u65 Z232 65)⟩,⟨Z998,Z4464,Z998,Z998⟩,⟨Z1889,(R Z5097 u78 78),Z1889,Z1889⟩,⟨(R u49 Z2532 49),Z5864,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z366,Z3616,(R (R Z7773 u30 30) u94 94),Z366⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z4719 u127 127),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2057,Z5218,Z2057,Z2057⟩,⟨(R u113 Z2726 113),(R (R Z6596 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3827,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u27 Z1364 27),Z4870,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u43 Z2222 43),Z5406,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u88 Z2875 88) 128),(R Z6926 u16 16),(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3179 u64 64),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u65 Z125 65)⟩,⟨Z821,(R Z4166 u78 78),Z821,Z821⟩,⟨Z1778,Z5031,Z1778,Z1778⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5748,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z270,Z3454,Z7525,Z270⟩,⟨Z1024,Z4548,Z1024,Z1024⟩,⟨Z1964,(R Z5142 u78 78),Z1964,Z1964⟩,⟨(R u49 Z2579 49),Z6072,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z392,Z3665,Z7805,Z392⟩,⟨(R u88 Z1239 88),(R Z4753 u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2077,Z5283,Z2077,Z2077⟩,⟨Z2770,Z6759,Z2770,Z2770⟩⟩,⟨⟨(R Z587 u16 16),Z3875,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u32 Z1424 32),Z4890,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 Z2239 107),Z5474,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),Z6995,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z2986 124),Z7076,(R u65 Z20 65)⟩,⟨Z611,Z3998,Z611,Z611⟩,⟨(R Z1515 u94 94),(R Z4919 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),(R Z5508 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z174,Z3317,(R (R (R Z7365 u16 16) u30 30) u94 94),Z174⟩,⟨Z906,Z4248,Z906,Z906⟩,⟨Z1853,(R Z5058 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2495 49),Z5818,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z309,Z3506,(R (R Z7601 u30 30) u94 94),Z309⟩,⟨(R u87 Z1082 87),(R Z4646 u127 127),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1991,(R Z5174 u78 78),Z1991,Z1991⟩,⟨(R Z2654 u60 60),(R (R Z6316 u30 30) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z463,Z3733,Z463,Z463⟩,⟨Z1309,Z4786,Z1309,Z1309⟩,⟨Z2099,Z5314,Z2099,Z2099⟩,⟨Z2804,(R (R Z6830 u30 30) u94 94),Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R u124 Z3085 124) 128),Z7160,(R u1 Z37 1)⟩,⟨(R u109 Z660 109),Z4088,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1621 u91 91) u96 96) u127 127),Z4947,(R (R (R Z1621 u91 91) u96 96) u127 127),(R (R (R Z1621 u91 91) u96 96) u127 127)⟩,⟨(R u109 Z2319 109),(R Z5637 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z191,Z3373,(R Z7393 u16 16),Z191⟩,⟨Z936,(R Z4312 u127 127),Z936,Z936⟩,⟨Z1877,(R Z5081 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2520 113),(R Z5842 u127 127),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3572,(R (R Z7738 u30 30) u94 94),(R u87 Z340 87)⟩,⟨(R u88 Z1133 88),(R Z4690 u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2044,Z5200,Z2044,Z2044⟩,⟨(R u49 Z2687 49),(R (R Z6576 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z495,Z3793,Z495,Z495⟩,⟨Z1343,Z4831,Z1343,Z1343⟩,⟨Z2201,Z5371,Z2201,Z2201⟩,⟨(R Z2861 u64 64),Z6876,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u45 Z3115 45),(R (R Z7259 u30 30) u94 94),(R u65 Z69 65)⟩,⟨Z753,(R Z4130 u78 78),Z753,Z753⟩,⟨Z1753,(R Z4990 u127 127),Z1753,Z1753⟩,⟨(R u45 Z2335 45),Z5730,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z244,Z3412,(R (R Z7459 u30 30) u94 94),Z244⟩,⟨Z1005,(R Z4468 u127 127),Z1005,Z1005⟩,⟨(R u109 Z1918 109),(R Z5116 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2552 113),Z5972,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3620,(R (R Z7779 u30 30) u94 94),(R (R Z378 u16 16) u24 24)⟩,⟨(R u87 Z1188 87),(R Z4733 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2061,Z5239,Z2061,Z2061⟩,⟨Z2745,Z6638,Z2745,Z2745⟩⟩,⟨⟨(R u43 Z525 43),Z3831,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u27 Z1371 27),Z4876,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2226 107),Z5413,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 Z2880 128),Z6936,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3184 u30 30) u64 64),(R Z7317 u16 16),(R u65 Z130 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4174 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1782,Z5036,Z1782,Z1782⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5790,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z283,Z3460,(R (R Z7533 u30 30) u94 94),Z283⟩,⟨(R u88 Z1028 88),(R Z4552 u127 127),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1972,(R (R Z5147 u78 78) u127 127),Z1972,Z1972⟩,⟨(R u113 Z2603 113),(R Z6105 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3675,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1254,(R Z4760 u78 78),Z1254,Z1254⟩,⟨Z2081,Z5290,Z2081,Z2081⟩,⟨Z2776,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R Z591 u16 16),Z3879,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1454 124),Z4896,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u43 Z2243 43),(R Z5480 u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2952,(R (R Z7003 u30 30) u94 94),Z2952,Z2952⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2990,(R (R Z7119 u30 30) u94 94),(R u65 Z24 65)⟩,⟨Z615,Z4032,Z615,Z615⟩,⟨Z1572,Z4924,Z1572,Z1572⟩,⟨(R u45 Z2307 45),(R Z5607 u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z178,Z3324,(R Z7371 u16 16),Z178⟩,⟨Z921,(R Z4252 u127 127),Z921,Z921⟩,⟨Z1860,(R Z5065 u78 78),Z1860,Z1860⟩,⟨(R u113 Z2507 113),Z5824,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3521,Z7692,(R Z324 u23 23)⟩,⟨Z1101,Z4656,Z1101,Z1101⟩,⟨Z1995,(R Z5179 u78 78),Z1995,Z1995⟩,⟨Z2664,Z6372,Z2664,Z2664⟩⟩,⟨⟨Z471,Z3758,Z471,Z471⟩,⟨Z1316,Z4793,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5320,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2817 87),(R (R Z6848 u30 30) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R u124 Z3091 124) 128),(R Z7180 u16 16),(R u1 Z41 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4104,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64),Z4957,(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64)⟩,⟨(R u109 Z2323 109),(R Z5642 u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3382,Z7408,(R u1 Z200 1)⟩,⟨(R u87 Z969 87),(R Z4366 u127 127),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1881,(R Z5086 u78 78),Z1881,Z1881⟩,⟨(R u49 Z2524 49),Z5848,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z344,Z3589,Z7750,Z344⟩,⟨(R Z1146 u94 94),Z4696,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2049,Z5206,Z2049,Z2049⟩,⟨(R u49 Z2700 49),(R (R Z6584 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z505,Z3800,Z505,Z505⟩,⟨(R Z1354 u94 94),(R Z4837 u127 127),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2205,(R Z5389 u127 127),Z2205,Z2205⟩,⟨(R (R Z2866 u24 24) u64 64),Z6902,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨Z88,(R u109 Z3137 109),(R Z7293 u16 16),Z88⟩,⟨Z772,(R Z4140 u78 78),Z772,Z772⟩,⟨Z1768,Z5007,Z1768,Z1768⟩,⟨(R u45 Z2339 45),(R Z5737 u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z256,Z3420,Z7475,Z256⟩,⟨(R Z1015 u24 24),Z4530,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 Z1931 109),(R Z5121 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2556 113),Z5998,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3637,(R (R Z7784 u30 30) u94 94),(R u88 Z382 88)⟩,⟨(R u87 Z1194 87),Z4743,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2065,Z5245,Z2065,Z2065⟩,⟨Z2749,Z6723,Z2749,Z2749⟩⟩,⟨⟨(R u107 Z545 107),Z3847,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1383 27),Z4881,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2230 107),Z5438,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 (R u88 Z2884 88) 128),Z6949,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩⟩,⟨⟨⟨Z147,(R u128 Z3195 128),(R Z7348 u16 16),Z147⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4186 u78 78) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1801 43),(R Z5041 u127 127),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2457 u16 16),Z5796,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z292,Z3465,(R (R Z7537 u30 30) u94 94),Z292⟩,⟨(R u88 Z1032 88),Z4604,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1979,(R Z5160 u78 78),Z1979,Z1979⟩,⟨(R u113 Z2613 113),(R (R Z6198 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z3690,Z406,Z406⟩,⟨Z1273,(R Z4764 u78 78),Z1273,Z1273⟩,⟨Z2086,Z5296,Z2086,Z2086⟩,⟨Z2780,(R Z6776 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z596,Z3883,Z596,Z596⟩,⟨Z1466,(R Z4903 u127 127),Z1466,Z1466⟩,⟨(R u43 Z2249 43),Z5486,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2965,(R (R Z7007 u30 30) u94 94),Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2999,(R (R Z7137 u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R u45 Z622 45),(R Z4045 u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u32 (R u27 Z1578 27) 32),Z4931,(R u32 (R u27 Z1578 27) 32),(R u32 (R u27 Z1578 27) 32)⟩,⟨(R u45 Z2311 45),(R Z5624 u127 127),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z183,Z3328,(R Z7377 u16 16),Z183⟩,⟨Z926,Z4284,Z926,Z926⟩,⟨Z1866,(R Z5069 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2511 113),Z5830,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3527,(R (R Z7701 u30 30) u94 94),(R u87 Z329 87)⟩,⟨(R (R Z1117 u24 24) u30 30),Z4674,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2015,(R Z5185 u78 78),Z2015,Z2015⟩,⟨Z2670,(R (R Z6498 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z477,Z3762,Z477,Z477⟩,⟨Z1323,Z4804,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5325,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2829 87),(R (R Z6852 u30 30) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 (R u124 Z3096 124) 128),(R Z7185 u16 16),(R u1 Z45 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4118 u127 127),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4961,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2327 109),Z5648,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3390,Z7447,(R u65 Z225 65)⟩,⟨Z991,Z4448,Z991,Z991⟩,⟨Z1885,(R Z5093 u78 78),Z1885,Z1885⟩,⟨(R u49 Z2528 49),(R Z5856 u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z3596,(R (R Z7769 u30 30) u94 94),Z353⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4708 u127 127),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2053,Z5214,Z2053,Z2053⟩,⟨(R u113 Z2714 113),(R (R Z6588 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z509,Z3818,Z509,Z509⟩,⟨(R Z1358 u94 94),Z4857,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2213 43),(R Z5396 u127 127),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 Z2871 128),(R Z6918 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3151 109),(R Z7302 u16 16),(R u65 Z115 65)⟩,⟨Z776,(R Z4156 u78 78),Z776,Z776⟩,⟨Z1772,Z5023,Z1772,Z1772⟩,⟨(R u109 Z2360 109),(R Z5742 u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z263,Z3437,Z7483,Z263⟩,⟨(R u88 Z1020 88),Z4538,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1955,(R (R Z5126 u78 78) u127 127),Z1955,Z1955⟩,⟨Z2575,Z6062,Z2575,Z2575⟩⟩,⟨⟨Z386,Z3654,(R (R Z7789 u30 30) u94 94),Z386⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4749,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2069,Z5264,Z2069,Z2069⟩,⟨Z2757,Z6740,Z2757,Z2757⟩⟩,⟨⟨(R Z559 u91 91),Z3866,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1416 27),Z4885,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u107 Z2235 107),Z5459,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),(R (R Z6983 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z159,(R Z3234 u64 64),(R Z7354 u16 16),Z159⟩,⟨(R u113 (R u65 Z872 65) 113),Z4204,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5046 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u128 Z2475 128),Z5803,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z297 u78 78),Z3491,Z7557,(R Z297 u78 78)⟩,⟨Z1039,(R Z4619 u127 127),Z1039,Z1039⟩,⟨Z1983,(R Z5165 u78 78),Z1983,Z1983⟩,⟨Z2628,(R (R (R Z6258 u16 16) u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z437 65),Z3708,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1290,Z4771,Z1290,Z1290⟩,⟨Z2091,Z5301,Z2091,Z2091⟩,⟨Z2784,Z6786,Z2784,Z2784⟩⟩,⟨⟨Z603,Z3966,Z603,Z603⟩,⟨Z1492,(R Z4908 u78 78),Z1492,Z1492⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5494,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z2972 u60 60),(R Z7058 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z2983 124),(R Z7064 u16 16),(R u1 Z8 1)⟩,⟨Z608,(R Z3980 u78 78),Z608,Z608⟩,⟨Z1510,(R Z4915 u78 78),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5502 u127 127),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z164,(R u128 (R u124 Z3302 124) 128),(R (R (R Z7362 u16 16) u30 30) u94 94),Z164⟩,⟨Z901,Z4236,Z901,Z901⟩,⟨Z1837,(R Z5053 u127 127),Z1837,Z1837⟩,⟨Z2483,(R Z5813 u127 127),Z2483,Z2483⟩⟩,⟨⟨Z304,Z3500,(R (R Z7598 u30 30) u94 94),Z304⟩,⟨(R u87 Z1070 87),Z4632,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1988,(R (R Z5171 u78 78) u127 127),Z1988,Z1988⟩,⟨Z2651,Z6296,Z2651,Z2651⟩⟩,⟨⟨Z459,Z3718,Z459,Z459⟩,⟨Z1305,Z4782,Z1305,Z1305⟩,⟨Z2096,Z5308,Z2096,Z2096⟩,⟨Z2792,Z6802,Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R u124 Z3079 124) 128),(R (R Z7142 u30 30) u94 94),(R u65 Z34 65)⟩,⟨(R u45 Z634 45),Z4054,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,Z4937,Z1588,Z1588⟩,⟨(R u109 Z2316 109),Z5632,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z188,Z3357,(R Z7384 u16 16),Z188⟩,⟨Z932,Z4308,Z932,Z932⟩,⟨Z1874,(R Z5077 u78 78),Z1874,Z1874⟩,⟨(R u113 Z2516 113),Z5838,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3560,(R (R Z7735 u30 30) u94 94),(R u87 Z334 87)⟩,⟨(R u88 Z1125 88),Z4686,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2022,Z5193,Z2022,Z2022⟩,⟨Z2677,Z6551,Z2677,Z2677⟩⟩,⟨⟨Z485,Z3769,Z485,Z485⟩,⟨Z1337,(R Z4812 u127 127),Z1337,Z1337⟩,⟨Z2177,Z5350,Z2177,Z2177⟩,⟨Z2843,Z6869,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 Z3108 45),(R (R Z7239 u30 30) u94 94),(R u65 Z66 65)⟩,⟨(R Z749 u16 16),(R Z4126 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,Z4986,Z1731,Z1731⟩,⟨(R u45 Z2332 45),(R Z5724 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3397,(R (R Z7456 u30 30) u94 94),(R u65 Z233 65)⟩,⟨Z999,(R Z4465 u127 127),Z999,Z999⟩,⟨Z1890,(R Z5098 u78 78),Z1890,Z1890⟩,⟨(R u113 Z2549 113),(R Z5865 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3617,(R (R Z7776 u30 30) u94 94),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z4720 u127 127),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2058,Z5220,Z2058,Z2058⟩,⟨Z2731,Z6610,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z519 43),Z3828,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1365 27),Z4872,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2223 43),(R Z5407 u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z2877 128),(R Z6927 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3180 u30 30) u64 64),(R Z7314 u16 16),(R u65 Z126 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4168 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1779,Z5032,Z1779,Z1779⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5749 u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z272,Z3455,Z7526,Z272⟩,⟨Z1025,(R Z4549 u127 127),Z1025,Z1025⟩,⟨Z1965,(R Z5143 u78 78),Z1965,Z1965⟩,⟨(R u49 Z2588 49),Z6074,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3670,Z7819,(R u88 Z393 88)⟩,⟨(R u88 Z1243 88),(R Z4755 u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2078,(R Z5284 u127 127),Z2078,Z2078⟩,⟨Z2772,(R Z6764 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R Z588 u16 16),Z3876,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u32 Z1425 32),Z4892,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 Z2240 107),Z5475,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),Z6997,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z2987 124),(R (R Z7086 u30 30) u94 94),(R u65 Z21 65)⟩,⟨Z612,Z4000,Z612,Z612⟩,⟨(R Z1516 u94 94),(R (R Z4920 u78 78) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),Z5603,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z175,Z3319,(R (R (R Z7366 u16 16) u30 30) u94 94),Z175⟩,⟨Z907,(R Z4249 u127 127),Z907,Z907⟩,⟨Z1856,(R Z5060 u78 78),Z1856,Z1856⟩,⟨(R u49 Z2496 49),Z5819,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z318,Z3510,(R (R Z7602 u30 30) u94 94),Z318⟩,⟨(R u87 Z1083 87),(R Z4648 u127 127),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1992,(R Z5176 u78 78),Z1992,Z1992⟩,⟨(R u124 Z2659 124),Z6332,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z465,Z3735,Z465,Z465⟩,⟨Z1310,Z4788,Z1310,Z1310⟩,⟨Z2100,Z5316,Z2100,Z2100⟩,⟨(R Z2809 u23 23),(R (R Z6839 u30 30) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3087 124),(R Z7174 u16 16),(R u1 Z38 1)⟩,⟨(R u109 Z663 109),Z4092,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),Z4948,(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32)⟩,⟨(R u109 Z2320 109),Z5638,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z192,Z3375,(R (R Z7402 u30 30) u94 94),Z192⟩,⟨(R u27 Z945 27),Z4344,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1878,(R Z5082 u78 78),Z1878,Z1878⟩,⟨(R u113 Z2521 113),Z5843,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,Z3575,(R (R Z7739 u30 30) u94 94),Z341⟩,⟨(R u88 Z1134 88),(R Z4691 u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2046,Z5202,Z2046,Z2046⟩,⟨(R u49 Z2688 49),(R (R Z6578 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z499,Z3794,Z499,Z499⟩,⟨Z1347,Z4833,Z1347,Z1347⟩,⟨Z2202,(R Z5372 u127 127),Z2202,Z2202⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6892 u30 30) u94 94),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u45 Z3117 45),(R (R Z7260 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z755,(R Z4131 u78 78),Z755,Z755⟩,⟨Z1754,Z5004,Z1754,Z1754⟩,⟨(R u45 Z2336 45),(R Z5731 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z247,Z3415,Z7463,Z247⟩,⟨Z1009,Z4520,Z1009,Z1009⟩,⟨(R u109 Z1924 109),(R Z5118 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2553 113),Z5976,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3632,(R (R Z7780 u30 30) u94 94),(R (R Z379 u16 16) u24 24)⟩,⟨(R u87 Z1189 87),Z4734,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2062,Z5241,Z2062,Z2062⟩,⟨Z2746,Z6658,Z2746,Z2746⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z3832,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1374 27),Z4877,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u107 Z2227 107),(R Z5414 u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 (R u88 Z2881 88) 128),(R (R Z6937 u30 30) u94 94),(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩⟩,⟨⟨⟨Z139,(R u128 Z3185 128),(R (R (R Z7323 u16 16) u30 30) u94 94),Z139⟩,⟨(R Z828 u96 96),(R Z4176 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1784,Z5037,Z1784,Z1784⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5791,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z285,Z3462,(R (R Z7534 u30 30) u94 94),Z285⟩,⟨Z1029,Z4592,Z1029,Z1029⟩,⟨Z1973,(R Z5157 u78 78),Z1973,Z1973⟩,⟨(R u113 Z2604 113),(R Z6108 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3677,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u27 Z1255 27),(R Z4761 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2082,(R Z5291 u127 127),Z2082,Z2082⟩,⟨Z2777,(R Z6772 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z592,Z3880,Z592,Z592⟩,⟨(R u124 Z1455 124),(R Z4897 u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u43 Z2244 43),Z5481,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2953,(R (R Z7004 u30 30) u94 94),Z2953,Z2953⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2991,(R (R Z7128 u30 30) u94 94),(R u65 Z25 65)⟩,⟨Z616,Z4036,Z616,Z616⟩,⟨(R u32 (R u27 Z1573 27) 32),Z4926,(R u32 (R u27 Z1573 27) 32),(R u32 (R u27 Z1573 27) 32)⟩,⟨(R u45 Z2308 45),Z5617,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z180,Z3325,(R Z7372 u16 16),Z180⟩,⟨Z922,Z4254,Z922,Z922⟩,⟨Z1862,(R Z5066 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2508 113),Z5826,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3522,(R (R Z7698 u30 30) u94 94),(R Z325 u23 23)⟩,⟨Z1102,Z4668,Z1102,Z1102⟩,⟨Z1996,(R Z5181 u78 78),Z1996,Z1996⟩,⟨(R u124 Z2665 124),Z6384,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z472,Z3759,Z472,Z472⟩,⟨Z1317,Z4797,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5321,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2819,(R (R Z6849 u30 30) u94 94),Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3092 124),(R Z7181 u16 16),(R u1 Z42 1)⟩,⟨(R Z693 u16 16),Z4108,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),Z4958,(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64)⟩,⟨(R u109 Z2324 109),Z5643,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3384,(R (R Z7414 u30 30) u94 94),(R u1 Z206 1)⟩,⟨(R u87 Z981 87),(R Z4368 u127 127),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1882,(R (R Z5087 u78 78) u127 127),Z1882,Z1882⟩,⟨(R u49 Z2525 49),(R Z5852 u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3591,Z7754,(R u87 Z345 87)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4702,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2050,(R Z5207 u127 127),Z2050,Z2050⟩,⟨(R u113 Z2708 113),(R (R Z6585 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3810,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1355 u94 94),Z4853,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2206,Z5391,Z2206,Z2206⟩,⟨Z2867,(R (R Z6908 u30 30) u94 94),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 Z3139 109),(R Z7297 u16 16),(R u1 Z89 1)⟩,⟨Z773,(R Z4146 u78 78),Z773,Z773⟩,⟨Z1769,Z5008,Z1769,Z1769⟩,⟨(R u109 Z2356 109),Z5738,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z258,Z3432,Z7476,Z258⟩,⟨(R u88 Z1016 88),Z4532,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1939,(R Z5122 u78 78),Z1939,Z1939⟩,⟨(R u113 Z2557 113),Z6000,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z383,Z3639,(R (R Z7785 u30 30) u94 94),Z383⟩,⟨(R u87 Z1200 87),Z4745,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2066,(R Z5246 u127 127),Z2066,Z2066⟩,⟨Z2750,Z6724,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z547 107),Z3848,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1385 27),(R Z4882 u127 127),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2232 107),Z5441,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u88 Z2885 88),(R (R Z6950 u30 30) u94 94),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨Z151,(R u128 Z3198 128),(R Z7349 u16 16),Z151⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4188 u78 78) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1804 43),Z5042,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5797,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z3467,Z7552,(R Z294 u78 78)⟩,⟨(R u88 Z1033 88),Z4616,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1980,(R Z5161 u78 78),Z1980,Z1980⟩,⟨(R u113 Z2616 113),(R (R Z6200 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3691,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,(R Z4766 u78 78),Z1279,Z1279⟩,⟨Z2087,(R Z5297 u127 127),Z2087,Z2087⟩,⟨Z2781,(R Z6777 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z597,Z3884,Z597,Z597⟩,⟨Z1477,(R Z4904 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2251 43),(R Z5487 u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2968 u60 60),Z7010,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u43 Z3016 43),(R (R Z7138 u30 30) u94 94),(R u65 Z29 65)⟩,⟨(R u45 Z625 45),(R Z4046 u127 127),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u32 (R u27 Z1579 27) 32),Z4932,(R u32 (R u27 Z1579 27) 32),(R u32 (R u27 Z1579 27) 32)⟩,⟨(R u45 Z2312 45),Z5625,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z184,Z3339,(R Z7378 u16 16),Z184⟩,⟨Z927,Z4292,Z927,Z927⟩,⟨Z1867,(R Z5071 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2512 113),(R Z5831 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z330,Z3528,(R (R Z7702 u30 30) u94 94),Z330⟩,⟨(R (R Z1119 u24 24) u30 30),Z4675,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2017,(R (R Z5186 u78 78) u127 127),Z2017,Z2017⟩,⟨(R u124 Z2671 124),(R (R Z6500 u30 30) u94 94),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z478,Z3763,Z478,Z478⟩,⟨Z1327,Z4805,Z1327,Z1327⟩,⟨Z2155,(R Z5326 u127 127),Z2155,Z2155⟩,⟨(R u87 Z2832 87),(R (R Z6853 u30 30) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 (R u124 Z3097 124) 128),(R (R Z7193 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z724,(R Z4119 u127 127),Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4962,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2328 109),(R Z5649 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3392,Z7448,(R u65 Z226 65)⟩,⟨Z992,Z4461,Z992,Z992⟩,⟨Z1886,(R Z5094 u78 78),Z1886,Z1886⟩,⟨(R u49 Z2529 49),Z5858,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3613,(R (R Z7770 u30 30) u94 94),Z354⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4716,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2054,Z5215,Z2054,Z2054⟩,⟨(R u113 Z2718 113),(R (R Z6590 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3823,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1359 u94 94),(R Z4858 u127 127),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2214 43),Z5401,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,(R Z6922 u16 16),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3153 u127 127),(R Z7303 u16 16),(R u65 Z116 65)⟩,⟨Z808,(R Z4160 u78 78),Z808,Z808⟩,⟨Z1774,Z5027,Z1774,Z1774⟩,⟨(R u109 Z2361 109),Z5743,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z267,Z3439,(R (R Z7492 u30 30) u94 94),Z267⟩,⟨(R u88 Z1021 88),Z4540,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1956,(R Z5139 u78 78),Z1956,Z1956⟩,⟨(R u49 Z2576 49),(R (R Z6066 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u88 Z387 88),Z3656,(R (R Z7791 u30 30) u94 94),(R u88 Z387 88)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z4750 u127 127),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2071,Z5266,Z2071,Z2071⟩,⟨Z2763,(R Z6748 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨(R u32 (R u27 Z1418 27) 32),Z4887,(R u32 (R u27 Z1418 27) 32),(R u32 (R u27 Z1418 27) 32)⟩,⟨(R u107 Z2236 107),Z5462,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2921 113),(R (R Z6992 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z160,(R Z3235 u64 64),(R Z7356 u16 16),Z160⟩,⟨(R u113 (R u65 Z875 65) 113),Z4220,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z5047,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u128 Z2477 128),Z5805,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z298 u78 78),Z3493,Z7558,(R Z298 u78 78)⟩,⟨Z1042,(R Z4620 u127 127),Z1042,Z1042⟩,⟨Z1984,(R Z5166 u78 78),Z1984,Z1984⟩,⟨Z2640,(R (R (R Z6260 u16 16) u30 30) u94 94),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z440 65),Z3710,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1299,Z4773,Z1299,Z1299⟩,⟨Z2092,(R Z5302 u127 127),Z2092,Z2092⟩,⟨Z2785,Z6788,Z2785,Z2785⟩⟩,⟨⟨Z604,(R Z3970 u127 127),Z604,Z604⟩,⟨Z1503,(R Z4910 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2272 107),Z5497,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z2973 124),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z2984 124),(R Z7065 u16 16),(R u1 Z18 1)⟩,⟨Z609,Z3984,Z609,Z609⟩,⟨(R Z1513 u94 94),(R Z4916 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),Z5504,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z165,(R u128 (R u124 Z3307 124) 128),(R (R (R Z7363 u16 16) u30 30) u94 94),Z165⟩,⟨Z904,Z4240,Z904,Z904⟩,⟨Z1849,(R Z5056 u127 127),Z1849,Z1849⟩,⟨(R u49 Z2490 49),(R Z5816 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z305,Z3501,(R (R Z7599 u30 30) u94 94),Z305⟩,⟨(R u87 Z1071 87),Z4636,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1989,(R Z5172 u78 78),Z1989,Z1989⟩,⟨(R Z2652 u60 60),Z6312,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z460,Z3719,Z460,Z460⟩,⟨(R Z1306 u91 91),(R Z4783 u127 127),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2097,(R Z5309 u127 127),Z2097,Z2097⟩,⟨Z2793,Z6803,Z2793,Z2793⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3080 124),(R (R Z7143 u30 30) u94 94),Z35⟩,⟨(R u109 Z657 109),Z4056,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1591 27),Z4944,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2317 109),Z5633,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z189,Z3359,(R Z7388 u16 16),Z189⟩,⟨Z933,(R Z4309 u127 127),Z933,Z933⟩,⟨Z1875,(R Z5079 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2517 113),Z5839,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3563,(R (R Z7736 u30 30) u94 94),Z335⟩,⟨Z1127,Z4688,Z1127,Z1127⟩,⟨Z2023,Z5197,Z2023,Z2023⟩,⟨Z2681,(R (R Z6570 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z488,Z3773,Z488,Z488⟩,⟨Z1341,Z4827,Z1341,Z1341⟩,⟨Z2178,(R Z5351 u127 127),Z2178,Z2178⟩,⟨Z2846,Z6874,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 Z3111 45),(R (R Z7248 u30 30) u94 94),(R u65 Z67 65)⟩,⟨Z751,(R Z4128 u78 78),Z751,Z751⟩,⟨Z1742,Z4987,Z1742,Z1742⟩,⟨(R u45 Z2333 45),Z5726,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3399,(R (R Z7457 u30 30) u94 94),(R u65 Z237 65)⟩,⟨Z1003,(R Z4466 u127 127),Z1003,Z1003⟩,⟨(R u45 Z1892 45),(R Z5100 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2550 113),(R Z5868 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3618,(R (R Z7777 u30 30) u94 94),(R Z375 u16 16)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z4730 u127 127),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2059,(R Z5221 u127 127),Z2059,Z2059⟩,⟨Z2734,Z6612,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z521 43),Z3829,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1366 27),Z4874,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2224 43),Z5410,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R Z6928 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3181 u30 30) u64 64),(R Z7315 u16 16),(R u65 Z127 65)⟩,⟨(R Z825 u78 78),(R Z4170 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1780,Z5034,Z1780,Z1780⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5752 u127 127),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z276,Z3456,(R (R Z7531 u30 30) u94 94),Z276⟩,⟨(R u88 Z1026 88),(R Z4550 u127 127),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1967,(R Z5144 u78 78),Z1967,Z1967⟩,⟨(R u49 Z2591 49),Z6078,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z394,Z3671,Z7828,Z394⟩,⟨(R u88 Z1246 88),(R Z4757 u78 78),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2079,Z5286,Z2079,Z2079⟩,⟨Z2774,(R Z6765 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z589,Z3877,Z589,Z589⟩,⟨(R u32 Z1430 32),(R Z4893 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 Z2241 107),Z5477,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,(R (R Z7001 u30 30) u94 94),Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z2988 124),Z7089,(R u65 Z22 65)⟩,⟨Z613,Z4008,Z613,Z613⟩,⟨(R Z1517 u94 94),Z4921,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2301 45),Z5604,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z176,Z3321,(R (R (R Z7367 u16 16) u30 30) u94 94),Z176⟩,⟨Z908,(R Z4250 u127 127),Z908,Z908⟩,⟨Z1858,(R Z5062 u78 78),Z1858,Z1858⟩,⟨(R u49 Z2505 49),(R Z5822 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3517,(R (R Z7603 u30 30) u94 94),(R Z321 u23 23)⟩,⟨Z1093,Z4650,Z1093,Z1093⟩,⟨Z1993,(R (R Z5177 u78 78) u127 127),Z1993,Z1993⟩,⟨(R u124 Z2662 124),(R (R Z6366 u30 30) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z466,Z3739,Z466,Z466⟩,⟨Z1311,Z4791,Z1311,Z1311⟩,⟨Z2101,Z5318,Z2101,Z2101⟩,⟨(R Z2810 u23 23),Z6842,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u124 Z3089 124) 128),(R Z7178 u16 16),(R u1 Z39 1)⟩,⟨(R u109 Z664 109),Z4096,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u32 (R (R Z1647 u24 24) u30 30) 32) u64 64),Z4950,(R (R u32 (R (R Z1647 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1647 u24 24) u30 30) 32) u64 64)⟩,⟨(R u109 Z2321 109),Z5639,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z193,Z3378,Z7405,Z193⟩,⟨(R Z959 u23 23),Z4362,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1879,(R Z5083 u78 78),Z1879,Z1879⟩,⟨Z2522,Z5845,Z2522,Z2522⟩⟩,⟨⟨(R u87 Z342 87),Z3578,Z7742,(R u87 Z342 87)⟩,⟨(R u88 Z1137 88),(R Z4692 u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2047,Z5203,Z2047,Z2047⟩,⟨(R u49 Z2693 49),(R (R Z6580 u30 30) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z500,Z3795,Z500,Z500⟩,⟨Z1348,Z4834,Z1348,Z1348⟩,⟨Z2203,Z5384,Z2203,Z2203⟩,⟨(R (R Z2864 u24 24) u64 64),Z6893,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u45 Z3119 45),(R (R Z7261 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z756,(R Z4132 u78 78),Z756,Z756⟩,⟨Z1755,Z5005,Z1755,Z1755⟩,⟨(R u45 Z2337 45),Z5732,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z249,Z3417,Z7468,Z249⟩,⟨(R Z1010 u24 24),Z4524,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 Z1925 109),(R Z5119 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2554 113),(R (R Z5994 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z380,Z3633,(R (R Z7782 u30 30) u94 94),Z380⟩,⟨(R u87 Z1190 87),Z4736,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2063,Z5242,Z2063,Z2063⟩,⟨Z2747,(R Z6715 u16 16),Z2747,Z2747⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z3842,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1381 27),Z4878,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 Z2228 107),(R Z5417 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u88 Z2882 88),Z6939,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨Z141,(R u128 Z3186 128),(R Z7328 u16 16),Z141⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4182 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u43 Z1789 43),Z5038,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2435,Z5792,Z2435,Z2435⟩⟩,⟨⟨Z286,Z3463,(R (R Z7535 u30 30) u94 94),Z286⟩,⟨Z1030,Z4596,Z1030,Z1030⟩,⟨Z1975,(R Z5158 u78 78),Z1975,Z1975⟩,⟨(R u113 Z2605 113),(R (R Z6134 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u88 Z399 88),Z3680,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u27 Z1266 27),(R Z4762 u78 78),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2084,Z5292,Z2084,Z2084⟩,⟨Z2778,(R Z6774 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z593,Z3881,Z593,Z593⟩,⟨(R u124 Z1459 124),Z4899,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2246 43),Z5482,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2963,(R (R Z7005 u30 30) u94 94),Z2963,Z2963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2992,Z7131,(R u65 Z26 65)⟩,⟨Z617,Z4042,Z617,Z617⟩,⟨(R u32 Z1575 32),Z4928,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 Z2309 45),Z5618,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z181,Z3326,(R Z7373 u16 16),Z181⟩,⟨Z923,Z4262,Z923,Z923⟩,⟨Z1863,(R Z5067 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2509 113),(R Z5827 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3524,(R (R Z7699 u30 30) u94 94),(R Z326 u23 23)⟩,⟨Z1105,(R Z4672 u127 127),Z1105,Z1105⟩,⟨Z2003,(R (R Z5182 u78 78) u127 127),Z2003,Z2003⟩,⟨(R u124 Z2668 124),(R (R Z6414 u30 30) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z475,Z3760,Z475,Z475⟩,⟨Z1321,(R Z4798 u127 127),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5322,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2820 87),(R (R Z6850 u30 30) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3093 124),(R Z7182 u16 16),(R u1 Z43 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4116,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64),Z4959,(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64)⟩,⟨(R u109 Z2325 109),Z5645,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3385,(R (R Z7435 u30 30) u94 94),(R u1 Z207 1)⟩,⟨(R Z986 u91 91),Z4444,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1883,(R Z5089 u78 78),Z1883,Z1883⟩,⟨(R u49 Z2526 49),Z5853,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3593,Z7755,(R u87 Z346 87)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z4704,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2051,Z5209,Z2051,Z2051⟩,⟨(R u113 Z2712 113),(R (R Z6586 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3813,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1356 u94 94),Z4854,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2210 43),Z5392,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2869,Z6910,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u109 Z3141 109),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z774,(R Z4148 u78 78),Z774,Z774⟩,⟨Z1770,Z5010,Z1770,Z1770⟩,⟨(R u109 Z2357 109),Z5739,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z261,Z3433,Z7479,Z261⟩,⟨Z1017,Z4534,Z1017,Z1017⟩,⟨Z1943,(R Z5123 u78 78),Z1943,Z1943⟩,⟨(R u113 Z2558 113),Z6012,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z384,Z3641,(R (R Z7787 u30 30) u94 94),Z384⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4746,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2067,Z5262,Z2067,Z2067⟩,⟨Z2754,(R Z6732 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z551 107),Z3854,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1413,Z4883,Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R Z5442 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u88 Z2886 88) 128),Z6953,(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩⟩,⟨⟨⟨Z152,(R Z3209 u94 94),(R Z7350 u16 16),Z152⟩,⟨(R u49 (R u1 Z850 1) 49),Z4192,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),Z5043,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5798,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z3488,Z7553,(R Z295 u78 78)⟩,⟨(R u88 Z1034 88),(R Z4617 u127 127),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1981,(R Z5163 u78 78),Z1981,Z1981⟩,⟨(R u113 Z2617 113),(R Z6254 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z429,Z3696,Z429,Z429⟩,⟨Z1286,(R (R Z4767 u78 78) u127 127),Z1286,Z1286⟩,⟨Z2088,Z5298,Z2088,Z2088⟩,⟨Z2782,(R (R Z6784 u30 30) u94 94),Z2782,Z2782⟩⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,⟨(R Z1489 u30 30),(R Z4905 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2269 107),Z5492,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2970 u60 60),(R (R Z7044 u30 30) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u43 (R u27 Z3018 27) 43),(R (R Z7139 u30 30) u94 94),(R u65 Z30 65)⟩,⟨(R u45 Z627 45),(R Z4047 u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u32 Z1582 32),Z4933,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2313 109),Z5626,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z185,Z3351,(R Z7379 u16 16),Z185⟩,⟨Z929,Z4305,Z929,Z929⟩,⟨Z1869,(R (R Z5072 u78 78) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2513 113),Z5833,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z3531,(R (R Z7703 u30 30) u94 94),Z331⟩,⟨(R (R Z1121 u24 24) u30 30),Z4676,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2018,(R Z5188 u78 78),Z2018,Z2018⟩,⟨(R u124 Z2672 124),(R (R Z6534 u30 30) u94 94),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z481,Z3764,Z481,Z481⟩,⟨(R Z1330 u30 30),Z4806,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2171,Z5346,Z2171,Z2171⟩,⟨(R Z2834 u127 127),(R (R Z6854 u30 30) u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3098 124),Z7195,(R u65 Z63 65)⟩,⟨(R Z746 u16 16),(R Z4120 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4964,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2329,(R Z5652 u127 127),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z227 65),Z3393,(R (R Z7453 u30 30) u94 94),(R u65 Z227 65)⟩,⟨Z993,Z4462,Z993,Z993⟩,⟨Z1887,(R Z5095 u78 78),Z1887,Z1887⟩,⟨(R u49 Z2530 49),(R Z5859 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z357,Z3614,(R (R Z7771 u30 30) u94 94),Z357⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z4717 u127 127),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2055,Z5216,Z2055,Z2055⟩,⟨(R u113 Z2719 113),(R (R Z6592 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3825,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1361 27),Z4868,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2218 43),(R Z5402 u127 127),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u88 Z2873 88),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3158,(R Z7304 u16 16),(R u65 Z117 65)⟩,⟨Z810,(R Z4162 u78 78),Z810,Z810⟩,⟨Z1775,(R Z5028 u127 127),Z1775,Z1775⟩,⟨(R u109 Z2363 109),Z5745,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z268,Z3451,(R (R Z7513 u30 30) u94 94),Z268⟩,⟨(R u88 Z1022 88),Z4545,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1959,(R Z5140 u78 78),Z1959,Z1959⟩,⟨(R u49 Z2577 49),(R (R Z6068 u30 30) u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u88 Z389 88),Z3658,(R (R Z7792 u30 30) u94 94),(R u88 Z389 88)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z4751 u78 78),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2072,(R Z5267 u127 127),Z2072,Z2072⟩,⟨Z2768,(R (R Z6755 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z579,Z3873,Z579,Z579⟩,⟨(R u32 (R u27 Z1419 27) 32),(R Z4888 u127 127),(R u32 (R u27 Z1419 27) 32),(R u32 (R u27 Z1419 27) 32)⟩,⟨(R u107 Z2237 107),(R Z5463 u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2924 113),Z6993,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z161,(R Z3236 u64 64),(R Z7357 u16 16),Z161⟩,⟨(R u113 (R u65 Z876 65) 113),Z4224,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),Z5049,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u128 Z2478 128),(R Z5806 u127 127),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R Z299 u78 78),Z3495,(R (R Z7579 u30 30) u94 94),(R Z299 u78 78)⟩,⟨(R Z1063 u23 23),Z4624,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1985,(R Z5167 u78 78),Z1985,Z1985⟩,⟨Z2647,(R Z6266 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z446 65),Z3713,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1301 u91 91),Z4778,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2093,Z5303,Z2093,Z2093⟩,⟨Z2786,Z6790,Z2786,Z2786⟩⟩,⟨⟨Z605,Z3976,Z605,Z605⟩,⟨Z1504,(R Z4912 u78 78),Z1504,Z1504⟩,⟨(R u107 Z2273 107),(R Z5498 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2975 124),(R Z7061 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41885 ok41885)
