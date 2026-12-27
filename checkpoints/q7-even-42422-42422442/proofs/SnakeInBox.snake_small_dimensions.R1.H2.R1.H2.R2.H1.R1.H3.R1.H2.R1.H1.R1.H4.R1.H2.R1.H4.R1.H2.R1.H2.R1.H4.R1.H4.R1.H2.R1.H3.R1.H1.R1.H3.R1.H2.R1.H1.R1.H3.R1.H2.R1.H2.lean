import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s33892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654889996480) (lf 57349) (lf 57349)) (node (lf 10478164980977407000588) (lf 79168327090192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 131954281152576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 8707691943194918322190) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 22541666230281) (lf 3195179) (lf 22541666230281) (lf 22541666230281)) (node (lf 1892519) (lf 900803493190074392) (lf 1892519) (lf 1892519)) (node (lf 112713566560397) (lf 1004392886789505044) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807456308923179341512744) (lf 882795697656070180) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 1135039055815114780) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 5460866824533992112136) (lf 114912724066449) (lf 114912724066449)) (node (lf 1957999) (lf 828752495148138532) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 10603749406) (lf 46732801155093) (lf 46732801155093)) (node (lf 135252279705750) (lf 1080958476085526572) (lf 135252279705750) (lf 135252279705750)) (node (lf 15101272277) (lf 6567707499954620760076) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 882803388063301680) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 88521357598865) (lf 774698304234946576) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729796874249) (lf 131955086458956) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 6272631656766815633428) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325701) (lf 3178809) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 131951596797976) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898083468) (lf 116011631378500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992018976014504) (lf 1062942981286101034) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13892722831) (lf 3195245) (lf 13892722831) (lf 13892722831)) (node (lf 130853293572238) (lf 1134993975837884446) (lf 130853293572238) (lf 130853293572238)) (node (lf 1728659) (lf 9002677715489687502856) (lf 1728659) (lf 1728659)) (node (lf 16175194319) (lf 7674674287159932289060) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910023) (lf 918839882200670272) (lf 1677910023) (lf 1677910023)) (node (lf 106115288604825) (lf 8855392013067104190508) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810635) (lf 1098966279404814348) (lf 1810635) (lf 1810635)) (node (lf 8523849851) (lf 1062977062656868400) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 8855301925681393827856) (lf 319523) (lf 319523)) (node (lf 7969930299079227113608) (lf 9372026969911710318676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564549) (lf 8560054943508725055508) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3195205) (lf 2885804043) (lf 2885804043)) (node (lf 828755251310133384) (lf 11543085084) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 1062965521542905892) (lf 1712209) (lf 1712209)) (node (lf 68727060930661) (lf 936849888300892216) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (node (lf 11216124835161333661712) (lf 8855446048566051340318) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 729171) (lf 765686706665242632) (lf 729171) (lf 729171)) (node (lf 62129722499121) (lf 801731996492890150) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573028832560988180) (lf 13691805772) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 174830805049374) (lf 13690830900) (lf 174830805049374) (lf 174830805049374)) (node (lf 8389402717) (lf 7231889365801174908940) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065756252) (lf 8707746009480191049784) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 1008889885857382424) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336231399437) (lf 1004417075240370184) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986815079) (lf 8707691946493453205524) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217707533) (lf 3457359) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400971) (lf 1080976068271767580) (lf 1400971) (lf 1400971)) (node (lf 62127843418129) (lf 116011630624816) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307900154029) (lf 1099005863165591656) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 720655664502898824) (lf 9663963152) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987412517) (lf 8265006128515753967656) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 8707691939896383438856) (lf 1728711) (lf 1728711)) (node (lf 1990771) (lf 1098971775351783466) (lf 1990771) (lf 1990771))) (node (node (lf 7969822190145161576596) (lf 16107044931) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55530505183301) (lf 8855337980866691924032) (lf 55530505183301) (lf 55530505183301)) (node (lf 1040479) (lf 8707691942095406694412) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550)))) (node (node (node (node (lf 155655) (lf 3162371) (lf 155655) (lf 155655)) (node (lf 1279072873654419468) (lf 1143993478645252112) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5302181895) (lf 113263120072776) (lf 5302181895) (lf 5302181895)) (node (lf 876647) (lf 8781695092272004923406) (lf 876647) (lf 876647))) (node (node (lf 79790579942186610048679940) (lf 3391789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 1134990677303001112) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960662733) (lf 1062965520469164052) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404873) (lf 1098968479770247204) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 130303739125901) (lf 1144052852273938460) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353737) (lf 7674476113383164837896) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574799) (lf 1044925280483147812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 83418980840616371656237060) (lf 918828892922937388) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 105564659515436) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 9002677717688710758412) (lf 15101272217) (lf 15101272217)) (node (lf 134706416615636) (lf 101159230963760) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 94567664025616) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485861384) (lf 9372081008709192351820) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925283) (lf 7231862348601457147924) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 3162431) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128457) (lf 756691601501437980) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 129757338665068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 10737926192) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3244399) (lf 13892706439) (lf 13892706439)) (node (lf 26941055115281) (lf 7600959365160463040542) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762089264516544363790356) (lf 828750301493657608) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911055) (lf 1062939679261179940) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671562903) (lf 12885426211) (lf 10671562903) (lf 10671562903)) (node (lf 2056371) (lf 131952938975276) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 6789140486433576091660) (lf 2056415) (lf 2056415)) (node (lf 16980599027) (lf 8560118010396182773810) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221568645) (lf 3408153) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 109960827043856) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 9298240000213807661152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 828743699055116308) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962468488) (lf 138546787024924) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523155985) (lf 950352991003951142) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722466349) (lf 1098979474886524984) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389090457605750792) (lf 3416479) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1378130076700524562) (lf 138549069316126) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 974931) (lf 828737101985349640) (lf 974931) (lf 974931)) (node (lf 13577312605488242360368) (lf 1098969576328527910) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84122774184073) (lf 13826023502) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028272) (lf 1135020364117164084) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820701) (lf 801717702841729036) (lf 6241820701) (lf 6241820701)) (node (lf 16980599021) (lf 8707908139066776682552) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 9371657641756916432920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 950349690724188172) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 7674728321559367811092) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1008919572671741980) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192721) (lf 1004403883919212594) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091597) (lf 6567788577942053109796) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 936836693155233928) (lf 10939990040) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864341) (lf 109962437656616) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826967) (lf 7674728314962298044424) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 7231952432688632627242) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 112163071557696) (lf 117111747322053) (lf 117111747322053)) (node (lf 2089183) (lf 9002947933666353479692) (lf 2089183) (lf 2089183)) (lf 1148555360443678942)))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399822) (lf 86871082516496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 131954818023496) (lf 15503843527) (lf 15503843527)) (node (lf 106994141370981130044981282) (lf 87970862727188) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869320014209028) (lf 3309873) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26940786663433) (lf 109961363914776) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 122606687879206) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388457) (lf 1044926383753330726) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 87420906365067) (lf 3309923) (lf 87420906365067) (lf 87420906365067)) (node (lf 15906218125) (lf 7527046288075924013086) (lf 15906218125) (lf 15906218125)) (node (lf 8855446076609906966728) (lf 8781289765007005958152) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735787) (lf 801730897786585124) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954846693886673028) (lf 13087637548) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953443865) (lf 8265060173910305767468) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 87970325856268) (lf 761883) (lf 761883)) (node (lf 8523800691) (lf 1098979471933243440) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 1008885487811067920) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595147913) (lf 131955220676686) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876069) (lf 747678905225494548) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3375425) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 10603446300) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717255) (lf 1004396186398179364) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726091) (lf 129753110380592) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 3457393) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695672337) (lf 8855355976573503766558) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 1071944681372106760) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 9002893903664964468772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237139) (lf 1135012670153392192) (lf 1237139) (lf 1237139)) (node (lf 1581229) (lf 139649520484396) (lf 1581229) (lf 1581229)) (node (lf 1728667) (lf 9002749775282748817420) (lf 1728667) (lf 1728667)) (node (lf 17114816747) (lf 8707746006181656166450) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 116557896908816) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302214667) (lf 139654083887216) (lf 5302214667) (lf 5302214667)) (node (lf 15906676933) (lf 1062930883168043028) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3539273) (lf 13624500363) (lf 13624500363)) (node (lf 1342130966025822242) (lf 12885426204) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 62128917192783) (lf 116009885745194) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016382146554406048989228) (lf 936856485370658884) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114908697059469) (lf 3539325) (lf 114908697059469) (lf 114908697059469)) (node (lf 1378164161560985618) (lf 864783491727261736) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 581655) (lf 1062924286098276360) (lf 581655) (lf 581655)) (node (lf 16175194345) (lf 9002839861568947552294) (lf 16175194345) (lf 16175194345))) (node (node (lf 101715631349909) (lf 14228414548) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581241) (lf 15033172020) (lf 1581241) (lf 1581241)) (node (lf 15101305045) (lf 1044912086343614476) (lf 15101305045) (lf 15101305045)) (node (lf 2072797) (lf 1098992666072973374) (lf 2072797) (lf 2072797)))) (node (node (node (lf 1122313) (lf 3326245) (lf 1122313) (lf 1122313)) (node (lf 1324080283297005574) (lf 7379472332187444281368) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100344827885064449117683724) (lf 950360685840629772) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 9002947938064399990804) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3359063) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964941) (lf 1080980466318344220) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858316945) (lf 1099000916571226162) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307497500845) (lf 6567806592340562624548) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403094675) (lf 548892) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741415444) (lf 116559507521576) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9076798002143725928598) (lf 9002947931467330224136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329415221) (lf 1062942977796063274) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2080595987) (lf 17047249022) (lf 2080595987) (lf 2080595987)) (node (lf 117111478853765) (lf 8855365002464456196160) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 87970460073998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114734817)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 999887088878043286) (lf 7084306408210998558736) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1646665) (lf 116561923440716) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 936836693356052500) (lf 1876163) (lf 1876163))) (node (node (lf 92919001325703) (lf 3227955) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061861) (lf 9298077831044803428376) (lf 31339370061861) (lf 31339370061861)) (node (lf 8117504253868195217548) (lf 116010423418930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110461608) (lf 828755800662409258) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956871) (lf 3228009) (lf 9731956871) (lf 9731956871)) (node (lf 16040419471) (lf 9297933719155262193694) (lf 16040419471) (lf 16040419471)) (node (lf 696403) (lf 6567707497755597504520) (lf 696403) (lf 696403)) (node (lf 132507192058063) (lf 8707664933691781955620) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 116558434312324) (lf 548916) (lf 116558434312324) (lf 116558434312324)) (node (lf 11511056563710483300376) (lf 8855364991469339918380) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 614427) (lf 882793497290637324) (lf 614427) (lf 614427)) (node (lf 17114783975) (lf 1062957271447273520) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483134469) (lf 3408145) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079192) (lf 7379562399781945344016) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128106595131529) (lf 9372081009808703979598) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258149) (lf 6789167512429386874900) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3506497) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 1134999473395925020) (lf 101716168319113) (lf 101716168319113)) (node (lf 8191291231262545068174) (lf 1004400584444756004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 936846589766008882) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398543) (lf 3277173) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446929) (lf 8855364983772758523934) (lf 62126769446929) (lf 62126769446929)) (node (lf 8117540287063797563540) (lf 8560027915313891016712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913457) (lf 8707908128071660404772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 927853686511222860) (lf 1253401) (lf 1253401)) (node (lf 16913006764) (lf 12885426228) (lf 16913006764) (lf 16913006764)) (node (lf 9224371956932425629850) (lf 765688905688498188) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 8781713126461723738162) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3522845) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 138548129792016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772278987) (lf 1004379691844468744) (lf 15772278987) (lf 15772278987)) (node (lf 15369543845) (lf 8707664924895688933396) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 3490125) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417387) (lf 1008916274136809500) (lf 1417387) (lf 1417387)) (node (lf 62127843418185) (lf 1062965521945559082) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 1062963872007028816) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520417976457) (lf 3473791) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579237) (lf 1080956277062271016) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827033) (lf 8707664918298619166728) (lf 1827033) (lf 1827033)) (node (lf 132507057856721) (lf 93462649503786) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715631349897) (lf 15033720928) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630403) (lf 7527172407557188288576) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 8707664920497642422284) (lf 16980353237) (lf 16980353237)) (node (lf 69826975227967) (lf 9003074085033454960744) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 13745036271621) (lf 3260711) (lf 13745036271621) (lf 13745036271621)) (node (lf 1384615) (lf 8855211858086892765208) (lf 1384615) (lf 1384615)) (node (lf 114912724082885) (lf 950352989393338382) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 90170691289124) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3391835) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 15033171996) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573265) (lf 1099000916973879352) (lf 123709085573265) (lf 123709085573265)) (node (lf 8855504637150434525356) (lf 7674611236765148987428) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29139004465171) (lf 954849988058570782) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577405095) (lf 139649252048936) (lf 16577405095) (lf 16577405095)) (node (lf 5973385241) (lf 720657313635139596) (lf 5973385241) (lf 5973385241)) (node (lf 64328208916533) (lf 8707908131370195288106) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1302683) (lf 8855121781696298680336) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 116561118134336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305041) (lf 6567779558648170446862) (lf 15101305041) (lf 15101305041)) (lf 16980385985))))) (node (node (node (node (node (lf 90117) (lf 1144052859925168320) (lf 90117) (lf 90117)) (node (lf 1279072873654468628) (lf 864770297587531792) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 8781532962685419290638) (lf 843877) (lf 843877))) (node (node (lf 40133852274697) (lf 3244331) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503515783) (lf 918817891967991832) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871693) (lf 950352989795991572) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282128667113555558440) (lf 936838893184614436) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918828891648401546) (lf 3440993) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125925) (lf 1144046255204073500) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353741) (lf 720652915320127496) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574827) (lf 90164114620452) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 29139004465157) (lf 13087522846) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107986675349635222) (lf 11543150636) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564368585) (lf 6789068428839538032652) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461525) (lf 1044932977064558640) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1335435) (lf 3178761) (lf 1335435) (lf 1335435)) (node (lf 106113677910169) (lf 7379472327789397770256) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485877828) (lf 9372026965513663807564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892515) (lf 738671705970737172) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370117) (lf 3211577) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 9298239960631389061144) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 116012436684880) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 1098971778305130538) (lf 1925227) (lf 1925227))) (node (node (lf 10671480971) (lf 3244397) (lf 10671480971) (lf 10671480971)) (node (lf 15973302414) (lf 7822284265248361283614) (lf 15973302414) (lf 15973302414)) (node (lf 1744981) (lf 738678308946083848) (lf 1744981) (lf 1744981)) (node (lf 17114718443) (lf 8560118002699601379364) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563219) (lf 927847087293972544) (lf 2080563219) (lf 2080563219)) (node (lf 105565532782744) (lf 116559775957036) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056413) (lf 6272631652368769122316) (lf 2056413) (lf 2056413)) (node (lf 8389615723) (lf 1099005860212703280) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 105562780467216) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 138552693194836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564517) (lf 8707628896098669903892) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468516) (lf 1135001672419213340) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523156041) (lf 1062972118612672548) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722662989) (lf 1044936279357980728) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10035244958226898321416) (lf 3219847) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11216124835161333628944) (lf 123155906297886) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 729159) (lf 7674611221371986198536) (lf 729159) (lf 729159)) (node (lf 62129454063665) (lf 828753594659766310) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573028832560988168) (lf 13825064995) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 1135019264605519924) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 8560054939110678544396) (lf 6510321693) (lf 6510321693)) (node (lf 1711436586065690716) (lf 9002893914660080746552) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 9597689991) (lf 9597689991)) (node (lf 125905424130181) (lf 10200776728) (lf 125905424130181) (lf 125905424130181)) (node (lf 59928551710733) (lf 950340894631034892) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274567) (lf 9002839851673342902292) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932933) (lf 3490127) (lf 42333143932933) (lf 42333143932933)) (node (lf 1925291) (lf 13690830876) (lf 1925291) (lf 1925291)) (node (lf 62128917192777) (lf 129756532932656) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 1071986464424575084) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7674566190327676371080) (lf 10939924496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987412501) (lf 8855301938875533361192) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 9002839845076273135624) (lf 2023635) (lf 2023635)) (node (lf 7852679219) (lf 6789203553321033809962) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822186296669536392) (lf 16107724912) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681079912863791333380) (lf 109964048269376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 9002839847275296391180) (lf 778271) (lf 778271)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 6198817656675055681552) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 116561655005256) (lf 13893181639) (lf 13893181639)) (node (lf 942183) (lf 9003074035555431710734) (lf 942183) (lf 942183))) (node (node (lf 79791760605864921497911300) (lf 3178801) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 7527136356769936703512) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 1098994317488193556) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404841) (lf 765703206855852070) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 17043571204107) (lf 3539297) (lf 17043571204107) (lf 17043571204107)) (node (lf 11611185293) (lf 756691602306826270) (lf 11611185293) (lf 11611185293)) (node (lf 123709085524113) (lf 8707493781512778776584) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826438324303) (lf 1062939679261065252) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108257235091) (lf 918828887084392492) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953542185) (lf 7527172396562072010796) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564270233) (lf 738678309214519308) (lf 14564270233) (lf 14564270233)) (node (lf 1135041812513980628) (lf 936849882931986480) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 9297933711458680799248) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147973) (lf 8855392031758801862734) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 7674584206371291693076) (lf 1990851) (lf 1990851))) (node (node (lf 110512261177481) (lf 3211583) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999369) (lf 774706000279355420) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 134154579869812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 107762877497392) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892837519) (lf 3285391) (lf 13892837519) (lf 13892837519)) (node (lf 62125695672361) (lf 8265042151815214858270) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632852) (lf 936836692550746120) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718415) (lf 7674728330355460833316) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893319) (lf 12886237248) (lf 10268893319) (lf 10268893319)) (node (lf 1400987) (lf 9298239971626505338924) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 738667308863750156) (lf 1826971) (lf 1826971)) (node (lf 16980599019) (lf 8707691962986127622194) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 3424537) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 112159850332176) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 882786895388868628) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403045515) (lf 3375433) (lf 10403045515) (lf 10403045515)) (node (lf 1044936279962452104) (lf 139646432870428) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750412361) (lf 116009885630506) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792429645) (lf 107762877497406) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10035389090457605734408) (lf 3441021) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1378164161628233762) (lf 139648580960286) (lf 1378164161628233762) (lf 1378164161628233762)) (node (lf 679959) (lf 74770951831560) (lf 679959) (lf 679959)) (node (lf 13577312604388730732592) (lf 6789203551122010554406) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88520954929289) (lf 1080980466318344227) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047669808) (lf 1080980466318344244) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369933) (lf 828739301008605196) (lf 8389369933) (lf 8389369933)) (node (lf 16980549869) (lf 8781713129760258621496) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 11208351879) (lf 11208351879)) (node (lf 1026913085091496068) (lf 756688303771942936) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551661581) (lf 950350790235832332) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 8707745989688981749780) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136398098442) (lf 3424597) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416811) (lf 13825064988) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858317001) (lf 1062965522482430002) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091565) (lf 6789149506826970382372) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 936836693155217544) (lf 13087473688) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64324987297813) (lf 7822338313941447966760) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023623) (lf 8560226073697495678984) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 8560118005998136262698) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080612379) (lf 16913031292) (lf 2080612379) (lf 2080612379)) (node (lf 125907840344261) (lf 9298077853035035983936) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826975) (lf 8707908114877520871436) (lf 1826975) (lf 1826975)) (lf 17114833137)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777367054) (lf 9297870661063897497616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 138551887888456) (lf 13893165191) (lf 13893165191)) (node (lf 1892581) (lf 801728704534691860) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432583) (lf 3326257) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128487) (lf 7822338305145354944536) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 116009886548010) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108474212521) (lf 1062940782262845478) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956875) (lf 3342691) (lf 9731956875) (lf 9731956875)) (node (lf 1062944631225090188) (lf 8264916051025648255006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906966672) (lf 6051198663690790535176) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090831) (lf 7231925407792333471780) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 116558434312338) (lf 105564055535668) (lf 116558434312338) (lf 116558434312338)) (node (lf 11511056563710483300376) (lf 8855355984270085161004) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1007699) (lf 801728703997820940) (lf 1007699) (lf 1007699)) (node (lf 8523800679) (lf 114354578505776) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2483101701) (lf 3244303) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 1080943082922737680) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035269) (lf 9298239990318203011150) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 747678906165018644) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3408193) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 864783491727163420) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717199) (lf 116009482977316) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726059) (lf 130852622024752) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854093) (lf 3482023) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416572945) (lf 112160789856286) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206549) (lf 6567779555349635563528) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946257) (lf 8560226089090658467876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546503) (lf 918844288233209928) (lf 10671546503) (lf 10671546503)) (node (lf 2072769) (lf 9372080991117006307372) (lf 2072769) (lf 2072769)) (node (lf 2056395) (lf 6272640659568023879692) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 9002893911361545863218) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 13221666949) (lf 13221666949)) (node (lf 55528894308389) (lf 123154966773776) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893214411) (lf 9372081028500401651824) (lf 13893214411) (lf 13893214411)) (node (lf 15906676901) (lf 1098959680723877908) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736873683535806474) (lf 1135012667535654940) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412305) (lf 950367284923760682) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824881924623630434348) (lf 1062957274937262148) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 88520417992841) (lf 3359103) (lf 88520417992841) (lf 88520417992841)) (node (lf 1466515) (lf 918826688061014056) (lf 1466515) (lf 1466515)) (node (lf 974871) (lf 1098953083654111240) (lf 974871) (lf 974871)) (node (lf 132507192074449) (lf 8707908129171172032550) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307817394325) (lf 14227767363) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581217) (lf 16107044916) (lf 1581217) (lf 1581217)) (node (lf 15101305037) (lf 1062926485121531916) (lf 15101305037) (lf 15101305037)) (node (lf 16980549869) (lf 9003056050843736145988) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13745036271623) (lf 3162407) (lf 13745036271623) (lf 13745036271623)) (node (lf 1324114368224616482) (lf 7600833261072361553944) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 100344827939109294114947084) (lf 950367282910494732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 9003074038853966594068) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787531) (lf 3424599) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055082509) (lf 14227767324) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 1062965522885083192) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127393965) (lf 6789167521225479897124) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 1597468) (lf 12013707411) (lf 12013707411)) (node (lf 12416606375) (lf 123156577386536) (lf 12416606375) (lf 12416606375)) (node (lf 1777753) (lf 9003074032256896827400) (lf 1777753) (lf 1777753)) (node (lf 68727329300565) (lf 7674728333653995716650) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080595979) (lf 684626310076760080) (lf 2080595979) (lf 2080595979)) (node (lf 125908377247941) (lf 113262583201856) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 936836692953399310) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17114734785)))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 1138823) (lf 1138823)) (node (lf 999887088878043278) (lf 7527028265980833103888) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 57729796874309) (lf 8855446073854818779212) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 1062937482922655764) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 3277107) (lf 110511187370119) (lf 110511187370119)) (node (lf 26940786647049) (lf 113259898847256) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707800064226900869260) (lf 122607493185586) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855486620552901755048) (lf 882798996190953514) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113809185431687) (lf 3309929) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040386703) (lf 9371720695450234617886) (lf 16040386703) (lf 16040386703)) (node (lf 1745107) (lf 6789068426640514777096) (lf 1745107) (lf 1745107)) (node (lf 16175194343) (lf 8781451909986754379812) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 1597492) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 113261241024556) (lf 12953526441) (lf 12953526441)) (node (lf 1007643) (lf 936836692819181580) (lf 1007643) (lf 1007643)) (node (lf 2089207) (lf 1098986069003108400) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079184) (lf 7527136352371890192400) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107668971721) (lf 123159530176596) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852630117) (lf 765693304674533396) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3522881) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 918828887084204060) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297806) (lf 950360687451242532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 1062947379332612146) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 3309941) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215908654132547092496) (lf 113260301500446) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002018649834406036) (lf 9002749773083725561864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856716849) (lf 9003074047650059616292) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759285257) (lf 13690830883) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956063) (lf 13422362676) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 6567806579146423091212) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 9003074055346641010738) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 139647641436176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197963) (lf 122606285029384) (lf 13893197963) (lf 13893197963)) (node (lf 9003074085041038983332) (lf 9002812830075578630164) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944059559941) (lf 3359055) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234443) (lf 13422362652) (lf 11611234443) (lf 11611234443)) (node (lf 44535388905489) (lf 1071972721200316458) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873101) (lf 1098992669026058320) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114908697043081) (lf 3506559) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579221) (lf 11274715176) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777863) (lf 9002812823478508863496) (lf 1777863) (lf 1777863)) (node (lf 16175177937) (lf 882798990016774186) (lf 16175177937) (lf 16175177937))) (node (node (lf 119309428072601) (lf 15033172035) (lf 119309428072601) (lf 119309428072601)) (node (lf 1663171) (lf 7600959383852160712768) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 9002812825677532119052) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529118) (lf 9003083094431732973676) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 22541129293829) (lf 3309863) (lf 22541129293829) (lf 22541129293829)) (node (lf 11342766215) (lf 94568200896536) (lf 11342766215) (lf 11342766215)) (node (lf 130306155323595) (lf 116009215361044) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129454227529) (lf 801730904363253796) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112711552835717) (lf 3539291) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532857727317475340) (lf 1135030259721961500) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132505178595473) (lf 1062965523690389572) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298240007368015970476) (lf 8707628904894762926116) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 15944596496389) (lf 954849988058832926) (lf 15944596496389) (lf 15944596496389)) (node (lf 12013854871) (lf 864785690750517292) (lf 12013854871) (lf 12013854871)) (node (lf 6510288969) (lf 6051198665889813790732) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101522781798452) (lf 9003056036550084984874) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1269907) (lf 83572547584016) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 9371900858127027437632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101304993) (lf 7674593210272011567118) (lf 15101304993) (lf 15101304993)) (lf 16175079617))))) (node (node (node (node (node (lf 155653) (lf 139654084690112) (lf 155653) (lf 155653)) (node (lf 1279072873654468620) (lf 1008885487810871312) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302198343) (lf 139650862661696) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 8560226076996030562318) (lf 876645) (lf 876645))) (node (node (lf 40134926016521) (lf 3309867) (lf 40134926016521) (lf 40134926016521)) (node (lf 1384489) (lf 1008889885857579032) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 116008409235476) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960348811304) (lf 1044925284241702948) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 918828891447050372) (lf 3473761) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611234445) (lf 16912449564) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556881) (lf 6272523563778688778248) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574823) (lf 882795691481890852) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801187861) (lf 13087604776) (lf 46732801187861) (lf 46732801187861)) (node (lf 135252279607446) (lf 1135001672419278892) (lf 135252279607446) (lf 135252279607446)) (node (lf 14564368537) (lf 7674512144379207122956) (lf 14564368537) (lf 14564368537)) (node (lf 138554908754148) (lf 1062947375842476080) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 1597579) (lf 3227913) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 7527046280379342618640) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135164195684672269221896) (lf 138552156323916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990891) (lf 6567779561946705330196) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111941) (lf 3227961) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339370061833) (lf 138548666662936) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465414) (lf 127558315409512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 97867272699952) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706443) (lf 3309933) (lf 13892706443) (lf 13892706443)) (node (lf 15973269646) (lf 8855301933377975222302) (lf 15973269646) (lf 15973269646)) (node (lf 64327135043605) (lf 765699906710355976) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040943823) (lf 8707691955289546227748) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080563207) (lf 1080969474624847936) (lf 2080563207) (lf 2080563207)) (node (lf 1466539) (lf 8855446056262632734764) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 738667307924226060) (lf 1810587) (lf 1810587)) (node (lf 8523833459) (lf 1099008059235991600) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 10000343173) (lf 3293461) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 9371810759746200797200) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 139652204838996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6778560549) (lf 9002776801278559600660) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3260741) (lf 10403029131) (lf 10403029131)) (node (lf 1044928033423917192) (lf 131948911951900) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412365) (lf 1098994318561935396) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 1062950677867495480) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10035389073414974177288) (lf 3375485) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 91882494649641645356941328) (lf 131951999451166) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 974937) (lf 8707628889501600137224) (lf 974937) (lf 974937)) (node (lf 13577312605488510992464) (lf 1044926379994775590) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573028832560971784) (lf 13825761358) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356228145) (lf 954876376337989684) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 8707628891700623392780) (lf 6241820749) (lf 6241820749)) (node (lf 1711436585663037532) (lf 8707800052675719594040) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 10134560903) (lf 10134560903)) (node (lf 774711505958748292) (lf 1143997876691763224) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 59928820162629) (lf 87970326142988) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 1062930883168157716) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3539279) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1135019264605519900) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 134154579509296) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823949) (lf 1099008062188847212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 936828446616682632) (lf 9664225296) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638464533) (lf 105564391079976) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 936823494652968968) (lf 1728663) (lf 1728663)) (node (lf 16577896691) (lf 8707664936990316838954) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161576584) (lf 16912449571) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681115941660810297348) (lf 7600977398250670227520) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 1062926485121646604) (lf 1843423) (lf 1843423)) (lf 17114816751)))) (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 10551960965571011592206) (lf 6346391609265000529936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 9298113886230101524552) (lf 15503794375) (lf 15503794375)) (node (lf 843843) (lf 738678309751390228) (lf 843843) (lf 843843))) (node (node (lf 79791760605869319544422404) (lf 3211569) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 8855301930079440338968) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323533) (lf 116009483894820) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608430249) (lf 91270202916902) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789811215) (lf 3162467) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906218149) (lf 7084306415907579953182) (lf 15906218149) (lf 15906218149)) (node (lf 132505178546321) (lf 720654014831771656) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826438291535) (lf 1098968476816900132) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235077) (lf 11543085091) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542169) (lf 109962706092076) (lf 35737953542169) (lf 35737953542169)) (node (lf 761931) (lf 747685508469276684) (lf 761931) (lf 761931)) (node (lf 138554908639444) (lf 1044936275599491120) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 9371720687753653223440) (lf 106113677861009) (lf 106113677861009)) (node (lf 110514274869385) (lf 116562057658446) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 8707601874500905631764) (lf 1990819) (lf 1990819))) (node (node (lf 110512261243017) (lf 3244351) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 954849988058529820) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644899552838074382) (lf 134155385176180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 114359947362352) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600770206283894702214) (lf 3375473) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416605713) (lf 8855337962174994251806) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726246480931749908) (lf 1044923083607834632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372026984762366017742) (lf 8560172045895129923620) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253527) (lf 12885450816) (lf 1253527) (lf 1253527)) (node (lf 2056363) (lf 9372026947921477763116) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 7674584201973245181964) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 9002839868166017318962) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074117765) (lf 3522841) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 113259361976336) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 139653010145376) (lf 5302231115) (lf 5302231115)) (node (lf 15638241445) (lf 936830091722620948) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3408201) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 954868679756480540) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 950357389318963242) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792233005) (lf 114359947362366) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 3473789) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920812058490978322) (lf 7527046293573482151976) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 778263) (lf 936823494652854280) (lf 778263) (lf 778263)) (node (lf 132507192107241) (lf 9002812839971183280166) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715631349911) (lf 1080980466318344259) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926222979120) (lf 14227767348) (lf 175926222979120) (lf 175926222979120)) (node (lf 6241755165) (lf 882782497342357516) (lf 6241755165) (lf 6241755165)) (node (lf 2072821) (lf 9003074058645175894072) (lf 2072821) (lf 2072821)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 13355835527) (lf 13355835527)) (node (lf 1026915284114751620) (lf 7527028270378879615000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 950352989259120652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 9002893894868871446548) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136196747268) (lf 3473749) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 1135020364117164060) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 1062972119552196658) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057627309) (lf 8560036937906308562980) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3422724115) (lf 286748) (lf 3422724115) (lf 3422724115)) (node (lf 11363716797751741530132) (lf 112161460944936) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1630359) (lf 8707800026287440527368) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 8707691958588081111082) (lf 2007157) (lf 2007157))) (node (node (lf 1946378259) (lf 17046683683) (lf 1946378259) (lf 1946378259)) (node (lf 112713432342661) (lf 7822347334334842257472) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 9003074034455920082956) (lf 1843297) (lf 1843297)) (lf 17114833121)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 87421577519247) (lf 9371657637358869921808) (lf 87421577519247) (lf 87421577519247)) (node (lf 15503777927) (lf 139651399532616) (lf 15503777927) (lf 15503777927)) (node (lf 1925349) (lf 828750302298963988) (lf 1925349) (lf 1925349))) (node (node (lf 92918464454791) (lf 3162419) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999399) (lf 8855355973274968883224) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960629901) (lf 122606956314666) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789159081) (lf 93469226172458) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113809185431691) (lf 3178857) (lf 113809185431691) (lf 113809185431691)) (node (lf 11476983951) (lf 8855211861385427648542) (lf 11476983951) (lf 11476983951)) (node (lf 8855446076609906933904) (lf 6272559592575707807752) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194347) (lf 7674647265562168016932) (lf 16175194347) (lf 16175194347))) (node (node (lf 954846693886673028) (lf 426019) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1405158271937314856) (lf 112161729380396) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 679963) (lf 828750301762093068) (lf 679963) (lf 679963)) (node (lf 17114783987) (lf 129749620342832) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745617040) (lf 9664102416) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114912455598217) (lf 138552290541646) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 765693303735009300) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 1008898681950502940) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532684431) (lf 122606552743972) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846282987) (lf 134151156957232) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854089) (lf 3506545) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446953) (lf 9298077834343338311710) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 6789140484234552836104) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946225) (lf 8707800041680603316260) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302679) (lf 927851487487967304) (lf 1302679) (lf 1302679)) (node (lf 2072749) (lf 918839882200645684) (lf 2072749) (lf 2072749)) (node (lf 1663131) (lf 747674507178983436) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 9002947954557074407474) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 131951059927056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15772262603) (lf 139654889193596) (lf 15772262603) (lf 15772262603)) (node (lf 16443547845) (lf 6789203541226405904404) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 10994736873683535806474) (lf 927851479636181020) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434513) (lf 950373881993625642) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824868412175078228012) (lf 1071964474192019524) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (node (lf 1990835) (lf 927833887449972776) (lf 1990835) (lf 1990835)) (node (lf 103367511432038938879508502) (lf 6789203534629336137736) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16175194321) (lf 801734195516145706) (lf 16175194321) (lf 16175194321))) (node (node (lf 101715094446217) (lf 14228676692) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 16912449588) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 1098955282677366796) (lf 16980386013) (lf 16980386013)) (node (lf 16980484317) (lf 9003074065242245660740) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 22541666164743) (lf 3211559) (lf 22541666164743) (lf 22541666164743)) (node (lf 10847144904496058220550) (lf 7822194189957278826520) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939107644646129676) (lf 1044951121422778380) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781927) (lf 747687708834709540) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3473751) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416805) (lf 1144030862041055260) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595529) (lf 1062972119954849848) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167116) (lf 765702100767555620) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7748434236364146507923) (lf 138546786885660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577405107) (lf 131952670539816) (lf 16577405107) (lf 16577405107)) (node (lf 6510288981) (lf 720654015100207116) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300533) (lf 8560172049193664806954) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671579283) (lf 684626311687372816) (lf 10671579283) (lf 10671579283)) (node (lf 117111747289221) (lf 8265096213702441074752) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 1062937482520002574) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17114603713)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 999887088878010510) (lf 8855193839290336739344) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 44535120437257) (lf 123158993305676) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 1071944682177413140) (lf 1925351) (lf 1925351))) (node (node (lf 110512261111943) (lf 3424565) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128485) (lf 116558433779736) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898132620) (lf 122607895838776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1049465172316979368) (lf 936842191719497770) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671497359) (lf 3342697) (lf 10671497359) (lf 10671497359)) (node (lf 11409866894) (lf 1080950779504132126) (lf 11409866894) (lf 11409866894)) (node (lf 1728707) (lf 7674512142180183867400) (lf 1728707) (lf 1728707)) (node (lf 140203907735759) (lf 9002812838871671652388) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1677910035) (lf 918839882200645667) (lf 1677910035) (lf 1677910035)) (node (lf 12953526425) (lf 9298086849239174463532) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608356753915930) (lf 1044923083876270092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023655) (lf 1044949469739221040) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453030032) (lf 7600923328666862616592) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128107132035209) (lf 131955623329876) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693637) (lf 7231889370199221420052) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (node (lf 128104447385737) (lf 927836086473162780) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 1004403882979688484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 1098976176351641650) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124835161333661736) (lf 116558836432926) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9002984002601856041108) (lf 6789149491433807593480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695761) (lf 765703199339659302) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330428896601853558792) (lf 13691543628) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 174826644299806) (lf 1135017065582231604) (lf 174826644299806) (lf 174826644299806)) (node (lf 6510321749) (lf 6789167508031340363788) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347548) (lf 9003083062545895768114) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 83566373601304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634004080183119200394) (lf 950352988990685192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1892455) (lf 7231952420594004721684) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 3408207) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 1135017065582231580) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192781) (lf 1098994318964588586) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 1062977066146562152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114909770817677) (lf 3539327) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864371) (lf 7379562412976084877352) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023641) (lf 7674674271766769500168) (lf 2023641) (lf 2023641)) (node (lf 16175145169) (lf 1044928579018031146) (lf 16175145169) (lf 16175145169))) (node (node (lf 6789122479188201341064) (lf 15033983072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 7674674273965792755724) (lf 794719) (lf 794719)) (lf 14093884496544902398014))) (node (node (node (lf 22541666164741) (lf 3326247) (lf 22541666164741) (lf 22541666164741)) (node (lf 11342766215) (lf 9297933715856727310360) (lf 11342766215) (lf 11342766215)) (node (lf 114912724082829) (lf 122606285127700) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 828752502127525924) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 774698310208405636) (lf 3318163) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532859376786243596) (lf 1144037459110920220) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085556937) (lf 1099008065611399276) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298226494919463764140) (lf 9002776810074652622884) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004497941) (lf 10603487262) (lf 29139004497941) (lf 29139004497941)) (node (lf 101167016493206) (lf 918828887084269612) (lf 101167016493206) (lf 101167016493206)) (node (lf 6510288921) (lf 6272559594774731063308) (lf 6510288921) (lf 6510288921)) (node (lf 112434676543674628493180980) (lf 9003074050948594499626) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1269899) (lf 756683904920027152) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 8855446067257749012544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272225) (lf 8707664921597154050062) (lf 15101272225) (lf 15101272225)) (lf 139654890127584))))) (node (node (node (node (node (lf 90119) (lf 138554573062336) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 9663905808) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6912860231) (lf 112163608428616) (lf 6912860231) (lf 6912860231)) (node (lf 942181) (lf 8781587005880947834894) (lf 942181) (lf 942181))) (node (node (lf 40134926082057) (lf 3326251) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 10200973336) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 950373880517230612) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960214593576) (lf 1062939682751217700) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 918828891648401540) (lf 3490145) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906218155) (lf 17046683676) (lf 15906218155) (lf 15906218155)) (node (lf 132505178579089) (lf 630578717843881992) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856897103) (lf 936838887815643172) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 83418980840616371454885892) (lf 918828887084204067) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135251876954262) (lf 1144008871808237612) (lf 135251876954262) (lf 135251876954262)) (node (lf 15101272265) (lf 8707529812508821061644) (lf 15101272265) (lf 15101272265)) (node (lf 138554908754132) (lf 1098976173398310960) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 1335443) (lf 3293449) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 8855211853688846254096) (lf 106113677910161) (lf 106113677910161)) (node (lf 99135754527527676485877768) (lf 139651667968076) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925315) (lf 6789140490831622602772) (lf 1925315) (lf 1925315))) (node (node (lf 92919001391241) (lf 3277113) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728186064937) (lf 139648178307096) (lf 57728186064937) (lf 57728186064937)) (node (lf 100948774286038799349235726) (lf 129756533358700) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7315742795) (lf 101165807632432) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671480967) (lf 3342701) (lf 10671480967) (lf 10671480967)) (node (lf 35737416605737) (lf 105563719991326) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 87970057420808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 9002839860469435924516) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 1080971125838446656) (lf 10268893331) (lf 10268893331)) (node (lf 1466523) (lf 123156845821996) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 6567779557548658819084) (lf 1827019) (lf 1827019)) (node (lf 17114833147) (lf 7231952437086679138354) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074084997) (lf 3375385) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 7527172381168909221904) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 131956428636256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906709733) (lf 801722100888240148) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 8560118005452542083208) (lf 426012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62127843434573) (lf 1099000915631702052) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930605) (lf 1071957877122252856) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389090457605750796) (lf 3391869) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1466419) (lf 9298239963929923944478) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 801715503818473480) (lf 729111) (lf 729111)) (node (lf 13577312605488510795824) (lf 1062940778772693030) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88520954929301) (lf 13825065027) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028280) (lf 13825065012) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369941) (lf 9002776796880513089548) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 9002947957855609290808) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 11208302727) (lf 11208302727)) (node (lf 1026915284316102818) (lf 86871619387416) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535388872717) (lf 116009215295500) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 1098959680723992596) (lf 7449927719) (lf 7449927719))) (node (node (lf 80999653353768227677749252) (lf 3375445) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 954876376337989660) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843385361) (lf 950360688390766642) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 747687701318516772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 936836693155233932) (lf 13087408144) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64325255864357) (lf 7822320299542938452008) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023647) (lf 1098953083654225928) (lf 2023647) (lf 2023647)) (node (lf 16846332147) (lf 9002812842170206535722) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822190145161560200) (lf 16912769148) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115943859833552900) (lf 8855355995265201438784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 8707745985290935238668) (lf 1827023) (lf 1827023)) (lf 17114783983)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 711647909451644944) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 123158724870216) (lf 13490512007) (lf 13490512007)) (node (lf 942187) (lf 765699907515662356) (lf 942187) (lf 942187))) (node (node (lf 79791760605869320014209030) (lf 3244337) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629957) (lf 122606553661476) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388489) (lf 828753601639153702) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593089371192508422) (lf 3195235) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130303739076749) (lf 92369580261406) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353681) (lf 7674485120582419595272) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503584177088541573222) (lf 6789203550022498926628) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 83572884127876) (lf 11544059948) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339638497305) (lf 7600977387255553949740) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007709) (lf 765699906978791436) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 1062950674377408560) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3293453) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 918813493921480720) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107132035271) (lf 123159127523406) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 9002749779680795328532) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 1080950779503951900) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967695) (lf 950352990869733412) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846266603) (lf 127554087092272) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 109961766567966) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 1062937482117349384) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 8707745998485074772004) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 13087801408) (lf 10671546515) (lf 10671546515)) (node (lf 137450900242586) (lf 138550008840236) (lf 137450900242586) (lf 137450900242586)) (node (lf 2056403) (lf 8707601870102859120652) (lf 2056403) (lf 2056403)) (node (lf 17114816755) (lf 1098976173398409266) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 9371873810140984098832) (lf 1351717) (lf 1351717)) (node (lf 7181295691) (lf 138554572243056) (lf 7181295691) (lf 7181295691)) (node (lf 16443613413) (lf 1044916484390125588) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3424585) (lf 13624270987) (lf 13624270987)) (node (lf 1342096881098178570) (lf 1080969471201902620) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 44535523123217) (lf 950360687853895722) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016824881924623630630956) (lf 129753110380606) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 88520417992845) (lf 3506557) (lf 88520417992845) (lf 88520417992845)) (node (lf 11289920812058490978322) (lf 94569274638376) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974919) (lf 1044909887320358920) (lf 974919) (lf 974919)) (node (lf 16175194349) (lf 8560118003799113007142) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520954912905) (lf 14227767331) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526433) (lf 1135023662652096564) (lf 12953526433) (lf 12953526433)) (node (lf 8389369885) (lf 936825693676109836) (lf 8389369885) (lf 8389369885)) (node (lf 2072813) (lf 1062963868517138494) (lf 2072813) (lf 2072813)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 92369177608216) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 950357387305697292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 8707800032884510294036) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017453136398098436) (lf 3490133) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403964965) (lf 1008922871206674460) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178595533) (lf 1098994319501459506) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127590605) (lf 765702099828031524) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 1335324) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 113260972589096) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023575) (lf 8781587002582412951560) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 9002839863767970807850) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946378251) (lf 17046986878) (lf 1946378251) (lf 1946378251)) (node (lf 125908377215173) (lf 8265069192104676802624) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 765699907113009166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17114833089)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 8191075032088930599054) (lf 756683905725431824) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 113263388508236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 87970862841876) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499207) (lf 3195187) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241161) (lf 112160387203096) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132676) (lf 14966587440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110461640) (lf 801734202898137130) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 87420906365063) (lf 3211625) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040419495) (lf 94568603549726) (lf 16040419495) (lf 16040419495)) (node (lf 8855446076609772716176) (lf 666607514862911496) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203907735783) (lf 8560090981101837107236) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 116558232961156) (lf 1335348) (lf 116558232961156) (lf 116558232961156)) (node (lf 1405158271937216536) (lf 9298077842039919706156) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1007691) (lf 87970325970956) (lf 1007691) (lf 1007691)) (node (lf 2023667) (lf 134148203724848) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 1134986279256490000) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668906181) (lf 139651802185806) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 6567806583544469602324) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3473729) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 11274616860) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 950357388916310052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943819) (lf 828760198708920370) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 3195253) (lf 44531361898505) (lf 44531361898505)) (node (lf 62125695639569) (lf 8265069173412979130398) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834406084) (lf 7674584199774221926408) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 9002947946860493013028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237127) (lf 13423370312) (lf 1237127) (lf 1237127)) (node (lf 16980123821) (lf 927847081589604404) (lf 16980123821) (lf 16980123821)) (node (lf 2056347) (lf 8707610877302113878028) (lf 2056347) (lf 2056347)) (node (lf 2056427) (lf 8707908135768241799218) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414894044227608610) (lf 9298239956233342550032) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13758980235) (lf 950336496316022792) (lf 13758980235) (lf 13758980235)) (node (lf 16443547813) (lf 7674647256766074994708) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 3457357) (lf 15944059559947) (lf 15944059559947)) (node (lf 1342130965958639626) (lf 954873077803057180) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750395977) (lf 1044951123436044330) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623227781164) (lf 1044949473497514064) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 114909770817679) (lf 3408255) (lf 114909770817679) (lf 114909770817679)) (node (lf 16308920467) (lf 954855485616848936) (lf 16308920467) (lf 16308920467)) (node (lf 1777875) (lf 7674647250169005228040) (lf 1777875) (lf 1777875)) (node (lf 16175177961) (lf 828755793683021866) (lf 16175177961) (lf 16175177961))) (node (node (lf 119307280490633) (lf 15033172003) (lf 119307280490633) (lf 119307280490633)) (node (lf 1614019) (lf 17046683700) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 6789203536828359393292) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 9003056057440805912656) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133852209159) (lf 3227943) (lf 40133852209159) (lf 40133852209159)) (node (lf 10847144904496058220550) (lf 8264916047727113371672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114897932) (lf 1098994316951322636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 765702107344224292) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 3359067) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416781) (lf 1080987063388209180) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353743) (lf 1098994319904112696) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298240007368016167084) (lf 7231889378995314442276) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220629) (lf 138546787147804) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 138549740404776) (lf 12416508055) (lf 12416508055)) (node (lf 5973385289) (lf 8781289767206029213708) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 8707746001783609655338) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579275) (lf 7084234350616960499728) (lf 10671579275) (lf 10671579275)) (node (lf 125908377182341) (lf 8855392024062220468288) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457315920) (lf 1071944681774759950) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 16980517089)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 999886538786652302) (lf 92368640737296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729259970569) (lf 9298167931624653324364) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 1098966279941685268) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432581) (lf 3506485) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 123155503644696) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854107422429315212) (lf 14966587454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110232232) (lf 1044928582776586282) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 113810124972175) (lf 3178861) (lf 113810124972175) (lf 113810124972175)) (node (lf 15973302438) (lf 10603626526) (lf 15973302438) (lf 15973302438)) (node (lf 1990867) (lf 8707529810309797806088) (lf 1990867) (lf 1990867)) (node (lf 17114734831) (lf 7231952429390097743908) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080579607) (lf 918839888039215168) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 8265096202707324796972) (lf 12416524441) (lf 12416524441)) (node (lf 1810643) (lf 1062937482385784844) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 1098992666072973360) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 8560262142083443769540) (lf 9298239993616737894484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693605) (lf 7674611227969055965204) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3178821) (lf 5033271307) (lf 5033271307)) (node (lf 128105521160329) (lf 1080958476085461020) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092016033906830) (lf 950367284521107492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712141) (lf 882806692772347960) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44533509398541) (lf 3449251) (lf 44533509398541) (lf 44533509398541)) (node (lf 11216124826914660876304) (lf 9298113863140357341214) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003002017000365523092) (lf 7674593206973476683784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695729) (lf 8707628905994274553894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573011789929414664) (lf 13690830915) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 174830805057599) (lf 954875276826345524) (lf 174830805057599) (lf 174830805057599)) (node (lf 6510321741) (lf 765688906628022284) (lf 6510321741) (lf 6510321741)) (node (lf 1711436586065756268) (lf 8560172056890246201400) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552453) (lf 900803493189877784) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 950373879711924232) (lf 1679437) (lf 1679437)) (node (lf 7449944167) (lf 7674674278363839266836) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143965709) (lf 3440975) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 954875276826345500) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395921) (lf 116010825220144) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639757) (lf 1071984265401319528) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114909770817673) (lf 864780748316999696) (lf 114909770817673) (lf 114909770817673)) (node (lf 29140480991253) (lf 7822284270745919422504) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 8560117987306438590472) (lf 1777815) (lf 1777815)) (node (lf 1085498367919587536) (lf 1062942977795948586) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7969714099905612644488) (lf 16107044899) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 8265042170506912530496) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 8560117989505461846028) (lf 778319) (lf 778319)) (lf 14093884496544365527102))) (node (node (node (lf 40133852209157) (lf 3162411) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368199) (lf 864774695634239512) (lf 1368199) (lf 1368199)) (node (lf 130305886871749) (lf 950349691261059092) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040680) (lf 90170691403812) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 918813498284261508) (lf 3375457) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11611234469) (lf 16107044892) (lf 11611234469) (lf 11611234469)) (node (lf 132505178579145) (lf 1099008066416705644) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007367613317292) (lf 801730896981262372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46731190542357) (lf 10940039198) (lf 46731190542357) (lf 46731190542357)) (node (lf 135252279705766) (lf 927836086473228332) (lf 135252279705766) (lf 135252279705766)) (node (lf 5973286937) (lf 666609713886167052) (lf 5973286937) (lf 5973286937)) (node (lf 13724936101521842143284) (lf 828760191729549360) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1279038238836817932) (lf 774698303697944592) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670170696942895236) (lf 123158187999296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101206689) (lf 9002812826777043746830) (lf 15101206689) (lf 15101206689)) (lf 139654890127552))))))
set_option maxRecDepth 524288 in
private def p33892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99c1328d690c9a01346b58d0909361cfc2358b932072261c18d875e903335b46a682470d4a1aa46b78d4305fe41041328d69009a342424d831908d640e2406cd6d048e195c133826b005a013402a80511a1235a468e88ab10321aa440648ab9ada3534397873f1fc635ac417c6690d3120666b6863d08d60f543688923124a204c40c88c3105e0f9c0c280ed017a203617f8d42877f0a141df8d57101a35741ad835d20d222ac68e8d711a860b94130825f06160c3483d8d091ada21fc44088830d52202c4078813123e21d444c908113121b44301863304e635ac1588d3e93130a146a6873f1ad60ac48378d3f0ec221e61a8800904e1203640682ff10f1244e48f86d090f341d4406c80d057635ac1568d3f077e355c1428879005a013402a826300a234741b18d71122641b46a1491382da35a431b83d50cca244c35987d30dfa117c139887310ea202c40788bf112e0f9c1a885230ec21e22489cd691a1235b424d846b131121e640682bb1ad60ab469f8665077e355c1428d4d048e09b431886530cb2195c6b68d691ae21cfc1ea876310f2350c48980c701fa04bc19f888f04e6262e40988769227091c13686591ad2194c6b68d4d1a12126c235898b207121e683f86a9110e184440e8912901b353412382e5101a41346a14815809a09b2406c2e5057635ac1568d3f0cca0efc6ab8285048e20346b7881504da18c432986590cae35b46b48d710d4a0f543b1861120ba243a40ac2bb1ad60ab469f8665077e355c1428d4d009a098c0288d091a3a0bdc1b1816d1ada35c43e9878504e61d8443c881506a1203617282ad1a7e0efc6ab8285048e0c64687806104e221cc43a880b101e2454406908704da00b4026805500a234246b48d1d01760f540b6800ea10f0aec6b582ad1a7e19941428d4d0c62194c6b6873f0cfd22ae123835b06ba34744558d70a10b1b44840c45f08d61adc6b45069848e0d6c1ae8d1d1ae20bfc455c0510cae09b225ac3d900da12d43388416877f353412390691a3a01441df826d0c9a194c6b58d6d0e7e22ac840908385d641c2840c285067a222c405887f20e241fe35482d091570efc6a683a51a86359483683c51ab90efe17f83bf20ea3572358c6af0d6216e21dfc2ff1a8641ec440880f115621fc405888b05ca0a146a683b1076a35941e283bf067a1f5c83ec72f0ffd41ee1729073a0e6353283acd4305ca0a1483a8d4ca0f321cc4a0888a850718bc01582830c5e00ac3ce9077836e0e12834d06920e30e946a1504d85d20bac6848d6d009a4132834c2851a9a41a417290711aba41d615682bb1a7e35ac332827310ea203c4409073a0d60b4468486a9061e35b2838c26106d235c43b4906f8f9a1e12834d06d1aba0da48348d70a0db0a146a68247055a0aec69f8d6b0cca09cc43a880f110241ac684804d04da194c6b686a905d60b42835c0bd05d20b3a834c2851a9a091c32b876904da0064016804d00aa34246b480bd05d20b3c43f88811016203c43a906904f234fa834c3d504e6180c32e8667105618bc6b7846b0d5a35b2833c94311014196123865704cd418e0b68348902b205444d5061901622541a4505f8692225c82ec80f10ea09ca82dc395112a2504450505987ae015432c83fca0af0f5c02a865907fd41563dc83b8a0a70904139484590322112828c2470c9a099a827c94110fd4136329826ca09709cc1a588751286225a824c009069912862af8384893712842d0849aa08f23f4417482d905a411649e88c2a087091c1325041848e015432c8268a07f248c5a6c93d10d526265be898906b60d7c6ae8d3704da099c6a682bb055a261c6b5498b8cf2262413686531ada0c6439f875f1725261e69f867905262d345be8665130e262c016804d00aa098c0288d09207235a468e8637207e350c18c8d6f0e722e4c3af86b30f9e1bf281fc0bd1056202c4398272905720ac45f80ed030a0f9a81ec6d1207721fc4a0891ea073342468781650266289281bc5d10b02180237fc3110df71bec30a86fea06b090c0308274a067255442d50318cd21a5a817c64b0d2d40b65a28a55021a30c2815c7690f1140a651a8a510eee2962224c05d0891409e5a7867d171940965f18a91071a2eea811c2c90582193434b501fa03e2cba810c5e50b0e142c300501f961e19f45a246a18eba1a7e35086130d3d34ee2f2851b0b0215c2689cd131a420d7c69d4d1386c60d84689501d8bca13b422984b8a037179c7ff44379e161194783442b886e10ac2b850198f6e1ed431750179fe6087c80ac1f7005511263328276888711242ad84428d6f0f5c29a865508011ad635b86b50b71404e2c581e2a023162c0f2500f92021a1e4a488e88d0b1a1c3018684a01b17242948201201723ac49f8852a0132144803c94912014016226846e91c7116c25f481f903e238a2a6c5530a9a1f72801c5e70816114c27584b8a00317942798fff881612f27fec40b0bca13cc25c4ffb88a6125a7fcc7dd1fef218c484895a83cf1ae42dc41dd83ce157c0ee4ff58d521b3a7f9c1af03ea087a7f8c6490d2d1bbe36f86ef0c5d3fbe19c84e101be051a7f6c1f904313fae2b5855d015a11127f4c99b132e18ba7f3c5dd0aea16f42f94fe58b7e137c2374fe39ade35b439a8d4c8193031406485b89fc301441364fdf847e09627eec04b01fd) (ReplayFast.packedGroup 6 0xd941b38d1d1ae22284842825910ce250443f906b20fe0b446848d6d0d4641b418890878fa6193c37e508584da34dc62f8c61210d041e1698d5d04da34dc6a682992109040e0818013020d421e322863f1ad235b4029847f0d6d42161368d37047e095c12a8643114235c2841c7cd0771420632a8784a0f7174429d47c9809604143e483b8890316e40648481020941d647e88c6a0e72064433506d890612542dc506983a20e8a829c173209b012c0c75039890216e2815c66b0c5d2036207802a85a709b469b8d4d05a60a1c4064b7b87aa14941f24a21847e0b9c06082cf110624f4435825c85a70dcc16949278182204a169cd3f1a9a09b469b823f05a625044338a21124e0964000800304da34dc11f83a504e2350c43a9067059d249e1368d370c8635c43b48926944309b469b82e720e1249e1368d370c6218fc6b687d30f0922861368d37005a010401e8d691a3a14d40b981968803193c1368d37005a010401e80391ad2347468483d70a6a1002169cd3f05a63532407c0bb0266039a169c87f10e609b469b823f101e09c43048667000e01846b78d0f124e0b4c450492784da34dc17388a18632350a409c23f05ce0b3a407c26d1a6e08fc1b98d3f050e09ca406c3731a7d202e2c18570891f191c34c43bf80a614d40cb430384da34dc1af83611a3a35c402986b684db20341df826d056235ac1568d5d0606350c121848f050a3534186830b1ada3424354873f017a0b4c43f880b11160cf41e28d64877f203413682ad1aba35346b283c5091e0efc5108b7a8c1b1ab437b427583fa07ec015426d901e2034142848f0606350c69f826d057635ac332860d04ea202c48f89151a9a0c341858d6d1a121cfc31990390d021b446b4841908be4162407c26d0606350c121906d101918361818d430d461aa43558d6d1ade194c30687cf0e9e1bda306c303124e350a136c60d060634fc6a18243091e2034142827310ea203c4409073101a0a1469f8d4d0606350c121860d04e621d4407888105921934123826d009a41ac6844275848621cc43f8275000e0b4a306c60d0606350c40980bd2099204e6b283031a86090c4068285091e1824169887f101622846ae83bf20a63532306c65d0c1a1824301880d059219346ae83031a86090c24782851a9a41a4016804d00aa01446848d691a3a02f440982d31aca355c43f83c51016222c45f833d0e5e408c20c83e50a4614948158d70a0d32034164905b8c9a4126123826c90270c0c69f8d430486123c4068285077e182430582d31102220c407881310ea22648248270924f1aa44935053878a0e52510c3d31a552026404800e902b04cc19d430385fe0c0c6ae848f077e353412390530c9a09b40268a21063235941e2881516f61cbc7f186b307661bda510cd09091e0efc6a68d0f02ca04cc5104815901a414c1588d3f0606357424782851a9a0f1440a505386062034825c2790591205619e907920d10c0e18183a51aad0c0e40a880d057635ac1568d3f0cca09042478285077e3534123834b20c60d24303860f0ec634740048d7100a209dc32b826d10e60c0c180880b1ada342448f873f210920564068285055a34fc15d8d6b0cca225c407887520a5123e4068285077e3534247864d0ca6195c6b58d6d1ae2420c6ab82450ec620546ae82ad1a7e199482548159a9a123c3298d6d1aca420c6ab86571ae2203414283bf102a0f1482d5069848209cc138866700c235bc18c8d0ea0c31ce433f4815848a1d8c1a5448f85ca091c247802d04d9123e1728d4d048e123c6b682f71029123e1728247091e205640a8d088f931f543e480c8926f24dc4a18916a0bf0f5c200c49308013f861ea86410a4a0f9a247c2e5108234744068285077e35341748d430d66123c6b887d30dee0e943978d57048a05b47f081331a1e0c6418a8d6f1a7e199c82f4fe1908234740b68245101a0a141df8d4d07720f0c1a19061111521061238fe0891f0b94123884104d911fe247847f0b7121066a682e91a860efc02a83a51ad2355c1ea86410a4a09143b1816d069e22544058841117e061c07283e6901b091c40682e504ce20346a686531ada0bdc1328d08909b250444a482183862084426493b8efa061c422893aa0bb184448f8941121926261eb8400927324ac49c480d901a35c41df8d4d130e35a432089890c9a194c6b58d6d0e7e0994684849b08d62df417f90391a850996123804d0616099281cc6a9048640e24c4c80d1ae2261c6b4864107aa091c133826b05fe0c2c186802d00a2350c6848d6d1a3a090c05e86a908d6149416983e710fe250445f480d848e195c40682ff04cd22ae4a1888c901b195c12382671a860c346b686a90cae22ac121830b130e34246b480bd08d618f44c443bf901a0efa493c30d1ad9230e20c83fe903b20744934819928221ca406c2451aae090c83843bf9a9a091c1df880d05ca099c1328653009a35b417b8d08901b0efc123880d0ca60c34133480d877e261c6b483d5048e35b44068d710c76206446182ff1a864174135802d009a01446848d1d017a11ac415904f05a941761df880d1ae2230c17f8d43103235b431d89871ad235343268d6b0e7e40e4826c30b1a1140e605e846b131340f416a4987848e015432c826a8dab18ec1ea803b08d60f9c3bb86d4918735b46a682472082)) (q (ReplayFast.packedGroup 6 0x21744ab8873841e154c3ee486b8a5623ac49f88530405218e3e085f31027401c4a3470f8eda1f0237cc90910c51ade4a488508cef0f1c33ac85b12aa22c2215c1ad08031e6c1c043938f421f021a8c203069f216c1a5c955109d0d260d48fec860f179481b42d183ee086212cc04104b109ce2eb83e90a71095622d8ffc84a7022c43989411045003633b86750ae100160838d5704da34dc11f8c5f18c2353400282e505ce0bd41798d431ada342435980c707560eb4836800b1a3a00f41af816d001a094c12d8867128222541a78763210e35c2129cc6118be35341368d37000a0bd46b682e71a860b9435983ab05e634241d6906d0c62190c35b86fc801b35341368d37000a0bd46b6829d1ad60b946308c5f05ce350c35983ab05e634241d6906d0c8e1d5c37c400b80960412002cd4d020e355c1368d37047e094c0978005069234fc1398d6b053a18e412a8867128221fc44a890d05a20d3c006800b02da204c68e8d43062e0c546b78d0f0cbe04cc3088d090d4a031c0258d6d060e03f2168c0051a9a09b469b82731ad60a7412a886b127a248c4338941112a21fc1a48d3f020e355c11f860f05a2350c18b8d6f0e72418c68e8005069234fc129812f1a9a09b469b823f05a2350c18a8d0f0266342402580c701fa03fc184845f1ada18fc3684273800a094c0978d4d1aca09b469b82731aba0a641e2825510ce21a44a089431152228c1de8393041606e469583d3046909ce0838d5704e635c43b1826d1a6e190c00283491a7e0ad433781071aae09b469b823f18be31841bb8379069610ac44d8d69125601044404273800a0d2469f82b50cde041c6ab826d1a6e317c630837706f210ac6b480411fc605b43878d1c800b09cc69f81071aae09b469b83591aba0d846b8835f1a3a353411f800508021f4c327870f1ad60a7431c825910ce21bc4a088fd10fe2254463908f0f0a1e346b486250ec2148c1ea835107ce002c22f88130dfa0c1c6a1470f98c21c3a002c2731a7e041c6ab826d1a6e0d646ae8005056a34ac1e788768e1f19bc3e683d1211900161368d371ada18fc0838d5706c235c41af8d1d1a9a08fc6b5829d0e7e1c3c49e886b1132246412c802d000a01041a88d690c160f5c32a853511861a02387cd4d1ada35ac39f826d1a6e0a741398d3f020e355c1b08d711106223c4949071067a350c1e183171ade1d7c3e686a50cbe1c3c181c7d70ffd09ce0838d5704da34dc1b08d711a9a08fc14388791ad618e433288a104e624f44398875124625044a18867112e0964002804108020d446b48d6d0c1e0c0c39f88aa90f3041c6ab826d1a6e0d846b886491a9a0a1c1af8d1d047e1f34837908f0ec235a4322804104b2219c4a08873112a21e2129c1071aae09b469b8253078634ac5108d3f210a35ac1a48361211235c43a887cd063e0b641dc43499a9a09b469b8287020e355c11f825510ce2504439889504e200241a45089820e355c1368d3706be0d8468e8d710f9a192484787ff100e41bc3cd85fd0c3e0e1c7f8856d088142166a6826d1a6e288469f8287020e355c11f86390cca2284139893d10e621d4447894112860cfc43388970e7e421412c8d6d06c210046b84a2184f2094c1e18d4d1aca0f146ae8d2b211642246b581071aae09b469b823f10ee41a451082551a3a24f4433816d1106223c4a0833f112a1ce41a78d6f0c1e0c5c1688d42a113041c6ab826d1a6e0ad4844508b9aca353469583c51aba0f0c0838d5704da34dc142829d1ad6422643b90691a3a00f40b68fe38cde041c6ab826d1a6e08fc62f8c6106ee0de41a4842b113635a44958645110321b412e4877820e355c1368d3706be0e8c0e88d1c84a735340838d5704da34dc11f88771a1e094c69f831b062a35bc6a186ab05a222044a1888d06760d04142829d0e5e3f8a129c2870676223c49e8253114121de6a6826d1a6e08fc43b8d3f050e018419d907904e121de43b90891aba35340838d5704da34dc11f8c61211624f44358a2106be0d8468e8d710f9a423c6b486450082096414e8d6b05024232847c6550a6a1e32846c2b50c920e8c34c878d0f0a0de40e88751206e1d9c3f48800a11735341368d371106223c493833b0682350c142829d0e5e0c5c7f1cd6b1fc619bc2474a219a9a041c6ab826d1a6e08fc435889904aa0a746b5866f1442095414281071aae09b469b86490d321d5c6b6863f210942266a681071aae09b469b835905320cec1698254944335c4321876304ba00141a748779a9a09b469b90891442223c49e886b04aa0a6443b4a21a11235341368d3706760d041428287053a1cbc69f8d6b0cde1a6431886470c963f8c6b48317008228846a15089820e355c1368d3706b221de1e88d5c8c0f192434c442b8c9610ac34e42538c0e180c11f8877113209cc129834aa1070b948415085847e0d24002825ca0e308fc177907ea0d718943c247c986221f22455c45f0da1228611f886b10ee096400082708d6f1f4c6b8425584da34dc11f825504ae00b4020803d007218fc3218d691a3a34246b68d7109261ada169c8ab10d1041e8388d651a9a09b469b82e705a635741e28299047e317c63083a9074e2284083886710d225044a1887f111a41ac83f833b1a1235b4097906d0622040a450cd4d04da34dc17382d31aba0a6411f8c5f18c2) (ReplayFast.packedGroup 6 0x19ac34e51298bce102c2b8512783c207940c590c283ef17ac0fb51258a4a3392461c7771185448e2f285d309fa1802890c1ad2025445e3bb9116a23f253c46cc90911b1230e28c85cf11854476477894ea23707ac10148eb8f42173c3e048638bba218a461c7c1030a230a450c8a10845045e2ee88ea8223044408b802aa233110c22086490cda1a6288bc5cf10d517ce2ee85f2a22b3f8c0de51138ba613b424b51118b6a1aea4a3c949128e1f02887c5e3033e083a3d5c17721091ea63d587a90c5d233e2788496917b24fc46746e3a13206f236cc6e30db1216645e88588db31b6431749078e42241a7fcc11d02d1254e4aa85e112a61f726a1cd430a8e15147fc510d81be366a883c221035217ac08e8169042e024c04f81f520291a860d482210bd61a8210cc5eb04313ffe06a8472920f17ac4834a7381ee00aa483c12b1ffd14a628c85288d43047410e43cb8d4229cc5c4890703d62d3c88387ed07962ec2884c17d203743ac1e643cba0360eec5d483350796067c53d51078fee241a80dc39114f51a8648387ed0d422ec21e5c5e307953e768838eae90b71adc45946a1920e1fdc5398b890baa1a845a787f714e20eec0f585e314523e746b6895510b6406c10884f3021a2e6a80dc5e310b6254c108820f021204342a98b9b0fc21c0480d4f9d97521a7c5c6902709ce3abc2ff8f9c8d4316242f2822f220218043509108a21724b43a45109969e2ea419a90271d5d441e0428f8d03b2353a882c405084d440e46d8836a1ab173486a5101845e408287fc185040521ae0c2886a920f2e9c5398b89169e43fc5d489071705205e00788fd102d241e19a85c30bc61eb41c59101079a2ec445c85e912121e6c48387e90bea1cac2688b9aa1ff43fc8648bb0a1ff170c5398b8903d6178c5a783bb21fd44061dd85e30b8607ac87fcd6b21fa2e0a84fc5c303d6178c84f50fd87160f1a87dc19f038114ee28d85d90a7543e61dd83c6a1ef14340b44851920225244288204a1eb06b480850f3835a15c2878c1ad03bd428e2c580a902d605a40618105009e012c220856d03bd3e2e35b883894e7428c5398b1694f304847fe48ef921223ba41fc8bd107d236e4aa88da94e72e245a78a7307162e0a539cb89169e0d24494822921b20e8c093812b14520ccc2ff87f71f1629e426a8a7321e22dfa53ccb4f14f22e04878c08102fa35247248045015d29c619a8333144d0716040808514e106f60e2854703790d262f282250691428e8518b16a1df166c2c78202a1db13fc24d50eb838243a642588b4a1472e0c5c48b4f21462e9a838c51b20e1439e06f84c9028d09ce28d8272a1470e2c86c85dd0b86428a498c933126114de1f78536a1cb06d485050a3a146047451450a386660f3445c8909120e17d47f390a3098213a426984df17462e345d48b9b172a17641f486e91ff542860fc8fed8bd63fb4850821ea16b15e485a50e3920e242445c83cca1c313d480d4fcf82fe080a33bc5e30ced1cde39887371f9d437e46388b2a1bb173c0be90a71ae207027fcc5e11ff123a62f088e8a1b70c5c1be50d98bd606d40fc821ea1af15b42b58380a1ab037c10050d38f36433e2f490cea1a3114c2dc50cf8f661fa41bfc71f100d0df61be856f06fd433642b8909129d3fe67fc820ea19706b42c281e08ceb04640b443cb841e19d41e550c98e3e17a43cd87a70fd1431e0bb8202a18b02a480850c3813e024c01545278a320f7c29348f192aa23c42aa50c18f2a1e64317453b8b0a14ea45dc8bd117525664ac88e19266238285fc6e90a0e12727f2cfe5217b166410250bb8106070a85cc0831a9142de19c83cca16b05fc0e050b381be367a858c369037d17be2bd84e30bdd42be28f85b8a15b020c00250ab819200aa854c4fb0979429e0be82029da3020c0df487387be3b421a5c203069621ca852c2030696254a168c5eb05a2018c10e42d18bd6353416881f50055428e2bd84e50be123ae2e188eaa143047411e4d6b916222e44aa890910b6241c6b5820ea0f7146c83d509f91d6067c485820f10cb22f4432509d8ba61414300509b8b8615f447581c12133240c425c93f1095425e4a489470f85425645888b912aa242442d8907041e16442f946778cee083a849c5eb1fd942462f583488f5f1ec43d7862ea11b012c0c780210209422e28f87af0ed542262f487b30fd1421e28d85d70a75421628d853aa0e30fa429b50638c8e1bda81bc0d50409403e28d8536a00f24244834fe3840635c635b8848817307ac0cf8351041d02de05b8011017135be42d89551adb22c41e44d6b8a8e17ca6b4c7230e4e18ba6b2c17f10d7146443547178e221c5c3174d438bc2350a439c5e110e535362f581b50431350e2f988ff12aa21ce42d895310e521de2e788769a7f242442b820283ef07dc088821690ff15e428c887e9a3b241c48488b89a1f25544a94c61830a225a494c5eb1251317e47f8fe694430b8c3174929836a3fb243bc3bb10ed2466140838691d715f42f948e98fba254c4aa88b1078d23362058446918f25244a348c39296226429548ab91de24244a787c0914710a4450c8e91292233244dc8131fcd226649f88ea912f172444ac5190aea14ac8078fe6910317843d083930fba251c4a4895690ff14ac0e0887991d2252442448778bc21e841c989471292))) (q (q (ReplayFast.packedGroup 6 0x24045d78a7b0d0e46bc5c152338f42230a918d009022d48be48086b7223548b68cb84aaa457212c0df522989be13945c5522787b616e2912c5bd0be1488e13c827d06fa0d4c0155221809a4122349c2790585029604e80a500551a3634686930c5d487e356862ea38704348e184a8a43b04340a2521b821a08325cfc6c5157529d690d8a750afa2e7a90dc5790aea29da90cc8c910e1485e8d6900487fb19441fe5215830a2282909d1bf02120872908c1eb041d483e20b8570a41b04348bd4943928611ca905c84f2066236c8e4d1c9041937762098129203936b66ee83671b594826873873508e5481e3248ff1240b187c3c252038d2a14242235201a23647fe80485f2a3fb401c2f951fb8ece1e128fcc0c301f947de13c82c6a3eb06b40f251f3881612da890c0ad073e44828f8c90122af1adc4639156a3df165c23951eda00e17d28f5c44d11e947a602783faa3cf15bc0f051e58caa0ffa8f1c405227947862de857509ae0f7c8af51df843e477609181270055476e277845322d13fee2778ffa9227184448951d98d4e23d28ebc72111f9475605381dca3a7029c0f251d186aa1daa8e7c12f04754736446833aa39719644c451c98aa2129a8e3c3dd0889471638484ab095215448e1c599041947061ee8528a37f343c46d87a10e121f6c2a784aaa37b019c161518f8b06176437484ff04e60fa48c748a387be17144518528a377013c1fe51b98e4212da8dbc4a512b21f6a8dad00d059546ce0cf810d037e46c64258940a28f06048a391af8b8e06043bb852a880306d420051ad87ba05dc29c51ab8aa2070a8d4c0d5093d469e3cd87e8a34b042410f51a388e6468646b8854a33f018c058519d8162466e00e818ea33312a48cbc8e110c1465602480430935464e1ee8496a3231664237518f892e126c22b918d809603f243cc8790379462e2cb87daa313166c3ee4101819204028c3c62f230b116438984b6a30707e410f51818042063a4a0c85f11be25028bfc6bd0e8d1eae3b687aa89671ad4259845ca2fb115c24c517b880a129a8bcc8f7122d45de02483faa2eb193c37b517388aa16e28b8c0c3020929c60db8a7084ab045412a516f824212ea897cfe107d244ba8b6c12102d145ae0cf81eb041945a639084baa2cf170c2f981eb22cb23fc819820ca2c740cc10948ed87be14a423688d711d9458608484a8a2bf14a434389010be122862e283df114214a249ac4a50e8a207e40f8934a2bb06bc015515b8f421f728acc5b5097d455e87787c0a2ab1b143a3515381a600aa8a8c3df1da5453e4a587c084db19541fe4107820e0d641364e6987be39a23c6c453096d1e1e3c686170f0d0b4e7ef82d30689453622684a691f316642534817902e23e28a5c64b07f9452639884a4a28f21e40df514584f20c9283bc279070909f613e9076a287031c082514180aa44fe32c9048a27b1134252513b8d6e243289ac5c320e1449e23691098b2e1f0a854c05307f9426e08e90d8a12b09e41be447b88f616e283fc4a50b32080a834c7090949405e205843ea01b011402485389ad706dc03485709acb05dc29e4a71836200aa4aac4c70d8a252623684a51287236c469482b87aa20aa4a0c5df226924fe2c29126927b0e34884486b8b9221aa168c1b505a124ce2ee909a9257177484a40b98bc602e2490c5c91ac924762ee8d6a922317ac80b490f8a32403244ac5bd112924362e790a692130c9c53848fd8bce42a212cc64504b117de1e7906888930a5c2244243848641fa108c5e3042109c61208270869b17742fb4245848a0d32167c243059d0b5612182d485af090c16b43e387aa0f8a1f2c3d507c90f9e1ea83e684af08fc12b425d847e0972253c5df094d14ae28c852a8a5b146429645f58bba17d23eec5e10fb908362f1820c8427178c10947df8bc21f7a3edc5e10fb51f8e2f087e2895b177c25644ab8bbe12aa252c5df094912a62ef84a884b708fc12d483d921220f242bc90910ad204649e8810904b24f441248a5927a229247bc94311ed23064a188c090d3250c43448fb9286248246bc93311ad20ee499883a903724fc40d489d927e2272479c94911e523564a488d49113252444448f592aa23d2457c8af1239232645788c8906b23f441a482791fa209a453c92b114d210e49588428c232504308480992822022454c94111511846486861091f3244430848f7921e18422cec8fb0b3923d647b859c91e723e42ce455591ea155240dc8f30aa9003e40d800e90232044007509d8cca09de12082768bdf17742f7506f8c9241ba107c5e3041d41c62be85f18bba17c27f0c5830bae41c23f0c5e10fc114de2ec85369aaf179484e490789ea241a69bc03f1fc1238e2f388e284d7091c13543f987ae0fe21ffc3d707fd1dae28f876a82eb14840ba4267848e099a134c24704d118062f286008a7f146c29f45398a3614e229ec51b0a7911761ed845c87f70f5c1fd43fd87ae0ff225cc5e70971105e1ec84168977179c25d44b78bce12da25ec5e7097912fe2f384be8fd317a43f4426d84da34da083c1071aad08762f5821c842f17ac10b421b8bd6086a891c5872245422e3ca908a9fe717ac7f951398242407210fc5eb043d44de2068570a26b08342cc84a6a267114c24e51319042242a897c7cb093544b628084408a6f146c3c18536a257) (ReplayFast.packedGroup 6 0x21de0f58876a35f031c96642598af246ba11fc23f04b1457e2ba85bd22bd4d560d49354a663160499845378b0614da971c39d035a4b8a9acc185245d350e3d083bb1a854d5e6b78210a6ab088c849480b8a36202a259c5b9085b033c259406980d210b420b4949889a25224aac44d0b9625529a9d1170b36230a9a8c1f90bd61eb42ed85b8a69f11349734cff8c42186434e850d0d3133b66768cc306c233fa9a6c507093122ae3bb88aaa2270f5c1ed9112a69716042e8900e89730f6c1ec84f9024212e29a4c3d707b6174c2828496a68f0f5c1ec86210c32161c285843f088202ac34c53458a024cd29a1c3d70c5618642c28785201d38be7128e6306b238ba286c50d26694d061eb83d90b161112808d27d20214cfe3ee933d8aa6083a0ccc50703314cee99c8f6d05ea3d5a99cc2e705de3e3a99bc57710d543ce2f4851d07b226e63cd90f2936b13bc0cc49b39366131426b89b4936726e426589b283330f5c1ed8198a66b0f5c1ec80a90b161102999cdcb1bc20bac6de48518b7a214491248ed836a0e1222dce1306c2383208ac11508b612e2450c4050b9a15fc1ef817f0a52228447388db11d945562709154a02f13d480b53318ba214e2997c0dd01be2c42490c57912411f16198932e8f7f1efc2c787c4a65f1b1c3a3505f809e194482f471b8e361c5431744498d7618ba120c24108914cb603380ae992b323c64b82e719294cae8718fe6993f0f0c64f5329991e32a417a8c96a64f016c044882511054c96324869ca647193415e804704d14c861e58ac08d570ba43554b8b88d62e2a98fc66f091f1d5c24745a98b52169c38a86baa63b074411c42458ec605b4122531b8d520b5298cc04501654c5e02d808aa62b04c402d8088a6271ce419e5311814e4bde13c82c0993f4bdc64f530f862e0e1a986c57b17b94c2e86181e2a613017433340c181820b52983c05d04ed4c162f485e510094c0e39c865f0d014c0603082768ccf199c13b46e18dc218ba97fc06121394bf60f585c304014bee2fa834d0b1a150c25352258aea489297cc8510be94bde2f285eb04754bd634092f3915e21f2976d2ed06754bc60198fdea503197c94046ab817a1aaa940c63925024bbe01c8fde8d571aac19f92eda0ce0b52301c6030c121b42975c8c910514ba62c4822f1aad4b9e20284cb094d4b9626884a8a5c7162411881e0a4db089c93652e182564362951c043029a4a8a96fc36506b63bfa0e4c1c906ca0d6c78c41c99e4a0d7c7d5406580ca072496352dd8e32104425b52db8bae114c27786e525b30fcc24b52d78872192c02483fea43b132490e52d58af6132c2f852d382e2032c01552d18af60d32967c585013e06340ef4ee39dc63acc39f8edea59b0c040268104a59724c448252c988320f8a813d02717514b1e02280b4a58b009400c8104a58720fc48552c181be052a95fc04d20854af606e8a10a57703248c652b98d6e07fa95bcefd1e760bac7864d3f9b623cec17b8f0c913f0db469f889e9cb7396c95b8f8505ce3c6295bc2eb05de3bfa95ac021032d396e7b28f5505ea3bc272ac0c9202a03f2712ce551cb63c741b48e249cb70d9c1b28e5a9cab3eb472a836b1e1d4ace9598da705ce3722959c2ed05d23bfa958cdbb1eaa0bcc77852af8ca6099a956c04b032d08262e680e5040d07fe0ff859104114aae21f82bf08814aa6254858d0be14a9e2df85f0a54b16fc26e85f0a547030c07f4fe59202235435b85c31fc9003e00783e4a543014429f529f80a2015429c529d8c36005c316818f0f0a421294dc3e924c12f0e2e085bf17854a6694c86c70d8a2df294ccbc30d922e1294bc5c10be14a562cb84a4a5271da4948c64f0f094a26807928921094a3e2eb853ea51b1e1432a8538a517421480781732513014c0c747a98f5247ea943c4bd097615b42da821e84e7160c13950158096013c29c4111a4f204420d9c27b063904460889279043a086c0d99014a50b044c08c802aa4a7013492952838afa17ca940c681115e21c293fc1f9043549f62af856d0889046e209811b097149ee17a8ef4a4c302ac930527983ea06bc10c527789d22bfa91cc7771129486690c83e281b7036c91c5275904e246a939c4af0a2549c602180fea4df11342545203a17a11ca43fc18110fd45762c39202a29306cc8ae506989b21134202906891db1364226914911d949b608e821aa4d7037c6bc4a4f8bc2177c527526983d6443a933c0df0b9a0812932c45d0b7121fe2e3887ea36710148d948ab915614aa931c6cd0f85498634a850d0885497e028925d8cae412292dc0ab088549660298988a367020c8d9443b8b1e17ca217c43b085e15c2336c66d0cd615c2451c4d91145495e54e857d1875495632b8788a4a7194c1879048a4a30f7c294524fa23a0e4a926c5c70b963062925c2df0c5d3b2e1ef8ecaa0cf419c446524989d217d288dc5c3223543d6056839f21e924ce0be8932a0771b4481d82d48333176c37484968327066400a8192a48f05fc499524581024452917c5c9245e3f9a921c50702c929d653a8ba2a483253c42b890c94eb2e241d98a7b17122b0453a822b162e07ac2bc8baf247f445c5c1523d8fea2ec291dc57711d948e606f80d707c6003e464800e94eb2e241d98a74a46b013407e4a7594ea48d45d15237825612fa91acba71fce)) (q (ReplayFast.packedGroup 6 0x170c90046bf8e921b2435f91cca9730da410154b782fe14aaa5ac0d503fd52ce00b8027031d52c680a810490370324082459389b241a4384844d080a237c8db8593103552be842853f0b064162a56c4cb17e152ae4749487a90e0f1aa54c173294f01440cb54a585f23ac2a51c4e30699528616482c10d224122a4fc65907fd527618c875ea0f341e4138426d8a7209b4842549b82121c049cb54998cda1a74992864b201d47f68fe88b8a92f0144821549591660f32a49c2d9063952462c5818d00ad523e0b8817328ed43ce86390848ce30c9c1e544b1835a1e6ca4690890bd21eb428d85d90b0a43cc2b882750ce2105c25885b8a91b09341248386a917176428d87ad0f9a0e9c81c900ea91305840b581090982129aa43c8b30d6e43ba965d2cb0e9152160f58676a9071e048e8548185224c227f1c5c9216a05fc7f153b9836e4ee2a3fc10920052bd6565818115e951f608493a6a3af04848eb54738eda51cc843547b8d6e446aa3cc11302d151de3cd9089070e0c5c1d754758ca2193c807547382ee446a472c8e510ca08328d0d47128a246848f754718b9e1b34a28946fa19a1f0aa36c76d0a791c5e3cd8717211151ae30e86f6a8d3029c0b5546789ae2f72a32d28502c1518e35e933305e20bdc7ab546187ea12629ecc5c727b1517e031802aa8bb141c0b5545b8792216c10254598b1a0812a2bc48723d1515642d9450a8a7141418354518b9a0394102437f8f360dfaa27c3f30a7d4dd63d9871e975b1b145d64a1d8ba6140c300490992124dd49b98a1ca89b0cb41e4544b81ba0812a24c32f0799511e36387bea88b405407f47bd88da4f8c3de405787e2403480a929f00ad510e16c93a69adf35bc107536d8d8a173c06f84e1040a215442c88d712a24db28f1c4c323c551066b491a6a87f09e4a1ec79b070950ee22691a108dd50e61c48177219550de1898987093550d62b085b8a8670fa4221543184c2196aa17c4ed0c0150b62858306a857261c189529d804e4a72a14c3f32695509e0f281e1070a509613f9318a84718bc36d845505c61aeaa10c7870b66168c8fd83f30c9e125aa0fc5c10be51c7e38f91a6a7731e6c9dc50818a724204842541d8786201a893c5cb224d506e498894ca4170434226920b0409471e20191c6a8330b641895417866a0f328d1c0df2346499aa0ac173075d4536262914c8e3b1c74a04541388ca3b6aa08c31506254fe622693f8a81f1da41d751378f3a44da9ffc10d089a4ffaa06c5e70816147c3cb8570a8170b9408054098f364222a03c65107f150160d6839f03c5500e2e59262a80309e416253ff8426465c9fc46b98d7211729fec4c920094fee80c85b888eb447c23a53f98992129a9fbd3e308e9483626d844d241941ee2c0907aa7eb161c20584f3088120361ec880ca7e71af43df53f1906e05229f7c17726614fb62c09015277d4fae1f79048a7d30e949e953e78ca2191c21f53778cf201c49bb48e38816238a9f2c4e101c21b242394d099a1217fc681411b89f2046a9f1c3dd0eda4d2a9f0c3dd08d94f7e28493dd8d2a1d7a9edc4f9060d4f660c088aaa7af04dc10653d58c8e1a5a9e9c1090639094e120805d04a54f4619383cc86ff0dfc3f453cf8f064212316c61b0c5a1e129e6c6e70cae0c4a902c61324094f2e30c862b0f094eb679c93ad1f913efe30c86210d2d377e7e48ddf08d63efa9e4d2991db9472e02a91caa78f014413553c58d921d2a21ec43d0d3d4f0e028939ca78341649a553bf8b0241ec1369330a77b1b2419880e11ba511de538857088e311c42c68476a77715742af8382a29710cc8a553b984fe0e1a9dbc65304d52eb63668bac881f15742af8380813b103c04e8444a0d7185483553b5821a129a9d1d3a325214ece03180aea7633b149d7ce1b037634ba9d6c2991f414eae7c78fc90e723f2a9d4c3591cb14e9e13c831ca74b1da49c453a38c2e189437a53a189c23b629cfc4c5254d4e763299048a737195c1355399882612fa9cbc2d9064545be27d872122dd4e562f3840b10154e4e16c831e91c7238c25e9391825200aa9c7c659244146f68de82caa71b1e1c73144a18aba12828ded1bd016145e63d19178a7171b340708472a6cf13d49b352598ca249629c4c6570f094e162dc86b527094e1e36687bea70b1cac22e53838736412a141c2e305c20a0a9c0d09925054dfe1cd9076a6fb15742af9076a6f740340ef5379926222da9bbc58709e623329bac909065a2d3a9b9c335065e2d3a9b8c32d07994dbe1dd86770b3623a29b6d1ef0f853f167e28ec4a3df163c8f748f78f3a104469d46c38d8a1efa35fc6c30d7e23da7e2c5ff1f8903d607880f500554dae15d843300ad4ade95b936b05ea0b9c7be536b9f4a0bbc7b053699baa14946bf4f5b9eb60bdc1748f769eb73e641788f5a82eb069c0ba53418aae15940f051e78aba479a037c1ab00dd33fe27d916c9313361c6bd82f51afd02460548cff2681023e22384410c962622000c08f000202421f0c4d90d860f8423653678e4247ca9b2c1ad014e0e7c0f253638f364d860d6839f20ed238e09288e2a6bf161c2798600962b1b143668b14a6bb048439584bca6b71c242638746a4a3171492846298c46092412586290e5a0c7a43fc77710fd451e2bc9146914715dc451442d8b4210b2966c649105d) (q (ReplayFast.packedGroup 6 0x1fa42d985b7097e15b410f46e38dc617ca289c5131fc21452abbc0c501fd55d622593e4a84f0d647dd4b63849a092c1d74909835a509a195c90917120cac5b1833114310cae194832b148155ce58f957196921ddc59e49b98bd226e2ab7d56f1cf13bbe1788eeea8d7184ca35556f9d2a0bb46c8556d98062fe43bb8bb8aad727544cd877713d54e166278bd30eee30f237fc48d0dfd42ae0d390aa8fcb17a43f29384aad30eec0f587a111d2559e2a98676aacb16241179364aac7040c2ed80c88e271c4c8f950ff8b9243faab0c4d52789557e0188635083e14941f294c70d054c1e0ed81cd0ae141ce019930720e63f7a901c22b043544f62e780df29c6253c42b88d92405153e46d8d0f227a153c3ed4ba18d9a1b145d0542f8ba650ba13dc5cf04f52476a0f891d120147f68fe83c8aabb1db4475555b87860dfaaacc54f095945ce8b9862e897713b425d555789661fa2969c2250b1254449698218aaab0e2ca0b51898636436248ec8c729a510ee458843b123a343c2a291889adb0eec3f08d6c8dcb1b943175553a01a09b2aa8c5d1201a4efaa7cc1b51fd94a9e26292a729f223fa224c51d0a3e16b42d78448aa9f192c1ff40c18d520302aa6c465083a0f8aaa5d04f048555261af83631d11550e376849a887310e4aa155478036004c05955458c72096a05cc3bb0171550e325869ca17715fc85d41f78b162034015809b0881047e08f84fb03ed55060bb92e2a12f1b142e787a120d2425c46e4879830221e412c54ad91b640cc0f594aca877173483d934b02ee0f74a1d81fea2fb02a42c585d707d209cc28094910882062c40680f322f954fe02f808caa7b19243c2553b91fe54e6384952692b306b41168958aa6f1adc48085f4aa6b08a4810551baa264b0e96181468e1f1c3c83d5517aa2e546aa99c637083e000497583e2a5a707940f08063008a4b4aa98d1d5014e2104160552f8a42146c0cb537b8b0a06349bd41f7835207dc10b816903ea430aa96c63704820f8c4608874aa570764057552989a6465a213c5470aa2109a02bc58300ad24ae3d083bb03d635bc1e485531255549e46d8d0f231554961c6887eaa471614946c5d7251a421aa90c0472a3f1934135551d9e023c8c1498eeaaa3739e473e82a71d0954661c78a7a9c4f389c1b18f26aa2f545c14e82991d85545e75782a11d4d483e006920eaa2b05f405c52a991b640cc95444eba006042419c84eaaa2716fc26f85f4a9f7150c25254f98bbe16fc8f55103a206439a904c171031d1e2e28d851f0f15462e25584a90a9e462a278c72109e125661ce90c48fc7134c9e288ff29f253ea109c213042215442a985990b3612b44ac87e291cb1134264810d0b9a037c0f5820d11ca217443088d510764822a88c1a9044a0872415c63d08d620aaa87c02f0c6611aca86c41f07c5542e19c90e3249154262bb88c291571ddc45595078a8a2202a82c3bb071a0f1aa81c22d26c954062e185f2a9ff040c859539982fe02e22a6c3bb0a9904a609493988f5f1ebca20454d9a1e40cc2a653c591b640cc9e251d790c2475c4708543095553ee2fa834d0b1a53ea8cbc5c10be923e61dd84d311f223fc8cb442d8b6a10b2a68c1fb29a147463cb91d0a4a315dc92852cd8ea24b3272ac51b1ca920ae01d882a9a8717046a152158aee4852450c4c7114153f622a86baa9df170440953b587761c243f044eb828e03542755197821a134ca77834d0b2216342a18211232e4ed2a7dc54711c953e62c885f491cb043447284a8a387043426985f511fe1fa481988db0e02470aa7bd41f0af62e322a6c2110426166c2a654f589ca4b42a79c32729e30e2c1e654ef89a617d447c88fea9db1d743ab849aa9d71bb427f849c92a709441938f06820f041c6ae4947928e22ca495c95311611f868198d0f0fbe1f842cd933c88770eec45888b91256343c803843b0a99511e3bb9446a9d323fc2fa54e78c9a2102a72d099037d51fea3f8c2ca89f4974a279048a9c71e843e150b1a162070aa5ec2e101a54e662299398a5fb52f497e8be0a97b138ca5e54e1a50a059247cc8db2066043410982110aa223e2a6fc19f04251dce3b78773102d53663cd948d2881412e34a904aa3df13748f7468f8d1e5362a6ec58b24fa078a141c279250a0b041be82c9063a0d543268282a9b7157c1c354d98d1218ba913c51d244d535e0e782c897b713a41a64a399472134c5ed54d5893e126c2298514947b13942658a3ca9a717041c950ed8dd243b2a68c35302e913c609084f10977114c25d481390261f0aa1ac453286a12fa13dc6c70f8501be13d806ea99f433c40053fb80e2078a96ec695087d13be28d85e708a613bc96e93faa1a3179c86854cd89a604348e4c8db2066166c2cb91c8a9970fd429c51c5821a4712a62c05105814e460929390864b0a0419251c3a98a470aa64c68107c6531e4608916a387134c8e153c5821a531a8bfc331278913ae22984eb29821274380917ea98f470ca62c5510955530e39594c188a613ac8f953fba5b64fea857c62f203242baa56c44d255304348e451d790c240cc47088ff255123f61f584968823104447e440b8816475a85fc5db217d4bf627194aca3ff170c8ff92fca97f09fc03754bd89a22f6a88cc3e9223142ae2b281ab215552ee3958121064548063368698a39b) (ReplayFast.packedGroup 6 0x3ab40ad810301fa122c00d80210162065c0eb900e8cff065c0c7860b8b0a403a16bc08d05d63844ade808d05ae0bac73c437b86d22f3216bc2450836107c31e808d05e20bac35e95bb1d6a14946c88d271d5a3a9c132815b06d20a1415787631d1a117c3328d37118a41d449c891b0efe1b1c33f4245811a0bc417595bd048a39e41328d9085570a5c1334245811a56f41228035050a18f417882eb1cf2349c15782ab1d1a19949799034848b023417882eb2b7a0b9416b860b0cca39e46c88e8d009a0ab4157925d1d4e349c75a824506d20d747088ea502e60dec0cb818f0b0a079216bc2850c7a023417882eb2b7a0b9416b8e791b220aac0268d2724ba3ad4aaf86831d2e384216bc2850ef618f404690351082245c48d88c1104e0f8c22f8285011a0bacade8e791d1a0b5c157812f262e349a420c2850c7a1a0a3bdc63d10ea4c2443e42ab85ca39e46c88df1008e570a133c665083e00d431e952d04821b2497a42458c7a00d4155824507c61b34364877b126e1a12122c8c520ea24e448d877b0d8e1a12046ca6b1d3256dc74d863d108256f473b86bd05ca56ec12282b905763494ad98e951d3e0234a2c8def20b50916751863d0832410c132826700a2011c6c7864d1c1e34942358e9f0a4a2dec45f8819109a2454751949f052e3a2c1b98244a93f2d4c7f08b5694d756dc42095bd1cee1af41728389293e56ec751904304ce0144023864d1c1e34948088e9f06d20aac0dd8a6a9bdf245c707804d1bdd527eade8e772b6e3a6c31e884108320a1435e82e52b663a54a2c804d24ba3a8c910864d1d3e1cfc342891711822dec707949f1a4a02ac05687631fc2064a5bdc03f16f556deade8e77227f0154172913e9d2f245c6f7c8c1293d24561b18e9706e609047454841ab7a39dc35e82e52b665164026904305ca56f473b86bd2b6651640268e9524ba3a8c31d89151a4a0a146f788410c9a196474f8e9b083e1cfcadb949f806a107c1f291030a46117c0cb8021001537be17295bd1cee1af4ad99459009a24546928e0f011a3a6c82c949f0922513a046c031050a0b94ade8e770d7a56cca2c804d1d2a4974751863b1bde41d4464891b1052416c74c81bb011a107c74f95c58c9a488282dc285055a0aec7458e9f0cca107c39f86809bdf00c417295bd1cee1af4ad99459009a4974751863b16f6107c82d8e9e922b56f473b86bd05ca011c9918e9f0c6656cc74a94590e7e570414282af1d16199433f891510324c046f795c3829a47e2ae0c2e52b7f011c82155bd85ea0bbc74a4245848a3a5a046c08d0002016c09791f91bdd56ee1728657244256e6ad99458a613230445783e30d921a02979d2f30d053ace40c8240952711ac2928a9295bf2b7c06e80e115c51f5676e841f1da51a8e49d82d713161a8c02387d505d2349409d8adf9496039450347d592760b5c4c587630ca60b943ea87851b411f5649d82d713161a8c0238d0300aa366417287630ca621046bc8525255e1f54528832d066205046cd875b17ee2f2c1cd83691b291f56957876d0ca6210402a92a10a7a1f541dc855d0abe4dfa4c5c98b1b1e0b9c6c5498b85e60ba473b46a385ca4e743b142d792761d8c1728e951b220bb473c8adf05ae01549ce42d785ca0bb473c86530faa1bf483586ad1d661a8c75a8eab05da39e417286531082384401b80bd273a011c69386410ca6210470892af050a0b5c441898b208a4c245bd8e8d083e0ac475755b7a98e1a1256fcd9105da39e432982e515be1e163e987852b6b189437e4adf85ca194c4208e11273a3ad495080551d56149452880dd01c22b7a49dc2e502051d8e17295b3020651620b6c525007e05b43b18363127556cead982f705e23a52ad9cea105d23ac2a2ccd911b3e0bac6c7520f821a07ac06e832d028e20dc41c92a90d6e516213fc27f241d109e45a88bd1096109c85d4911a3ba2442499c38d12654106820853cab6308a449455af80e24452ad6d55303c51f861dd87e0a5f3037497c55ab90ca257443088e1021a56a6384918aab4f3a3473c828b1a4d52d60bb94b4aaaf555c92852a180aa4a822dbcd4d0b6e469aad2c23d230608eaa1ec39d2879568e20284cf09554e2e226938aab43112c973559f83d635bc1e48553116222cc68786b721de1f72931c5cf24c556762e180dd065a4b0aacdc17f0a5156661dd909eab2f089cabf555791ce236c8f1411d823a044480a900d02c1086e84987b30ade555c10d511fa23e1f0a9fbc85510b2235c4a887c30f7e165c9fb5595a8a2166ca0154b78b9252da8a7c8990b36453aac9c17d071a564c0ff88530d6e212c45981bd02820f32ac9c13f027a56461e690e90379487606f94ad106e4872404c0d7101222fc1f3558f82ee07fa100c5c902fe0802ac6cf8b03fd562e1998148ab13173406f93fcab0f17642dc4d4383d6350aac2d0cd11d520ce4088833021d460e0d49182ab0707ac1dd8205109e40cc68792110aa6456a961d2c30be94fee1e6814907124fea905c1eb01be132490555818a4a1f02abfc11d24fd20f641e88b8aafb0984857557b8b6a169428083ed01ee1262969c1a925a548063269200aa1b195c9e344318ae210c40f253ff849a09241be51038c6e5432704c3bb033e4ffa701c44d2206129a688ce091c06107c68855798bae0fa424b44bf8256))))) (q (q (q (ReplayFast.packedGroup 6 0x1424936532f90b642da990c389072250fc4c2531787ae0064014818f2661389e1eb801907b600947135309810a001297ac50701f2550a979c5d726854b7628e83d90b0a26e2936c0af088149ae27f86ed2af148fe2878229060d48f6998925f269548b61c4943e9c4f174c28184971c4e1262717c3d707b2161c28492dc9c4f1bb407e4e259c5e38941ae83611c4d48a61b28eb6a43b3c3c7bf82e71ec535d60868d74a4170e44a0b51f38f5a474a8f8c57927b1474e2f581f9244d46c600c8029032e4b8a793c5d1268538be7128e2f06b60d7c79342bd857a54828d4c577222d26ce260933513654676352863f0d9e40fc9784dbd9b5236f41778de0a21b08140a2910b83d24692456c8111159440e52d90e99696309c3b18c36a1674a7ca8f50a38bb2403a82dc3b307621bea810c79b1009402631a841f16f5255620283df12a93ff608b817d23e13a5e6e58da905ce36f2632d007232d317e0be8e14976707247304bad8bb643425d5c84b1da12e769bc8746973343a485d4b1b8e12442a275cbaf09d62c6a406c17d2b210fb6223844307da203258dc7ed176113ae5d78b1b07662e2482d84ea90eb35ac80680ae89d70ecc5c48b1b0baa1fdc5608ba9170605f443a8b172b6228a4ac990b7116222cc45a88b711b6343c35b884b107624c40ff81bd01be020c0988b95171a13acad48b9a972f04ac8ed4b9382ca0b84a584b1b963629ea5c7c2891f192c6e5c78ac103d61fe41e58b8916360eec2c485d517061fdc5d4821306722e6c6b693572b3e1c040848177030a400425d94052aa62e8a5c7cac10ff20f2c58b839f27fe26449694b1b94521fe4ab293209633143c1834ac38f2e0d541c04abb8d7a46a253cce972a2528b606f9513201207fa515c39d23e928363f08c5e922b014c8a5421389aa084a43ac19f077652123bdc10921b116ee48a8b8d0ef62b04891902102061fe43fd86fb0b7621d45ca80df1b3e1fd45d68bb290eb1fd451645bba04228a489187f90b764d5463245bba246408408187fb0ff216240f5839d035a43d497181e5169e05dc0388875141a13cc9af8a2b0b3e16842dd87a1225247cc3c78701214a1f6a43ac8751726132490e4875821a1c2419b84d510e9283637d8b8f173a2e623bdcb8d122a1dec5608abb141a0c0a515cbab14562b0c5cb4a0d8fee0ee23bdcb8d122a428c48a8b8d0ef628343f68b1a941b2e3448a877b14f242445064a79a2461dec53c810316322c6e8488b1a9633448c3f886fb2166037c6cf8ffd21222c627fed091162929e68488b108ef7448c5ca8b89221a16842ea919d0ef628a45d4850b22461bec53c8bae8ef72e2488685d5233a448c09781030ef613cc7fe84e117513ff66cd8ead01be0ce455f477b825e1bec3bd9103157a2e767fe8b9ca33b1fc45d851038992440a886c58926be440430084c10a122ea45cd8a2922072b0486ac10d067223942a88e0284270eec10950b3a1222aaa851d1010baa0ee281cc8d308e54086891850b21452aee87a83ca84271c24ad5810d042524565c690392246245455d902102062e545608a291712037c19c8d90a0b70e345c14abba072175455d8bae958713848864abb95761cbc89185d50df62b0c0818b950d8a42ca561d123172a17e439791230baa1bec2d08a798d8a3b642638a7917352aee39791230baa1bec2d08ac315761b142fc93a113fe3b642638a79157940e6560891522462e245d485090fe22e5453d8bb1060e17345d1817f017224a458b4915971a1fec5d489150ff22eba48ad05b15821fec48a86c50ff2448c37d90d5207254d286ac103216742cc514505ba2462e5248acac1122a29ea7fec6c51d3d245691e87f9122a2c5c5d78a2903d650b45d18579247d24563fc9123122a3196097810316324cbc58887fb0df62c546cf4915825e1fe489181eb18ca2e5c48a8177032643542e88307109e4d7c26094ad173931960f5819f224604bc08185e10b9e1e845ca80df24ce482c632884f10b223d43fd903312a2112c10687c302121b147fe8b98a07316949365035880a1c24086922d24353d461c6818121f53b462bf8ed09c1310147044f4f821a133c202819f236242ea49bc93722ee07726bac0df1ae93d2e8da91bc9e874a7c92e4e9f825e53fa74dc1eb124128960148019031e4efa511d229144a135c511434f83d6446c1a7820e9d2f402493341e783ce0eba748cf511dd60d847a54a7d8b8e29f26a4ce91054239d269ecd491a7a0a1c69a4a2194420c8a74ac2e3075d3a2e022919c9cef030c7ee4def9ae242d26c7c0352205349611691d28e231c4435d4b859e9e0a747a14a7d8aee14aa535c20d11fe151c2f84a27808a065249bc05307f524560818b97158629f45c28a2b02fa49aa277c5d709dd23160f59116838b0714696437986ee0de413f4875a78a4fc2426c22b1251210683292a120851dfe2e493988ef72afc5138b9317321d8e2e6920a8e9b07ac0cf90dc8903101470142d78c8e1d3437b4245890e452a0ebc04f090102360eb808d05e20bacade82e5048a39e2080c04f20720402122ceab271e36420ebc08d05d656f473c81d7011a0bac757808d05e21af4a2c82e52b89075e1ee808d05e20bacade82e5048a106420f841b03ae0b5c73c876304ca410c0238d028ec70ae469341d79cf2014492f8d911a4e) (ReplayFast.packedGroup 6 0x25ac0cf8025003e0f5c00c83db005207ac0cc89dd0a0a355c2e99453224615cc24c89d5032226dc06a817f121e080470c8853083a48aa0ccc09112d6170c2f881eb012225ac012801f06fe27c434e819913d61e842db8abb0bae275234ec09112d627c4acc89af0b7f17b41d987fc86ff17b44b581eb0f6616fc4d7869d13c60dfc37a83b513211bd62e1896b0afa17cc48588bb289216dc99089d50abe4d0a34ec5c30b6e08144ea80d5269916fe2f6869c84d302444b5820b004a007c4b982690f6616fc11c869d83d61fbc4f58d75246227722f8c6b712024a0a2dfc3d707b6189c30c85052692174c24c80f90e3e1fb437b426993e202444b58025003e0f5c1ed81eb04d2277428285d3046612644d780d50776443c42e877f0d6e27549f781fe84d302444b5857d03d6189c31586210c3209a44f5941f1fd2143689d890084d3024410585ed076608e2048c025003e2724974934513ba26dc2bd84cb012208b44d789730b8617c447f826913e24ed46a189e3033227aa048c01f004a4ba44ee809112e609a6313862b0c42186496e89d526b23fa2048c9c9003e009497489dd268a26dc26586210c3202444c2869d11ca0f5c00c861925ea141c1348ead1dae0a7474140919392007c01292e913ba4d144db84cb014e02440cc850728d225cc97980d503d621444ea409193e226dc4e483d70c4e18844f18fbf0e5a1c2476a8edf083e34c2012c01f1392270401286f513ba26cc2df86a1130621cc4db850d0b16278c048851d07b208b42fa89af11fe4ed46bb48739392270437a89dd0af611349cf88ff1202236c35b897325ce478c0f581090e0251449cb89908deb00944e0801f13920f5c3108619045e22844db84c30dea55944c2869d11ca143c183887313a923964f889c90c4e18844f1872d0e1219f476f46f5845e22844db89c107ae189c30c87f10fda278c4f58f270dea1b148a889d4914314349a340259392007c4b5802513ba22844e084c512e644d448086b72afe260c4cd81eb0b7e429a450c96b1382272400f802513ba13144b9913512021adc4508227130607ac6ba83b313d522864e4801f004a426c11c402592e625ac4e08025135e1fec4f19347136e228498b89d4804b27042e6896b07ae0f6401289e30a1e4c5c4ea857902fe239426189b70b0e38bc220898500e20e440de88490d6e1a1c0ff84672b3523964b5931713aa05fc00c80290322143c2e683d707b2239470c89b70452161c71784411306261403881eb07224452472c96b07ae006401489d5032205fc734402592d627043979347136e228451289d4803f27244b38a6b1a2225cc47289af1a12278c26a8dcf003e270486a89291305007e6e789c914d634444b3896b0032009400f9123136e02c40418929130604b47e74dcf91ca27245358d111a120f6c28e82351b9e4d442e991d30f661ffa6e7ca6b11ca259c4d789c91a2234244f1833909aa25cc00c8025138203fc06f85ff1b9d34264b3896b12e60064012801f1c4e49b44e080ff136e02c406f84c901063422472cd11003e0094472884d025923964e489671a2241c4535896b12e637dc4c1819f03d6083443088e11c0e23943fa89f09c0f259c713926d138248344db48e58fae25cc0f58a6b12d6067c4b38d111392189c31089e30e5a13544728709206a381c9cc89c0a0e3042408689831bef07e49014d119a22260c3bd8d111306259c535896b13ba272426983db0a3a37dc4f5935123e625cc4e085d9226a037c4ea890102fe4ae26fbc96b13ba259c2698df70b8241c448588bb107e45944d7897323ae2614040814501ba0ec44c851d792ce25ac4ee84d30b8237dc838890b117620fc8b289af04f20e6c18f9199874a0df28b2d165130a0204ac551658c4e18ac310861904f24e4c7f48991071a4dc26fbc3db0a3a1c044b9913511fe240446d86b724de12a44e0859926a227ac6bac90d133534464b38a6b12d627744e484d3021a067c4b981eb22ca44d2535c9c9004a007c9c7812d1a22260c4b389dd09a604344b985c314d61c048a28985272e264406e8329258529ae2e181eb09a604348eb93c514d534464e48967271e260c086801f004a04b4313851d07b218842c48d111aea4e8450e91991bed4e862c48d75143a4e844f14d7592e6259c00c80251aea2702688c967271e260c4e489731a224e844f18e270ec627029d0c5890a3a0f643848d77937227c2688d38f130608c44d785891392007c012812d0c4e14741ec86211a2235dc8ccc9b90e5935de4b981eb12ce04343f88e2713e227041dd844d099246641084d1192e6259c0868019004a344471389c101fe037c6bb4d11821a0f5c4f1833909aa4354ab08e07138220dc27e8149136e3efc0388d10a73313f44db538fa71e0d244ee538fa6aa26bc0d481f912ce27242f684d3271e27c410f897302124e64ace8990a7331ecc1da837ea71f4d544d789c912ce134c1eb90d912e604242e1959d0bea264448083b5118e27ac9e588eb2ad61614979853d138205dc5164fcf821a34326bac0ff1ae916de2e18fce8447088c0da943d0b6e0c6c10e4abb822e2aec480537981f21bda55dc5cf07ae0f6c35b88c7040a2aec3e1534d87ae0f6c2eb934ca68717641eb80190052063c29c533585764f1a048c58b26ca0242936c3d700320f6400f85871c5e)) (q (ReplayFast.packedGroup 6 0xad43ae8b7499a31cbc9398cdb29021cd46648cd9056a4c7a34dc16d05ca1a6a513c29b006624e44378827073231e443888af10ce206431c930319b60c6c1208cc88e73332c0b682e518da0c6c66d873925011df60b6824f077e289c189473382ae324a13bc27718b91a6e22f8487047e334a13bcccb0efa09da342c75304de333c15a869e87f3191c3ac869a84ef00cc14d893910e222bc437904710ce20640b682e50b5a146c2cf8cd502821a1466b873308321074669864b2a9e0fe4027845f093a31b43ab93d501d21974337800704ee3322399c26f199e0504019829b127221a4446886f104e05b41728399011631e402e8cc9056a19bc18d848f19b63364399833e8d0b0a6c3a184210d09289e28d8419083e334c2429406927305b41728fdf0c8618e466e92b919ad1df62ff8c92877f146c1df460f8a3614840ea8a268c13107c88742579d6633220c8c1d9192505b628d816d246233720b6cccb02da0bcc17a8c6d19b2095c1378ccf03220f3c649425786d64c546414191a0aa146c82f8cd3262a320c29287cf179d05b6665816d169e06441378ccf0a360dac641839f03250646665816d169e09bc667864304ae219c40c819119ae0afc15a8c5d1992017413841918c86332c0b6825710d2223443888af103a21b449c8cd1175e1f3c66c851b0e7e1b3c36b86090c1e117c340877d08320f7c66991e922ee31b462e813b067d05b66688baf04de333c1e8851b050a0a74143829b0796335c6648c5d25ae334c1b98ccd02da324c0c88c8299a3146c5abcb830eee2e8a453c51f0a3a191c90f4789808615842ab80b5015e056c21f43bf8832107c2108cd328ae33521ccc05b026a022a15bc31b19b509be1df851b21aa320c1378bcd02fe2b1a137d15918ba435464183bf04de332428f851b19960a641cc82b725ae2d5c66985250f1233721ccd0d519960a64641803d077e335caa2886d114e0e641e28cd0a4770a845ad52318f9a1e1a8acd0d519060efc1c485650aae01c40dd81e3150d000628d804f2a9e091420c8cd50282000286ac51b0a424c540cb805321aa334c1df8c6d049e16b42cf8cd9093e0be4235831316f943561df851b032606e41c485650aae14840cb804503ca317414f805319a6191498a8c6d0072096c1e9886f104e411c86a87cf0771435686a8c790a360b94665813b01120004003841d01d233541ef9230877f0d941b38c8319ba4ae466b82a1262a31b429083bf2476334c8ac8c5ca62b012ca9751598f16336495c8cd7083e0be48ac478b8fa61e2a95cc51f20dd49b60ac8c92a477146c2908045032d064628d8521008a0642918c15714a109be137922b871248a62b18565070920d641a8c92a41b010c28e85210186517a41ac51b0a4206460e78190821f21ec41a810e948f10742338a1b0d2a291a901d46326660ba47b651f3a8c63e3a77dd1f305e60bdc1748efaa3e7368c6d782e71b89368e17582f51b45475e17982f71981474682c950d201d47161b394268f17193c3c551b387222d6a293c5770a4d23362c580ad1199468e1ef8af2a2ff1ddc579516597c2136c52047898c921e228acc46b047d40ae3cb902aa2a34da46e65135a9de0d3274bce97226a3c041748ef2a26b0bcc1768f569317262cab7496b866225aa889c41f07c910ee1dd843aa21f00d4a965105806a54ca11fc041047d4356017931493ab172c4ea49858b9e538a0b6c64102d91ec62bf89848e231ec4388406f813201ba838c1ad287941762bc959aa0831604aa850358c7a55321f3c64507cd030617580c085af1ab416b50138af252da389c4590e252dee3208b7a9f9f1d94a9e4e758f6a39d225cc4b9003d10b62d6842c8d73034435c4fbfa226007a4dac9b5003d164e2f0859287ab05bca4740db87aa036a7a2c4d523893bb63d994769dd70afc9b54ee78bae513a771c5e728693b7e270917e9daf171491d4ed58af6528a33ac57d21f5025604a86749ceb1e5ca4149198f3a2462734c5d127d938be028818e87cf01041f34e07858607641624df782ee4fea6e7c4df2a3525362e6894d0b32165ca379266929b173406f84732346235c2cd894d0f8536260f5944a9b070a041c24d8183524b3c0884d77808647e26bac7b523a134f68329040847f191490c823e9a6318fc7ef4d25874e1ad2688c2f505ee362a684cbc117a6138451a4b85ab4e34245c28e749a130a441478d3c971f175ca654b8585323a3a55dcb851576547414782951e112e165c78b8505320a847a24b8f9dd63b9c1538eec95770a1c1468b8e843317ac2dc8565043129ae2ae94da944b3ed4738835b1f8d27ae6b18d2106b6356a4f1cd831b120d746c049d589924e2a4e4cee30e631cc439a87391db91cc675887311d5d27061af9228936f0f4475344bf8e5606a409584bf043e15ac8ac49b38e661f6a4c8c197005606ac49f4627873a06b42c28d248123189c30c8090930b133c8d9496b81ba051a4b3c18f0a7d00661eb80190052063c9e5853c921f08f449448e58bb247ca450c071028921ce1d08d2481234d249bc80908eff07ac108471f811a3ac237ad52729d11a7605490128be3235c4a694028b6f242c41f814486ff569493f42698c761b443b7905c833319f48824025829e436200fc01f004a426c4c1409187ae0f6c28285d3093100964b982690122) (ReplayFast.packedGroup 6 0xe1212bc2c315762d3a0b6c6ad015f193c3e586f680ab197c31a82a720c101261539312800300046578049057a00046578049008e332c2d6851b0b3e335c02a8cd302da31b40c88cdd04ae183c15c8c83276e149466c849f08d62dac5df8293015d095e12b8001195e335c6678ccb054e05b4636805519a616b42cf865319b2127c17b846b16da09845ca4257800232bc024804704d60abc91441918a3e146c92a4189808e0ae4a95416d800232bc02480470616497466e805519a6146c13293150572320c667852506f501560008caf0cb205b428d8001195e415c0248435239616b42cf849d061a4502024cccb000232bc2d6851b0b3e317402a81b90092335c0c882a903120c346368cd902761cfc12b8cd32396415c24e84ff0a02295212bc46b220901260008caf0092333c62e8ccb0b5a146c2cf864d25720aec66e826520a2261c9e38c6d061a334c24f8c8319b211ac2928b6b177e0a44057c36319920dcc6664055800232bc0248ccf18ba332c2d6851b0b3e015432692b9057602bc66e826520a2261c9e3802d18da0b941868cd3093e320c09d8cd908d614945498d37177e23240be883101dd01560008caf18ba332c66b82a9031231b409d819105ca0c3466c86330e7e0154669841f2a1e11ac83a89251236180c3404055800232bc2d6851b0a42167c8e5905700aa12740ca84ff0a02320c4fc8a33030229420c8ccd7031200046578c5d0ac2155c8a08cd3088a107c12b878b278633740c88c8284af334c6368ccb0b5a167c66c849f05ee2e2a0c8cc5d000232bc0248ccf2282334c20f8ccb0552146c292900916ce22fc15682568313332c62e82a9000232bc0248ccf009a0c2c1df826524a64c54824925d22820ab466c8c830c6233746698cc90e7e402433294c70d01012662e8001195e15942ab8389007a320c0f181bb0312335c0c88c6d009a0c2c02483bf24ba2a041b48cdc8323062466b8c5d000232bc1c4803d190606ec2ab856503c6332c28d8561027606448e590572282111c18684ff0a02336439f89f88323332c62e813b0312335c0008caf071200f464181bb0aae15940f182a50ac2334c2229105083e11ac5408cd906d21e2c66e418998ba00046578389007a320c0dd85570aca078c66582a5031248ac1588c6d000232bc2d6859f20a2261c1868cd3093e33642358a6c8313000465781878c9a05b6026830b2091057e0a993b2815f0aeca8f40498a3615842ab8445088e121c8e5403d8a361484a53400988d63062000c001068a320a000cc9304de333c00081d9009231e40048cdd007a09dc66b816d049e332c057829d0086056449c886710324bfc66482b3265901260048cdd007a09dc66b8639000205b41378ccf049e15842ab806302be012464981d919960a7449c8871115e02bc021920d0f12467c124841925563324981869b030e336c39785ff24e50126000800919ba00f428d804923ca106413b8cd70c72332c14e893910e206244578cc926060ada0afc14d015f1e2c1894009800200240578153192502be004816d05ca00f413b8cd70c720dac12e886f20ea00040578cd316f6106c66a815f192502be000816d0b6216b428e852100920624664824900ce03d48a9400982da0b9401e827719ae18e41b5825d0012334c0578cc9031309dc66b8665051a00040248871115e219c40c816d049e146c665930118f206241ff8419086a061c3a18cd48313186c328920d062502be000804904de333c1598067032202ba0c3c639051a1994340400982da0b9401e827719ae18e41b5825d10de41d4436884310ce2064000826f199e146c2928d3716f6294420c8189050a0acc6648665260231e41fc919f008631b406f8187001242721fcc26f199e00041598277049e381c649418988be146c0c48a5084ef00040b682e504de333c28d82bf25ae334c020864504ee0d1464192b919ba1494528836b04ba21bc83a88451a6e2dec22f8419031302dcaa381b90312037c9388c6c868b0004022883484ef000413b851b25ae334c649824f04de333c0b680010c1e320c636812f00820b940af815319aa0c4c63c84670f1602ec66e80e9105a34da13bd26d0001023e43790751a6d00ce0ad83128003332c62e803302da0b9414d893910d222341fc8cd50282000466d873b067d000662e83f919aa00cc14d893910e222bc43788270002335c31c874308421a041cc866518f20c6c664400198ba0fe466a814100660a6c49c886f104e146c3348001114e092400b8cc900ba022c20c841d2a9e334a000cc5d07f233540a08033053624e4434888d10de209c83a827702da0b94127851b0ac2155c66c8313206a1d0466983450c96013c00083c307fe023c0dc80f9047a324a1fccc5d00660a6c49c886710321ce420c877d19ae0fe43998c7900b609c43428cc88e67317439c877d19ae0fe43a9841904ee12bc399851487f3317439c877d19ae1064019829b1272219c40c826f199e336ca408cc9056a19bc1fc90550e6a336239ccc5d00660a6c49c886f104e05b41378ccf049e0e6463c8a2718da0c4c09d808b00ba332439c8cd70c8e1d6415a866f0d31289e62e829b006624e44378827073231e4433881904ee09bc6678151144e335c34d8cd120aa417e3a99272a0ab335c62e8033053624e4433881904de333c66d94811992))) (q (q (ReplayFast.packedGroup 6 0x8cc3fc8cc90ece0c1c27c82db182e1b14a1685d10ff61c6425c83f71735164e38487a10b961b14226854f11a625143de42db85b61fe42c995971691164e11987f9060e1304a168c130ba21fec62784f9186a1fd462a8cc9184a41a446f88bd154a06645bb839b0e32160428d85e50b2619e43b383b1059613ac820900d0d9246ca2c9c2330ff21fd462a830709f230d4a168c13154a15fc6648c250ff6313c0cf85930f261e44260906911be22f40cc88db125a1134384840513d227941e1812f0d7e24d20ccc57f010e066216dc2330ff217443fd8c4f0fea31546648c25060e13e461a942d182641a446e86b70c361c6425c85811b022d241ce92e3035a28aca818b0502ee474449f81eb04122ebc16d803287ef174428d85e507ee423464983ad07561ae42dc43f78c3617442f293311cd241ec9df83f7192641ac90283ab0d7242ba8d9d08d031e48246498173075a079c51b4767860e13e42e88581285a146c2f28639a0b24a7c31c9331269618943b38a36a3574a7c8e8939b295d467e43983a11b9a069c0c689908c37186c3168a328e3316049d19475146509c62e990d0800f0ce419986a90c761b4448f8819209e4c6c003827088231c6420843f987f2466a021c1690086059a6dec04706252e2e7248f9106c63dfa176cb8b1eda36f41768f24a3372a1c8d98bb88bcf007c2f39226a323454c95651579d463a241738eb49037146c80a881a9a7f34fc6e882f5238934fe1ac835d1a7d3d661b58f86996f31fc65b83631989320665c8c8106c6331a6e8cda71dfe0bdc78c4dcd845a0e848ea4db5a5664ac2683ce9716ce0d641ae8f5884cf341c6da8dcd1ba2455c13351819bda0d8c6ec51778022006c082515b883e21c28accdef063d12de1ec83db096e007a82bc3d907b6007c27d91b88b8b031c82b45278b8a149a6f7c721003e1c6a100c1eb033e37bc10051579a0e36d414b8dd0a2a7008400a810497672ecc711511f86d23a22887c51b2b0d442e1328f57a086011c0b04cd99eae336273fd00b1cfd441682a80c71a2143567bf8f0f05ea3eaa780c08d1d89336666c8f00a13b012c0268e249d7316148054d0d9a1a3ae2833d043292e1a9a238c4d907be11c2830c20501aa344282ac08d1d424154758505780860412750c08d1d4141561738e869a2341546888e8705e6367a82ace79294a36426dccefb1b71402e2ec91411e86428a7cac5d90a7d3e3617b8f549c6f38dc71c8f6f06c63d8a71bce371c8a0d6c7b34e3786d20d7471b4f7186ba371a7b0ce3505ee35f26e3cf611b8e0bdc7be4d7f9afe0ba41788e509aff35fc1758d869ebf4f4c8b54f03a40647ca777cf43201d36e66498da59b4a0be47774da59b4a0bbc6dc4eb99d723c0a7abd33b1ead3d666d882e91df93d5e77982eb1e492ece66b82eb1c59072617a81c927522eca794c2f51bb20d646f04f239e463ca4724835f1efd3ca61b283591c8d3c8e78092df1c453c2e010801501f93bd606e8a5a9d733e541778f589c0f004c95a4df1818e002a6f2c35d196d36fe0e78dab808a063a66fc2f719bd366e17b8f249a930dac72482e71c7134366868f2905ce3dc2686c2eb24f5195e32b922099f70ac48284cdd84f256fa66dc2ef1ca1336699c8f5699af390c71a82f51c4133563c3830720d64814a29942d09f24e8c7f88cd38e5a272251bc685241249923cccbaf066228da34cc3d31d610a3634c882f05191c9e1d5906c852b1c9c146c79921110a261448d491d1d0a261468ec305123a12146c28d052a39f2489ce831d820d6475c46f381be365a353c22d013e07722a4c6f30bb6535214fc549053e0a9478445499f1a0a6c79144638c76244a15bc3bb22b61e443c985490f4217842e781eb10ee24ac15b958310ba231c47989850d4e18ec17b846312250ade0f582b6924b16942d1892499a308b40539531058219341644ccf89c21b1441648cf88a6233a666c5c32896442cace4ccb8f4647643e145b78b6e4892664c23328a532be3d983ae99273bec7858f5f05da374a641d29f208531e606f885711b246449334c6d866a0ccc52a4c5d82e2065a5dfcbbf18ba3bd41788daa98bb0be41778dbe977f379479482ed1ee12e2e6de82f105f23bca5bdc0c900152d9e5b38b7b1f0e0d647864b7b86ce0d7477f4b6b9b920d746ea4b679f223c041b08f7e952717649e74a81836a477a536c5cf22ad28ce9a590a920f5289e0c290ff13f3402c92849478afe22f442591ab084904e64a38139028234324a3cd27026e37c249ccead1a5604ec6cd492586e60eba438c29710e1229e2ed849c90e300bc129486d811a367c75082ed1d0d219e2ea935e908b0bac09a80c11087419c19f48358b8654dc0ff482d8b32166c88f84728f572d143a68aa08f3f495c2ba8579153d1e263628ba88efb4a240c945b38b66168c96c47598b024a2239cc24904960c7a399c01123351a6e0be838f24891a1600991808c734e249e0460f835a180e13f83868a3b00341c34447848e196482b91370c5d10d61cd869288430e6ca1f43ff8c96192480743f987160e3453743bf8b0242021bdc58521010d164a390b6861b173c3cf85a30d6e231c10187ab0f810b0e05382ca856f0eec99e915a85671cd44c24293991233f42928cfa84ef18f439a86a508d61b42137c29325fd09762b18565062e) (ReplayFast.packedGroup 6 0x1e845e6890d10b20ec44a8827b174508ae46987fb07662bcc61e88d304562cf44698c4304622a743fa823314a208c42e781eb078631145e687a1121a237c34d884f14ea2dc481982d904f23d7a4e6c10922d525ee13d941b0f8925e69718a2b02ee01c40ff8f8b02950b461ce93ff05a1237e2e7827b219a512a469c45f115b0cac61d421da4f2477410e48238b864922308c0dd065a516a231c1770d390f2e09d8ea686570cac57943c18e1a118a195c3c1115a237c59e89cd25c21a84528897b21b204242e185ed0656434c1e585f5121620fc45d81ad0372184419c90b702920e24038897904f24df4372d095280a0d4c0cb8051104518463088c2a87971b945f6432ba1b2042435085ed06564d8c402432b8b860ed41e5832b11a527369ba8b3d0bda2fe440092e10d42294486c8109097256742698c2c850709e49be9095014e0d4c14194c52809044e079845703fa044ca5e49cb86624b0a308c9cb139a2f2c6208611187d25ee27484d318551b965fb8bfb2a7617d236dc6db0dc9208e05082c08c23134c8cb88ff2a4e1c34385890b107e240446386b711b61e842e194d30f861dc43ba84630c22512c06e88230b3207fc88692c322f6129c0c183292a7d237e45683c118322fe42f688df21a631146a18c4291bf2fe446f940921924d8c39589798b862f346168b71187a555426891ed1171237e5fc897b076a25e41cf9361212a09e49be88df0ad61e741a98a51014e5014811819700a644b24bdcbf9035a082c2f6897b04760ed44bc839f212a4df40f081e506a602840cb497b876a25e41cf827926fa029c16094a100a250124bcc5c307962f345b8838b188a2dc421d93d0928f03e43788312926b0b6437680f928564bd2456c3c1183222b49aa8b3c915b22b452883b3076207ac2e18c431746362442786b720662404a80919729ea151c2698c0b28fe0832456c3b3073a06b42f6822d12b20ec445687fd0842419c34f951716e122b61ce822d076225641d9850709e222b43c38bcd18862e8c6058c2d0f4215ec26591351d5a3b6c76082f706d247fa46fc1eb0b8630f45d184e925f1234e06e92c2915b1fcc62247bd89fe4f723d5cc65129d0f061e08af28c7340dc85f43c18c722a742f683c121ca17b486987aa878318e42f690e50bda18e411c8a9d03261ef45fc88090fae0f045e648098bda20123ded0c90f572fe43b3cc452b322cf21e0c1171206212c48086b70afa170c0be838d1c2e07fc0e086e321f6080c1e0802f033a06844bd897903de22b235fc9012a0118e654e86391252089c528811712021adc5e6817d03fe03741d88ba28c732a741d98bcd022e170c31c89010d6e07ac4868c428c732cfcab88ffc8be303cc539459389d21f1225cc3b51745109e38492e482f703740ff411da16e22dc41d88b510960ce4041811d217606f40a589470cf606740d0817b10110fde19c90e286f33fdc15b42d1844a162451582d1008a4b8a16dc19f07761e84a8287710eea0e3445888b3116a23a433b90330fc2231c42585450f2607c40f994df29c642c487d86a500b600c440b42c38be2275212bd3f9238e401208ec083084e0f32032c233285a16042e88cc90c7246ac119942d0ba21fec31c8cc90ff21604032900d202a058408e85d107a2095c38c941084af1a7c37d83151b722d3c813829f1a9e357c14c8d38823b17442c0806504664054a1687fb0c721a7c66487f907a20ec437d8257233236e2032c233285a33249df8379023a174418384f90ff2146c2f2806520d60b0a032c233060e13e43fa85d10ff618541bc864f285a33249df811d00ca130416d43798b0217446648233285a28cca3a8615201e41ec02987fb023a019418384f909821fd416dc7f90a36179451b83b105b642341d68db885b72df45c08b87175e164c5bf42c3a3f628da08ec2c3073a08cca1685810ba233248d587fb0ff210f4032811d2a2e2d6208eccc900ca2f0411987f90fea0c1c27c806517ae13045ea8593178d01963fd87f506f2314408e839d023a01940c686a680cb08cca1685810ba2332408e87fb06f20c1c26084f91862304420282db0f4212e43fc861b058646ac21e8b7515763084226851b0bca4efc0c58991250a28ac032827f0f1e46dc38082e106450b0e119942d0ff233242e887fb087a186c25c858110e60e8405381a705860fdca32919f20b203c491e411d846617443fd8379285a1fe4664843d0b022a8408e8389071e2dd41fb93bf031e05cc84a411d86f208cc3fd942d18222a842bf82db15fe04743d543f7a53e46d208ec233285a16042e88cc90ff2186c25c811c86f30fdc66482db0fea309c36282330fea0c1c27c8c371992309c226942d182a10143fc85d10ff610f438c84c10b02146c2f2863916f246ac33e89351e721c047d0828705323d4c1bc93aa8c7308cca1687f9199217443fd843d060e13e42c0851b0bca4d9431c8434887b17442c0920707fe28ca1fbc2db046650b43fc8cc90ba21fec38c830709f216041fb86bf1812305c362839d25c628aca8191d1087a2dbc33e93ac8d7f08cc18384c105b6164c664942d0b0217443fd83f7073a4b8c515950323a210f4a8b8b6c87ef0fdc6648233060e130416d85930ff21fec3fa884d166650b46038a970afe17442c08ae30e9a0e241c78cd516da4a2c84a43f78762)) (q (ReplayFast.packedGroup 6 0x7fa203c4df01be2142100c4d3199903ee07d82010a461fc43f68aa1154a101c53381eb03262a1c3c38b3f030a1ddc42c8e1f12a217fc3df8e710e82394a203c0fb04021fb455287f11542148cad889fb03262a1c3c38339030a1ddc72940fb8f36080429187f128121fb438087871aea03ec5d182950e561c8c2034ba38af22f545a481eb17433d446b890fe880f007c0bf8579078617249a98997133226545e98b1f178e3fa40f5819f167e213c42984072ac2212c5e08a3521f606fc089838907f201c4911827904c60b0207dc52304021fb43f8817f2b6224a42fd85ff07861e6c0da948d07721ecc0fc85e721b21e1c6ba94090326510418d812311da0e8c07d87e5190e322c684959320512e760728b3296ff0ce46368b7496fb148c3dc877727192d56276913284034dd42918a9d032608044324b5396862c7c2f9838d21c5219654f8a6726b22a1a100c3c3100e08e40bf8e111c2e0f141da895d10ca386c19782f704022d12432cb1714f6067c4324b3f8b9243fc1018b0b82fe2a1a54ec3c321c923b63cd88ec92bb1f3c40347a78f4e1fa2478c1f9075d21965d3924714f508ce5858a1716a62d5426482328ee711f424585b88edf1cac00f8d6886db06143bb836c8e8b43343df4661830a48e21a8c3512435101e4aa844d098e1b142ef8519109e215442c88db11ae24c44a884a508da1d1c3a286c30f86150c2038637066a19843b791788cc71dcc3e046618d06198433188f08ef71ee425cc3b509d5045611584b90fe2045425c822b0e5e1dec54e89d3139e2cf4622819f07764844432895d056e27463fb8c428ef712e411587f70ef51e7e1c6880c8ef712e4ad88a5113a22a7408a822b1252436459f82e505b2064c5e6878702fa564c6ba879f06662dc413c91590c621a4437382610ef60c4c1628b5988be4a8a59fc00d07711dee3978c190a061bb471f8e6f04871aa481e82428ecf17fc3af43eb87d650c20d0c1a1102d12e625c800d21c912e600684b917f22a743b38c3a897308ac00690c921a508ae61e822b0ef6003425c8b1b86922cf225ccbf9167e31141dd8b1b14a20ce410984b918592c6e2c4822f2aca2dc419a892b1886175488086011816130427c867d185a4ed458d4b3f97f22cfc528936316e250245e687010e5655544668c2c967f4d8c5b883350fda310c9748c190d8a50244688bcd0e0230b4aaa84c717391dee1158c3b0b8600345fc832b09ba17d4485883f1176240435b88ff167e2d643508a510ef63fba5accc45001a2fe461d832b167a07ac3f0854d28a21c04084939717452cfe9b18b712aaa2f3225cc1eb1ada0f249ab87011166042435b84bb097129d61dd945a8dcb029c9b0839f04f215743724a73a34e1e9e3d3880691fb5554466d56111611ca622994c10e4a1ca4a06862f0dde23f242dd361119a1e5c34644638712118a2a7c85b03fd08ae1158c3c8973499c60c422b953a12e408a822b0a9e2f341c68a728a9f045411584b90fda311459e819f0776153ca424a73ab62294419c90d902121ee497083b509d6512406e88b3116e1adc41d81ff028e05f426a8bc491a75154a2448ad9c221e7e2ff8e4c897330f454e800d022a22b43cf822b187612e4528823d067224a459e819f127a2f3225cc11712021adc84d8b3d03d6514425c48d189f21cac9ae856b211120863a3892d125e236c4639109095108ae00683030455153e1c68bcc845704541158c4514a200344038c43187a2a7419c8821167a24a42ff81930a9e2f32410d4090e0207ac3958c2d09aa4f14469454f82fa564c726411d89ce047207dc6f12812436418c879b036a5234395801f04f20e1c1a991dd04c203ec189422b822a003440395b1167a310c61e8a9d03d62f341c6890d109e1adc81988b322d65124aaa81091746510c5b84199aaf609d208ac00d17f102ce0cc808710422342006caf3022a4d5459e80b31832045400681eb045607ac4ac83b11816135c96889010d6e51445d1400d801a1fec61d400d801a1fe461d42558d922eba006c2550a9e1ff40598c19022a46c49718589145601140cb835303f654bc0d685e5073a0df40068a7314a2007413c83b126321bec20c85bb14ea3a7a539c39d25c61e1c6ba93ff12b2559449b869f07621beca4b865b20323a54317454f84aa045411887fc84ab1fd461d4227873a10aa08acaf3044e1fec08a884d044d08ce06f85cd089a52b481c411587662a746218c3d022a2944059894d1831045659e8227016629cc59f8233188a30f42a78c2d09f204848b6804302ce0ec4082917704aa045405a856d0ad64dfa2a7c2331832131c2a78c0d0a160ec437d85bb14ea3b622a7c709098e07ac3d0854f11a7213c4694b3f8fea089a53acba10d9230fa539c2270fea08cc0598c19188a29cc61684f9187a306426c8c430d8a416c76c4a73987a425c6214227844e2bca4f4c0df1b9d089e1d9822693ab039441a494d8d8a13844a64227953a02cc4ea8c191252089c5288c3b13d22f3c0be8a2c93d324a41138a512a2624041e1869b076229d24eaca9d188630ec59e811712021adc0f588d3921a2f3234dc8c70d6e5652115ca7914a102ce05988d3109a2cf2059c3b311a608ac891869b25d21624971839d145601140cb801d06a64254059469b95e6234c3fd87f503d6310c61e8c45153a) (q (ReplayFast.packedGroup 6 0x2de413c83850ad621644a88855107616244f789f1288e315421384c109aa139c61b87291829109e05f805f12d6483c084901d186d102602f80db169607ac5eb90ff0d6e22cc427903302c62a9c05f92e9045e55946138b79144e555460a8c510a1602a43fb816904d3315408493530a8e0832100c7210f19058e02f816317ad036e05f834904d2017c4f680bf154e15e49a98c550402296c06d87f718a1036e1c68579030a172419c90b7101a24f4459808300e6067435b868703fe404c82e877901b5101e2ef91ea84d3017c5eb4201ab6202fe620852318ca3f9c480890b0d6e22ec10080bf04d20614330935916920ed458b88510dca53cc58742699fce23fc2ba85c907862c7c1dd8d43141a15348fe8bd50e0204248a293970ce22d6a05fcfe712021adc2ba85c90a460f0c4328239032605fcacc81ff017e2d4c1da87cf162e0bdc70d420198ca310454e81a90d4243640848fe712021a1c35b88ff11b615d42e492e10402061433090ff112e07fc294859903da1de41ee8269076a279452c8c3509a64b9c253840901b509a606a8269080e037456f8a4d25ce109c52490ed14a9101e5148b9b145a4b9c2138b95171a43b45d44269975e037452c42019fce240446386b711fe172451a899513322f1c10084d305ca0ed4a938bd50e161c3438487a10f821f0c2038268840328d45e382011705321e51a8bd3178e302c5c14c65988231945a183bb17a207ac87f884f206648442a9821102120614a5587e107161c048a28b7298cb2f440c2805f0786426c86c92e114a604246178c65174e31b61da880098cb0cb406e8c0b03fe311c42a86b7107622cc0a38143079a133c03883890716303c8258b729883017c6268bd718824d645a54c4180be31345eb866118aa06141da8bb11fce017c48086b703fe037484d8a5a92970e941c0436f814e50121b6cdef07b648dc00f423f8b9206149a987770aee23ac4a7894b10ae23bc44e81ff0a5a0db41b780dd01be0e2c11f444f8aee47021e0c4cf080a45ecad193f9089e0f0261fc673292930b63b693f298571e84a8449f993f207fa606c47d020518460f583bb0c21302e26a8c0a824b1eb42ed812904ea00ac0928ee2981725ac3849527106d024e0d5809303c92e861dd959e85671e84427885905652dfe1dd81852b3d184630884ea8f1b13b43c6498d8ac240724aac553116222cc68786b7124343bc3ed47498b921d223efc17b09d51d26490914f20251c1e1c880812b2119ce0c287068cc704ac8c1452ba3ba460a159cd0f12a20acc3ef43118b921ddca83923282c707ac2bc8ba081f7493c295407b87860ee202fc05f0fe2017c3f6807b062207ac87f86b71166213c0b180fb2812152638093630e56152452a8b7516fe53c22a4d555143e55845b743118a461e1c03d818502c603ec02f83490b121ecc4bf957313062d245a28a1114da4d4c19c88b3125e15dcaaa83cd165e2c3c1c480ad035a1e6ca048d7521ea44841c287010bfe381c1ea867322aa065c9568b3300a6126c1f686e105ad01ee02f87f100be1fb40b18a3517a60ce407d805f06922c7c0f58999132a16242e48bd5035a50249b1872b0e022d6c5e3807b021a1354ab08203116220dc6fb416382c603ec02f8349062207acab290ff10b2254435b88b310a622640c2852301f6017c11787ed0f0e4ba43f885c9097e289c2a49385189e30443df852d0a16504a2a4d55516ee1ddc36144bf984255545b643118a4603ec02f822f0fda1e1c97487f1078655cc5a48b4516664d4c36283b90aee3b9459783110152118e285816a82c7017c0b188d1178d058e07d805f0fe22f4c11787ed17aa4ba45e086c5078616242f485c9098e5024ab2870116b6255419a8bbb104202a4285810921e2058c65187c91db1017e60590c9097e198c0c2805f0786118c11d8c0b01f617249ac8fe7168a284448084e92a1628b435b883522be0e2c599885101aa0f745878b1721ea1522331c05f163e2f442318a350f6617243cd94090e56470c5e344639816432423184bf00be03ec29193591fce2d1448588bb2aaa1b94587446380be2c7c25f8c0b0f6603ec8648bd31fce240448589050d6e22ec49881ad26c6469c5ad87010e560cd45e384d10e9219f45dd911b08c60f3225fc05f181603ec5e88b4303d643fc35b88b326c61fac5b99555188d017e606818501f6302c2e48663185630b42ba8fe7112a23fc480890b0ef2236c35b8687107e43fc0ff852903d216640f681a9234a03743f584bf076a2ea45e58b9b131a13a40a492e7094e017c06d4c2d9856198c6068185181630b407d4c3d81be56347f74c2d87861fac25f8c47185e13543f58c4706fe0ed40848ba701ba56344b54c2b8cc6303407d81a91816294c7f3890b11761fac1da8a5514525554a24922d143d30362e480fb18162f440d486a10fd628d45e9924909d2240435b8ccd076a2e0a605c7b32ab5101e7f38901118e23542e48407145a56242cd95808e0f1ddc53646638d4203ea0d1c777189502fe58f8b430cc22d2203dc84f0bc6146442c89511996215441d9033021a558490d84d5255205248e48707034a068c0a380bf00f6198a451c67d11451bc6084877e885319f421446e18de21b825fdc69b11652f2e197833914512f1627384d5165e530c59d4ba3a6e62dd2428d11b257a) (ReplayFast.packedGroup 6 0x4404495827e987b35d45d1c91916ff40640f3862e94671a14911900d00a247da159c5cf03d621dcab482b32971289e6ee827504e128861ae8ea4941b22c445988db0d6e41fa495c22f27b50ace1dd82b312550ff69a584f90a16141451983fd2296184c30a8cd293f33a9475a83611cf127b61dd895493cf07acab394aa93cb0eeca8a838d02fa163c1f549b3871a4cbc48649998b8654a447f8901299a1adc46394730f8126566f78a2092ab067c1c68676926f130c8bd44758d9a0394a3892630b3211d2492c18d171d0b7613a802b05ba32ba473cd1d1da9232e1c6876f8afe1d3235fc76f21110d3e88d834f0d6e151c35f48ad8b9e07acab48877056e0da48524897833e24ca43ac51b10e90c363d084ab2a4e2374423830d0382154c8db4865aa262034516890107ba05dc463955d0a791e360fc878c90b7544c5168a79101a24040bb859b07ba231ca3687c0901b037c7f295128fbf422c3b7478d96c6477a3bcd01922e51c1e0c5818d23b90c3628d859908960c342dc46ef81be333c9b645df8ee2205a2d2c5a503d243ca294d48707d723a41e385530a8a43aa1bcc6b711aa231c12143118d3622cca2442c7889a131ca7d42438d861db436287c3224e43bc1ee8d6484230c9c34d9494841f0fbc29e40db8492092c18e40bf8d621bda003c0db000e0eec0f5820f017e1724121831121fe184442790330fc2526c1084243817e083c2e480db000e26544cc80a117aa06261da861081430eecac1892b02660ce41bc877e800f001c1da80bf03120d2458f8185041e001c02f87b90a4613ac3ef80dd10aa1adc41d893111660f341c4838b161e09e49b090950f3a1e5c1a980a10fee2d12050c1ad0b1202848909405165e01c4273814a814325fc4c18589255a065c02880a100a60b1c0f286791dbe2ccc37785ff0935062600383b50bbe02fc107800700be1ee406d84eb0fbe215435b883b11660f3411f81890fee2f4c1c68aa0847f2c7c1c68a6683131cbc06e812f25c2436408481471816321cac98a9a80bf1ee419684b8800f083c06d80bf000e017c1a48b1f169208fc61f834707120e2c84a8b0e80bf001c10780bf0a46064c2ef805f17aa2a94ac988ac80bf036c29485df0a46064c0038787041e02fc02f83c30f424b846ba807b05b21ffc72988ad0eee265c5438bc70e0e13242678b5b03122eec13c86ed0d2a0fac8ac40078a461e1c10780db017e172419c833300f60b640038bd51692279c6278b7706922a949708d7521b209e4ac98c3502124e4c8ac87010dce0984348865b2a4e0f74473905c800f083c19980db017e001c1a48b1f161e08fc1a3839f2129001e06d87a1041e01ec19985230f0e02fc02f85c90786177c294892925c2436408481270ffe001c0c480df13f207fc427885911b62544a7187c10d7a1ddc5ad8bc71776113426493df0e0212a20c4cbc123e22a5a003c5df0a46064c16c820f065a0ce406d80bf0786117c376850303120fe41e282791cce38ec73280071c6506262ef852303261e8416c85c904860e8c13c93930e0206240ff884f10a62164687884b12a21f6c3e085530eee42d45434189825e035409d813f0626062400242439cc238e4731863b0485083e06d80bf041e28d43bc8349142207ac1dd90ff109e1adc81987e11166084438083c702120e2c8a28a1e8ef3083c51a80db030a02fc2e489fb0af202e49a98a1114b243641da812b145229342a687f714a915361c6832f28921c244aa893c841f153406d8779077607ac05f822f25d216242e4878d0baa1fdc8808601098213e44068b7f21fe213c35b90331166083c1e3819b07120e2c0f280a7076a2e8a406cbc117a62eec5e3857707be4ed438484051292232c6b6873f08451e3606d8779077607ac3c680db017e0c4487f86b72aca22cc87e8b768f1b036c3bc83bb017e08bc974852317822f54ab48389035a431449b8ecb17751de605f822f25d2162406d87790baa1fdc880860109f20d2458f8b33168a2cbc59d81850e12555a3bcc0bf045e162406d805f078656c458f8b490f424d4c33982690a8a15dc4ab850f077206b459787db0c020b648628701124a0c7a2efc1851615153606d83c30a9a07ac1dd8b3f109e1adc81987e11166084438083c7021245141fc454d817e177c3fb854c8bbf153405f85230326036cad88b1f14ce2d140c285790bbe19c61da8b168bbf0e341979449127a22b445888b30f9e154c68786b71ca243bc4d9454d81b602fcad88529963e2d2453384278f4247c2204c01f250909a63dc816387861ffa06dc05f01b62d2c0f580bf17ae43fc42790330812296c0b18c51084e309c3b18a27186e305439087f704d24382213c1eb21fe21644a888531132213c81981850b92174c3fb8c5526a61ddc2a387bf0a5a486c35e83dd1ff630da0b1c05f01b62d2c2048a5b03d62f5c87f86b7116606140b18aa713de27c405f955516f2109c6138763144e30f461b8c15021213cc42d87252001109e02f80db16962f5c0f590ff0d6e22cc2048a5b216e0e240b18aa7035a55545bc8279070a1e7484a835510a622644279033030a27bc4f880bf0b92174c2138bb105b21b8418e831f02121c0410695610a8e30dc294845309da464a213c0bf0ba6017c06d8b4b03d62f5c87f86b71166102452d90b70712058c55381ad2aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e6c4c7812488b318640d6837507860d3c097823b0c56168c2ec937b08160f943c0898312fe2cec0928b3308b2544a092c72109de07ec092412988160f941ba83c3069e04bc11d878126ea18640d6862b169627c44f78c3703d61c8453c8c270bae13bc094937b04e9102e1f285c306ea0f0c1a7812f04761e049ba86190c56161426985f50816168c47c8459876a2c5c48588bb12021adc097885128724dc2208d3751001102e2e184d30bea23fc5a5920f295a2ec46138999076a31521f2c37507860d3c097823b0f024dd430c862b0b0a1cbc4ed89d7189a2f445a183bb115a327c62583b50fa21f1c5d38e5501ba365a1a7c3750c3206b431585850f020f942e1840b069e129c26285a30bb239d4208843b0776161431e44118bb2260c4bf8b3b024213ec8b4872108b2104431786d907fe1d7a262c3e508160d3c25385c306ea18640d6862b0b0a1e042788113003e2cec4e28638869f0dd430c862b0b0a28446a183bb14b20d3c3e881770f9a4212253c4a708160f942e183750c3206b431585850b461764262843b077618f61a783c702ee0e2434e95ac898b176459986710b8613142fa890111aa039490b89d48b47168c3c044a78f02102c1ba86190c5616142d183b50dd2402c253824b12fe263c1dd8d0c894f1e0430c862b06ea0f9420585a30226128c00f85c3035a1614253863988760eec1a783c702ee0e24a68930a894f45f4251801f0b862cbc4a092d5099623fc48088db0d6e18f408484a70b32112c31c463d9cea044c2c2863d29a22e3c54990c30056265420a94be8c7b05dc0c588352186035492145a3a6ea12061e1880088170f943c0937506ea1864315858516962f5c52d8481184e168c61b812109f6102c8b48721182a16848a2939709ae320c5bc89531761168e3c093750c3218ac1ba8b4b0902309c0f585c3078613142fa89010d6e51446368bb0890307ac9ba89ef13e2170c2c2850709e2044c8be8c37182a4b5448086b7223608140bb80d529a22e3c86194e087cb1e049ba83750e5e276c4eb8c4d17a2294c5a188ad18960ed43c086190c564dd4626837516860eec5e889d713b61cbc4568c4b07ca30742e681eb0b0a402c5d380e528b60c9c5b9839f26210f9673a85d913b227740d68585076a1ba48058ba71a1a0e9417189190c5e1e0c1f9860a86eb0dd42e1893721b2042430c862b0b0a198c24087390b460f9460b84df10ca567461a83b517350f9686c8109126e0dd430c86630c56170c2408739003e07e438394d1150200b40dc800709a617d447f89011216236c46a883f1016037c6e7844d27f24d3cac4814508e60ccc31e83e525d654fa405c6190c560dd42e1848109a624dc86c81090bea23fca938701121620fc45d959d0cc61ce42d1801f0e0e06b42c28b9527264fec13c833316d91ce64e285c309a617d447f95270e021ce22d1c663003e43640fc85850e0e53445c78a808903198c00f90d902121a840fc85eb035a161428d8963149a1c1ca688a81171e292c26285f511fe236c8a6934f080629242b883f10146015c3cb853d088a1764a9e43758c321a8452989d913ba436408481f90c5616143318707185e53445408b8f183a13241ba8c4b0bb20ed402b8ba7181e0cb424043758c32198c61786a114a6436431589dd13b21c1c2c281f929a22a045c78c1d099224dc08485eb035a1e8489e82c30d7a2e9c16c893d0b460ebc4b481e3280a0dd45b9880b0666380a4b4d2a31b7924f680a929f062524de3c086190c5624dc2e1893d21b204240fc81ad0b0a4dd433189f113de30dc38384d329a217d454088ff12162e3c46d88bb107e309c9fd934f066630548908b78927b1a849ba8a5a926f1e049ba8c4c9267115c13983e909fe062c0fb489797f64dc2371c44d126d18ae30c800718760cac2e1862b14a2137c06f81ad14f228b4a8981eb02ee24044858b3d0d6e20fc86c910d021201c4961833316e20e7c9be94048c57001c5e68c3b0b8618643c086a1167a4dd4622843b07760f1c1c586e516e1186600383c3022a24f454e82390c322a7c5338aa70b86350c21d83bb12d22a1c1e3834f07120fe41b283b526fa39fa30cc3c3153a08e43c086190c56170c2be9599022e2d4c11f8b1f11fe24040be893311b61adc371855103fe080c038813b01aa1664508948919fe2cea315c619153a2f444f28b428c332a7449e8c4d112e2d2a1b6c6190c560db24b4caa5213e2d224a0cb3b080a2cba49ed3750f01239e2cc890c9017100c202880b181d1e063c083c310091e06003822b283a239c258c5d90f6616142588a93210a14e43c083d7035a5362258c5d90bd2161428d818d035a1e6ca048e75291a1afc39585370f06183c258860b074e006c1f987e491cf0f0c4738804912f225c5eb48e7927a0f0c003822b128225a455090d30f3639d435f83b50a6e29ec54888e71991250654e893d1946045c48588bb0786001c115880719920ed44a04cc98786201c2ec94490f9a324a651cb45112e2f4a649c3c307120fe4643d09526fa4a2a4a0cb83112e2c5a49eca9d153e2d0c0cf8c4713b227743d980070456556c5e8838d02fa502473a94410e5614dc6178c0f0afe101426680b321f624f45b9884b065e09e44a08ba70212524a632cfe1181d11b636288d5118e11b4620d3e30d8530fe2e8851b0bca) (ReplayFast.packedGroup 6 0xb1c54b4269867207ac09285d10b02173406f826928b60c461dd82cf154d02e609283070982160452589fb14aa173405c87ed28122964380872b06f2293419a8bcb089a287c16c846d04f20c7442e89cc817327ec52d845901710ace03e8075024a17442c08b3314222d142e682690dde08fc0d6838900ea284459980df12fe260c09285d10b022d2458f838b161e01bc42a81ff02ee0f940f1406fa6c215ac3d6833901be13842e685d10b02146c2f2883b11ae3fbc0a5810900e201bca02818d04ea0ed42dc957509d509a606f84e10b9a42dc45988b90d6e0aca03ec1250fee09a40f5807d024a1fc403a8f27062229646128c550b9a037c1dd861100f6516c3908333272609e45bb431184d207ac09287f100fa09b403a85d10b02173c1818a5b184e27bc874926701be4fdc39086bd0d9a2ec416c9397127a4e42181c5cf03d60eec43b87a10eda41ec0bb834a84d301f409280751666284413487f7169109a606f85cd024a1fc45a585d10b0209a459d84c928761db4475894f10ae0ace63c91ad03fd09a64bf898304da06b409285d10e4213dc134949111c509b60c594d084d3049427b87210fe22d2c2e885810a36179459784db227a1af43668b1727261d7c13c949880fb09a409283c300ea08d418384f70fee1fc403d9103024a174403e42698786049403a8235060e1d5427b85090fee1fc45998a1116962d245978b3b01be1e8416184ef162e23749cb81090dc501ee52c8c250ec630d203ac075024a17442c0807b04d206b4117892b2aca4404183937b04da13040bb8303024a16042e8826d02ee0c1c260831105660f0c6128bd5186a2ddc60987ff0b9a555420294090e022832188c125189e2f4c5ba87ed071631441dd89e6860704945998b49168a2c7c59d8b0f128217343f6955516961c2450642b38fda0c1c3e683fc84d301ec03a8125048609a40f582b3152e2a942e687ed154e0eec1da8a7b065e0394a2d42b383d604940cf82b30fda0b1c1da84eb065e234c6b783bb059d0b1e61389ed17810ace0f58125184a2f542e6838d02fa02e41018c55109e214ca0488d111b6212c3808c35058e43ea134c07500f6090c0928b331692299c11f8b1f02fa0ed427580e50a9e5122121c125189e1fb42628c5080f701d409285d10b02146c1e187b900f606b488087ff0f3650244dc8c3f096a524c1dc407b8b9e01d40928581060607ac188807b152e1b141c88a7b05b22a1c1598aa7281223443808a9b098e11341bc846d066a2374537947d095101ee03a83030f72090c03d81eb05b22f04486884f0d6e40cc459916b28fa12fa121c125060601d418887b9078609a4a0488d10e02090c1dc43918b9e03949fb9450848707ac2e781250b020b641c886b711aa231c4868243098e2f1a1c8c3c310ba22cc46e916b241604249d38b5b07f22dbc163874c862307ac55083110d6e24345e94311984204944ef89e115420c4462888d118621134a04870103d6178c2e785d10b022174459884911ba45ac8f181091822142c1f88b7507220f342538bd3040643ec88a885310b21504038829b113a16740b2837101aa1eec9fb43f184f24e9c055949317250c4615b83bb0c710c0e2e78075024a2ccc11f8b4506222c5c16c83031696502446886190e022cec19a84c7089a2c3c23693a711ba4582181c7b907860c0a03ac1250a1e0c1c11787f70fe201d45a48aa518aa07ac1dd821192aa2f5203ac1250a1e1fc4183822f00ea2d2c6138aa703d6084435b890d17ad0846092850f0fe20c1c1178aa7059e067c0f585e30b9e0f0c42e88b311ba45ac08482110e021d3c3908751186e11348f18c15079a0fc45bc8bd7074605f448690dd222a213c429854105520a6c44e88f51f921eec1b843f184f249840559493058a0fc49f542cf871a2f5a108d397228a2ec41088b7880eb04942878307045e174403a807daad221dc3b68c9280eb1e84092850f060e08bc2e785d10b02146c2f28b33130625fc533863d1676113411f867103d201d4463869b09de23aca718b1701aa1db435e934b0eb24a2ca0c8659036230f203ac1250a1e0c1c117823f11660f34092850f060e08bc27d8a670c7a2cec22687a10b9e17442c083c3078a19c40f681ef00ea2c5c07286cd08ea0c9c41683dd161e130c9308b2e80eb2124533898112fa0b9416c8b1f02fa06f436c8b0f074601d4154829b00fa204444182cf1de642cc7b546d985b2255c46e8279274e4e4c08487012ab21f6a338c7a10bc2173c58f890d109e23d42a5854121b913ee53385cf09f518f63908121272e451458b8b0f04230e4410846399fee49a2315c7b30b02146ca17823513722494209c271082609d208dc5050ba2146c2298271023607ec2f8946104e90de636285cf0e8e0de44974619968a1b142e78a670b4618ac87787c312a222ec30c462b8d6e22cc30cc23f0799168e0be8b1e89f71e8409284fb118e1c3c0bb80b9047e14a227dc85d116649a411f83c68143173c05044ef8b9e1adc463958f0e1d131609287f718422d1455085cd0172129e550817d17a511664fd817d1469102e54d817d178d0f96056955286eb1ba41a7c4ff025324ccabc412586ea1864315878107860d3c097823b07ca170c20581290b46116421d83bb289a04941da812f172a040c3794125835a17649bd89b5076a)) (q (ReplayFast.packedGroup 6 0x1c1e1823514ce08fc891811d165d01be0378077078604942c0800f0ffe234414a879b0122044c28292e90ba24a7403d876d00fa03640bb80e3079a22c445988b520661adc536884b03fe2a9406a916b037a0424038816481c70f0c1c4807f07f103663cd85d10b0217941df80b90ed24ee203fc2792446403494f82c080fb049400783c30b021ffc2e892e9253a01eca04870111a20a543cd8091022614142f2807d189e2a9461a8bd5065e0cd40cf838d02fa13ac5bb82d901f24e9c084811922d602e442f8861211e212c47084990382112c2a184ac80fb0494007807b0eda234414a879b02264ba42c085e500fa2a84543832f066a29ec53782d904f24e9c0848119017205dc536807f10ba0f143bf40b98a3609cc5c7841708ed01fe2e781eb14da227c42e8347041a066c1c3407d8b9e0494007807b0eda07ac28292e90b0201fc2538bd3071a1d3403e91150afe09e40389119182101fe2e781eb2812049428292e907860cd403f827906364dcc1fc8b5b01f205f4ad7816480ff0cbc2e794090e020494468850500fa2f1c5c19493021245ac42e8861118e23843e087bf0b2e1d04254407d8b9e07ac3cd838d02fa227c5369115068e217403893b9070e45ac0d881090be2059203bc3c3024a003c03787ff25d225fc5a48a67047e01dc1e688b300f61db42d18a6c80f71e6ca148d750d7d01de007812525d2299c0378b45169225fc1e185810ffe502438088d10f3614142e8832f066a2c5c5878b1f05b203e49d3810900ee24340f48caf06aa4a2c9d289470d7d01de427885911b6254403b83e91fc230b424d407796762cbc4a084cd095501be007812525d20f0c3f8806f00ee2a9c1678c5517ae1d342bf8c1507d24bd41dc407783d604941dd830304222a92037c00f09e2007c09287f10226141497485d10b02146c2f2897f16922d2c533823f0b9e1e8403783cd116622d435b88c709de212c475870f01aa1db40bb934b285216940de83f500e253845388353187901be007806f161e0c9c49a8b1680df003c09292e914ce2c7c0be84f1167608fc3f88b4b169226044be897f003e16042e8851b0bca0f0c94d8b2f00de07a42cc807714da1db4a148d750eb24a2c0d88ba280ef2d243d086d9077101be2bf817d0f4217842e7890d222a4374427885900ee01fc2a58553033a343c4a8859d19961f6c47584510e1a1dd42ef400f824a01bc2e885810a3617941a492e103f2003c3d685b90d720ebc3e6928a801f146c09285d100de07e486c812300f6003c0b1407b8fca5022007c1250fee01f409285810ba201bcad8807b21b2048ca2281f900ea1fc40da800f137a2a5c6138c250f422f041c68073172a2b7c9b884ef116501ce00f85d10b02146c2f282d900e64d2c9458c3d28ea01e632c941880e7481406c400f80fa04942c085d100de56c403d90d9024651140fc80750fe2179406f929d001e2f5c5538c3718aa0e34ac9889728762ec490282d901b1003e092807501be173486c81090e5e003c5528c3517aa1134264838d02fa50ec0ff876d109e214c42a86b72a4e2274425883b11ae22cc1b881bd21ce11cc9b8829b2339003e09285d10b0201d406f929d21b2042449481b50a3617943d084ef1092237405c859903da07bc00784c927f244f4937943b08061af438085711f9e1d9a007c0df0b9a04940038a9b1386271c2058bc703fe0e34ac9885527ee06f446b86cb00f2020c039800f08dd02e609280df0f42007c2e681f9036a17442c0851b0bca499ca38885510b24fdc46b89510d7a23ac3b6934b251630f41ee865927fa50645cd407d824a1fdc092806f00f656c403a801f12c611644fd87f114b628d41c685291496173452685810ba243640919445021207e40da851b0bca29643d0807d0b2a07b40f780b909de07fc46e885927ee1b8c4a886bd0d9a29244758a29226e1db4a0c934b1aea4a2c32c8b7e8173296422c8a3513f61fc45278a4d14b625944b08963149616042e89445003e146c2f28adf01c628a416c80b9149244dc06c934b1aea4a2c1f78b7e81b3007c9e6906b08ba42ba05cc57f09861014371830d11ba2384386870b0fb229b42aa87750ee2068203ec5cd13f628d422c838d121a213c42984071096152c2a081c080f701d400f81b50ba20894a88830724f24dec3fb85090c36477203ac12b0e4213dc943406f80ea01f415980b903d6049406c807b0fda01bc4df89bb1842309c5e083390776084c5d08d6d079235bc9ab8c1702ee05e40c187010e061c1445888b50a8e15442a981a50212042c99890011a1e22f43ee83dd180e1e9427384230cf6205a037c1250fda1ee40f5926710aa1adc459818918a227c44f78bd700de55545bc41898b9a1ee40c4407b81b2090ca0493630e021cac03d826918422f0460b88cd097d090e0928243184a0c0c613424383d6173406f8243189e315419c8a748487173409283030dde314206cc1eb024a292c4b0896514aa17341218a590fda296c51a83bb058e2e846b68d6f28b64d5c0bc81830e12069406c8832858f0ed45e54243824a16041818a5b28124d8c380872b143e293419a84c706f102e609283c300ea08d415981eb00fa02e412187ed28121cac03d8269152e30844d98bc084d3173c3b186ef1861090e03a807d05660f0c11a80b903d61ffc3dc824304d2) (ReplayFast.packedGroup 6 0x3b44423884911b61adc47384a480ef1e848db87db0b3244ec4ab40758af24d4a039c423000e01d40398bfe80eb001c5934073800e2e240dc8073022a55b43a48c0280e71ffc0dc8075247e17442c0929d036a07e486c812300ee511403940778b021744281807688a3001c6024431876e2e9a217c4f502624e52211c00708462e242178a7726aa2c4a217c42314f60d2458b442388462d0c211842d26aa2a7a216c00717fd10960038a8e88470ec4205c007164e001c1a48a8e880f1ddc62a44038eee23aa1fecc010d8a2fa20fac1af03ea3fb2141c39f050501e6328807887f3040c2eb8e5487eb0744a6b43f18a0e1ba43af43e5885e1a5a1ecc5c90b9a30621eac04f06950e46363874503d9029634684fd014a0fb210ec1a904390dee2c083d71f7e1f2c85143798a6e07f6279862f0e4a07f2145c28b20e50c46188910686e30f0c1fc436d9b4a0bdc6d1434b829e47e21a3c63722250d16a4b8d3c864b1324a56431187b20db2186c7b311e10c0e1828df0829b05346bb416d8e9e05b2167c5c920b90b1e01a9034856f003456642b38b0a2492122c04f048909ae27a871284d3169c216424388be3a7a11fc5cb27ed08962c58430843715a485542118f660f520fec4b711c507de98a87c883df193c3c241ed8b9e36220e0c79d026106963b4837a823b146c998907b023a0fcc90287a9144d06860649444833b133c00241899bde0c944ca4163a0321c6ca1141318ad61e5c8c3411d8ba21794998907b023a0fcc902906b0249049e5bf879d0a3904960fe8457215d02e62e8875903f606c405c411d8ba216042f2851b20f60efc5c787970ed229c430140e3a28248f2050c485269501be8a4878c80bf07e410d400f845e2c62003c05f000e003c0928b1b0229017e007800700be2944092822b0fe231144e989cf0142274202fc007001e049411587f1188a1cbc08a89d3139e4ba4350822f0a1e306459e87f70b9a0eec62182b72b06256c06a86f90de2059a007c05f024a0d24092805f036a003c2e885810a3617941e192e103f2007c0379351076a1eb473a845520162d8c05c87830c5e0a043ce866d12320e141a983a315024034162406f80be003c09285d10b020f0c94e806f0a0601dc1dc40b98ba2160428d85e528524a2c61e4077a5c2007c86c81f9036a1bb416c893d23ba0d4c48c83af0b664062037c3c3024a17942c085d1001e017c94e87ff21b2049c09192e1003e07e40da879b28120a5477683b901720c641a983550dc224f40c7405f80de1eb409287ed001e17442c0851b00ee4ba4492805f01c6047451383d71f7e1f2c807411d8f5a1ee42e885810bca091c12589ef076a0eec3e784eb1caa2efa071c00f01c61f347f040e383d6049400792e90fee1fb40718a4d186230dc60483390776139c5d083c91ade4d5c0bb88b1116a151c2a885532662343c45e83dd0fba10942c7813128b5038e09292e90f72038c52a8c11099e483c1da8ba881c7038c26a920f0971038e3f68a5b0e120b1c6b6405f824a16040078077124a09b403787ad0a36260c4bf80d9144e017c59d40d98ba2146c2f283e9292213f489780c903ed017e092806f001e160403b92e91422017c3d687b90ba2179406c83b509d6395406e8d9081b32cbc092806f001e16043fb8b4500ee4ba450884d500be2c7c3d687b90ba217941da900b09d6395406e80d9161e1a7c80f838b1f3903661cf807d8bfe36b43e68de880ef0494007858100de1fdc1e18077046a448ca17807d024a1fb40f587b901c6036425c407d824a284458f8a67165e017c041879e80ef01bc092858126861eb400787f70fda1ee428283b509d601dc0f580e3065e01f445986b7023a036489c811b0ada15aca46411d84e652d489740e398a22a844f68bd281b30cbc03e88b1116a212c0718aa7059e0362071cba1276a102a06ccaa717ae30540cf817d0afe070203ec3cd06220f2203bc12500de1ee400783b509d616049a187ad0fee1fb44bf8b4516962c7c533823f023651240be8b3b116222cc2a687091a1e1adc2a2892080df0f0c037800f024a160403b8a1d046a1fc42e8807b00fa07ac06c8c5514b22ddc1dd833326ae042408691db186903660f581250a06173c1818a5b17ae2de4199838b079a22cc35b8d89040a2ec406a86ed05b250da03ec3c3024a160450e823514222d245a58b1f0b9e1e84587833307160f3445988c709de23ac4c2870f01aa03743b686bd031a2c5ca14826b283101ee9b0839f04f21e5c1bd818d039e52841648751272501de1e187ff28121cac380879b00ee01bc00781250ba216042f2807d035a4d8ca46807b0eda03640bb80e3189e30d45ea8a5911fa2dda071c72b0e0207ac2e78a6d040622cc427854917a628d4ab08bc681b3146c139837b0ed2183a03ed4090e561c0414a807700de003c09285d10b020f0c11a929d224601ec3b68ff1023a01f45528c3514b23d3c609407d80fa036407190b6823b0f0c1c483f90ba2160494e94090e56007c3cd90951466042e1aa83be81c722c44599561081629b206ccaa1094e30c43d88c1080fb27ec51a88cb149101de1e18b450ffe003c0378b4900ee173c508897f130604942c0851b07865024315807b178a1c0459d876d26c626e458f8b0f080655541c588b1068a236c94a4077942226044be845f024a))) (q (q (ReplayFast.packedGroup 6 0xb94032812702061fec37d935507ae101c5098b350d920f62203c6c714220f6606e83311ba50f5e17287fb024e1bec793837b05ca01940818231060e13043fd80e30b9e0b4459880e50d9a111c4168daf04120f441b28de086f30f5c507412786f2049c5a4437980ca08c43fd8f27060e13042c4942f06f2049c50883d78f4225ec3848b3a86f70b445a3437985a22d12192c32515461b3454a428985ca1bec0c28289154239cc192c6c70d922a62144c7771549090e4268a6681b30d646e4407d810a01cc20580a10baa001c06c87f700fa0f6411584250b12090c880822f177230045f18be90c02061436484d91dae13e42268bf28487001c5dc840703d6001c0c28207109e215441d88d7126230045218be906621b2423883251dbe13849608be326ee2fca03ec7f70baa001c03e8243125644046008be917c62fcc36485cd01ca1364226894320d1090e17280e30b021fdc2ea85e5000e29fc5468a8b0d9203943d6881b0b0217540fec7cd0f9e4a2c6f681c79b5e0d846ec407d8fee001c1218bb900fa101c172810301c61f343e78d8b1b4221b41b083a51b2501f620382e50206038c003807d1476290436487cd0f9e41ec6f68daf03a20d9c6f0407d85ca101c08180e30512160428d85e5000e1f3483d934b03a2071c0c5818d07ae01f427084e709aa267c5ec8be51cea14dc89b81fc8513040c071800717ce1d8c0d68e7504da2fc447b89a5134e1f3483d81d1031a01f41bc916484870b941058007151a08d44fb8a8b0d921f3c1214129800e2fe206cc0a1000e03641bd87f7000e10945dc85d505121624003942f0c021304521812907222fca144c22b030a16242e485d503d6001c14490ff025226ac4d7884f10a606b481988db11323d145f984ed08a61ca43e78497089e2f8a06cc00701b20dee9748a8e81b302843fb842505ca038c00387cf148603742c085e505ca1eb41fc8485000e036424d81ff109e40cc46d8f4517e5036606e84850f5a0dec0f585e5000e03645f8810d099e12744278855255220ec2258147221e0eac77d449d81ba07fc24dc1770f9a41ea242c5d50f9e2d5223bc173255911b6ac281ec88c3001c5214407800e03740728a3a81430b941dc408580e602140508c4c81e703cc49f81a7035617c21a7c2b3069d02862288aa717ae1fe40508787001a08c40f58185080e1174230820918aa21644a8938688c3296c9748c2688bb0b9409780dd1c3e368478592ac81431fec03282310ff2117452d830709820b940508c53072230e42768c290df61b24121439183d604344b5883710724aa435b858d2895028603282e503da111c05081030df6308c3638d9e81430c1c62886c707220cc434c876d014111760328ef4888f1b3411f43ef874a4252042c0851899049e79382d0810b11440429355169502164268a6880e701cc042812717622e0c5d3817d000e2e240cf81b903d617942758075121a003442988590ba21604032884b12a223ac3b6907b26961d6494594b302de05c41eb851b145230f476883ef1719049e1d88073010a11442168127076a10be0038c02824f001c5dc87a10b9e17940dc81eb000e01d448689af1356045442788590a3617442c0903311b625448b588eb0f8604243b68759017235d49a5928b036207ec5f483fd024e4e5c1f787010e422f8c8f18bf2810b02145d383b1085d06962c281a5210910be21680858ef60212144c007045e290a0d0c51b034104a60038c0081b326945f080d9031609ca042c073010a04a42178231051200342e483b1175e16ec5ab85772a8203ea218c589046228ac03892e302ee296497489590ff655946128c13189e228c5bb428985120ec45d74289846217443fd80650b12179403983b10b761064971817714560e740d685cf0a3607ac101885912a223ac3b6860b22820a24336902e851310d45a7931900ce0a22217c085076229ea135c423154904a6039808507622ec2042c459000e11443ff842518061e842e7800703d6178c04281292ada23ac4a2894f10ae23bc1358bf90a32061429688f5040e11845f4426b800e4ba45214129800e003c521408583d6001c04281292ada23ac4a7885724ce43fc60c4129835a16242f280070a363c9c0948131226e26ac5f4876317e644a4135842f0f2e1a3c2184131800e2f8a094c5d10f42173c0f5800717d21d8c93384db17e6216427b8951060e1c3c03d81cf26122d92042c12f0b9e06b42c48007171217940f585d31c4e1bb428180852ada1e1c4758d75129e215c10280d50936127416c85ad08aa111c18940858a06001c5c486ed025e389c15980851fc218b409440858566146c281812f1c4e06b400389ab17c6021447b92db026240642098d3a823b0e9c1c040858b1228742e9807b000e2fcc2c48a1d0a0604bc71381eb000e2d9426782b3010a04743b6907b039e001208ec5cf000e23ac4a789ab10ae431c08e443187de405a211c7772b0a43fa1dbc701272501ce039842308621ee41db84ea88b3001c5dc442380e6001c1da8b8880ef020c5f14073884601cc03b83b1174d01de4268b1f109a2d240be884d0b9e01dc00695730af203ec5a540778b9e21340328b4b142201dc3fd8b450dde2ccc1e9912280ef019450885810b9e2cbc3fd8b4500ee1bbc59d8b3307a650ba03bc40509ce05f438480770aa6) (ReplayFast.packedGroup 6 0x21e56d808714c512b644883428957067c2be91668953184c30e86fc894f423429e4347806a0d1a252cff304711276600849b800e2bfa23cc22b15e111c626d90ac80c3018483c881488db1b4c30286d688bb0134785818f1dcd0c0606383012469114617280fc884b0174212421f8352087a227cbfd000e2bda223d2c90a2910ce1b8838f151d10c62c091aa87ff175c1ff442da292087a1c1c3870f2e37ba077ca71070503ae075800301dd1096017808a821f107c087426f88664162087c0350c6e0e6493a9302817702ec1378061021d108e32891ba881715e47a842db85b60e4c86f9504880f2bfc3848aea8807172ca7143d984aa2afc57086cd1601095612a84eb0d922b9212ac6c7173d02be0578c4904aa307a057c0af174a1b145c843d785ee38421c8c589072250bc00f43918b124b4ca17862886f7185c31286f686f33a8c75a82e91b410b4600385cd0b9e2faa0bfcbb319ae0b9c66d4143811a386a057c6c70d9a306a03ec04b008a5172039d4750ded009e013807307661162039c07d00e602bc0138bd105ca0ee43c387fb07a600340bf85c90af206e40c98e111c3e4e141989029125255cc0f5819f0406213c4299033109645ac0df810900e205a40b085050dfe4a6470d40af80e6009c5e882e507720f4c2f285d10b02019407183070ff60b441fc86ff075a4152013c0270766009c1e88073004e01f40578143001a01d462543259c5e0d4c84a414380fa0c941c78073004e0f4c49480af00fa06e40398c4d16862dcc62581eb0f4251c40a18c1d0eda175c6434325804e0f4c039892900fa009c0578c4d1686312c0f587a10e9a51c40a1857f183a1db463240af815e00340dc81930ff60f4c3c38c5f071e05f417280751c22387c5bb8c4f06ba0cc47098a59074a4df46ab808d0df6386a057d3ff02fa0b9407180650b0217442f281b90ff60f4c00c8307015e1a148c682d18a360b944c58d11075602fea3a80be815f0b9407185810ba217941df80af0f6a2b7c40d86fb13110b3e1d6872684d70bdc6ca41fd8d0a46320a1d5851219009e03e8073085a0b940dc800708a2050cad8802707120e3c5b28b2703d607f408a8b3f109e40cc13c909527d245aa0fec3b90baa06e43e68c86804f050cad8817d0372001c01381150af22c9c0f590fb1ae22cfa013c2e507721f349a585e50a3617543d6907b03721d640b881d7004e1fdc98b80e30b02001c60080b917d2039436481fc82870b941dc817d0372001c0a1823514862c9c06e81eb033e07fc42788532066212c90d8ed117e6219c5f1414385ca0ee40be81b9000e43640848a4301ba07fc4298855113220ec1358115059e0f740a187f71801050e06e8007066225ac605814309ce2fcc03893f517c509ae0fc87ad0baa179488787cd0b0207e45b191d3251602e41d792e10d7108c61798d9a810b3f84745407d80fa02145e84209ab7e410c02881dc824f044c03f4085824e0ecc093826b2b2e01f4042807304622d0c0f582d112b20c941ce822d219605dc6258c1d0f420824866926285a3021403e812704d608c44ac82d1064b00346258c2b181d0b461ce93ff035a08b49798113127d0a2630b95b484d709ac1d9812684d701f4042807304d60b4403e8231064a049a135c07d14a601f462580730462049c03e80850f420de40f5846d11be1db4144800d25e6175c30583f3073a06b41354379824e01f4192d35516850b4662581eb0f4251c460e428988462f4213dc58522823d0c305426b93b2311c6ba816304871e746c1423180fa2a7a093c42d00fb0214039807d0766049c12181eb046209ac5ea87a128e22f02135c23125d21fec5e98bd50f4209ec4a7885703da28d2118c23103d609ac144800d05a204bc4ac87fb064a10c40c294472466253c2bb88570412301a192c3d7189d0b4600681850f0e0b9408187fb0df60b441928a5907b21b24612432585ca040c363877715be37b2168c787270a117452a428984d608c4172806501c61fec08186fb1a2109ae11892e90ff6448c144826b001a1e1c9c2818507ae117452b426b84d60a26974828914b208c42c485d30c02130406e833112f10a260f585cf0f4209ec4a78857218e4b8a135c2310b12174c30084c1285e1fec974826b14ae30cc06e810d25c628ac0bb807103fe3e2c0a2426b8ff64ba452a87a1046216242e98601098250bc3fd92e9041603742778839145640b44504243950e090c135800d03261e1c3fd828884d7090c172806502061fec37d832515420f644fd424383d6090c135800c8487160403287fb15420f4c2e98601285e13044fd8391153502be17280e30ba6179483d9331240a41ac05783f3090e11e46dc83ab215d049e1d98243024e0d2458f412785a2049c1bc837b05ca1cbc37d800d030a1e1c1a49573166a03943648e73232237b21bdc2e50e5e1bec00681850eee1b1c17287871ce646449aa8b9d1bd90de61a487fb16890b4609382310b12174c974942f0c0213041bd82d117aa101c1bc42d186f608c42c4942f003e1fec1688b1c86f708c42c485d30c021304a179123001a0dec2018b4904621624a178407803e0b42201d233080615dc4a28b2f181206a4909437b84621624a17801f22461fec1bd83d7a46615dc608412785ca01943fd812702061bec9aa83d7163a283c94c83d887af)) (q (ReplayFast.packedGroup 6 0x4c1c273818302f2035c3d186c10826105c5f9827f00b201b408688171c0a19946fd41ab83d62ee45fc956d0f0e19cc43581851ce221742a393d71a4106661a48b2703d62ee42e7858922462f8c8d4822b03ca213c261820280ef06ac09585ed004e1fb41dc80b3000a290c601849d17722a3c08d8075045601dc2ff823503322f8c1f58fe120de1da416140779a52448c03b41ab825617b401380b3000a06aa16dc58923e906ae1a487b30fda290c601849d17722c9c2e781eb129a2fa40cd85ff034e2fe4ab68787118a19cc6b18fc70a8e21749eb41a78ba60d2459381eb1806173c4d589af0b12179415981e5109e080c0bb907b2662078c83592050caa06ac0d3812500550796159851b06922c9c4d589af0b1250244dc8701082655845f9419b83d616240ee81e5285e05dc0cd835117e504ae2f683d307a21fd43fc80270256019400683e103262b1c5828a6303022df2095c5ed0fea009c3fc83d107a6001457f85ed004e0f8453183b10256448c16d43e18b1228aa1ecc19f03d63f8a1eacac10662281a16dcac115b6281c19890b88333139c0418d5c82571bec5038ae307b213847e2411b97d22b444a68a428167001c1f08ab105b6100c9748a6307aa067c09587b9078600143ff8ac7071a25bc3d9897310fe2bcc08d8aeb077203e4282816502320b6408985810ba61e6ca0480b903322b6c90384b50afe133469d80b314e22adc94f94008807001c57183e115620f5416d812b0f720f0c00287ff158e100c206838d0716298cab28ab6881b502438086c50b96001c2068a632aca2adc19a88d115d611342638747104224bc08488d51ffe0582206c007033e21fc57988d1285a0c1c5758adb0982478c0f988dc880704ac3dc83c3000a1ffc16d83d5000e0f845588ae328122b1c3d983b90d8a172c2f285ff0bfa17ec1178a63033e0e3443f8af311a20b64391851b01022bac3b693a3089a131c361893d129e28dc46c93e1266106661f58199281e41ba1f0d5b105b704ac3dc83c3000a1ffc16d83e1079a126a1f5c4fd28650f360038ac7140e2ac41f58339000e502438081ad079a22c4ab0872b15d50f3600383cd2aaa0e24a1f8ab687d7001c5588a07078608d41349123071a067c85b8b9915b50f86002812b0f720f0c3ff82db04e2126a052c51b03f2174c2f2879b1252502486c81b50bfa34ec35a84b51dda0d4c1aa80a484e307e41a487b30ba6001c2f28ac7140e298c19c838d079a22c445988db0d0e0964579851b0b7209c42258aeb09aa502486c870122c10f56002849a85b704ac00282c587861ee43ff849b28121c040038ac7140e2b8c19c84e122aa24bc46381f322fe1b0a161c2d9061909a60038a628403001c19a833913f9077e0ef8a0083e71b144638c4103e32354463912683bf09645284137877604da0cec6c5080504de16d859112a904ae0958349000e2ac40ce83b509d61fb43e8812b0b12001c1e1800503be4ba4117910115c6180424e8b0715b61b2427c832f026e2baa0efc19d0fda001c583819d076a13ac3e7812b0b12001c00283bb09360cbc50382131ada0f2457588b71262077c767942f0d922b8a0efc7010fa21f3c2ff87371dbe2b8c2428453092e0f5425d412b800e0014531819d0f9a1fb458381c315620ed456395b100b70f0c24e800715820e34503937111624364084805b02562baa0e1c00707762b1c1c684c512aa2bcc2cd84b920f506760038b0480b71354a9c40318776067c003897712ea4dbc33b83c70a8a1e443c985910b32166c0f881f3116222cc45a83eb20664ed43f088d51096537c57687010e06070c084805b0062400425d881715ba0f845724137a0d2207c9ad40818a361ecc945928903f632bc259830502c900162f687fb0fe212fc0028349000a162400387f7160a1fc458387fb15620eec0408a070a1e4ba4117800f15e6493409b816902d625bc4b9811901ea0ee209bc007034e077c563817709e102063f88007160e0eec0028589035a02040f28ea9073e0ccc55b4081800e1fc458387f7160a2b1c1dd87a10bfe17ec040807b156e0e2c19988e9078e352c7c98553116204dc8b14081958e2c1457987870eee359c7cb81411fa1001600387f70fe22c1c3fd8a63000a143c0408ab104523fe2040c007160a25c44b6808115c6172c16d8ac68103143c00383bb077203e40b2810929be40cc4589505158d001600387f1160e1fec10089290ff6001c3fb87f1160e08045038a630bfe17ec0ce8ae3000a11c456d4005800e281c002890715d500160038ae3160a1e844b789730bca13241618ac1000a020455b915d0d2a09e42069393058a07e486c871504d255f20cec5fb0bfa17fc3fd80070fee1fc4583820114c6281c26d8adb010606745cb8aea89b7001c58287a107721bb40038a63160a2b1c0fc82d923e22bcc1398fe1127a5084a0a818e8403001c5318a07156208d41dd820115c613cc56d808309b6382469584f715d513ce00385090b0e18042d0936715d6132476642018a062874891855b15b608040418aeb099e34aa278c7a1115513be88e8526898b0eec1c6818112aa166c1f544c382ee43c207dc5c701f501e628d85e501724a2c9a5944500f230f202bc51b0bca41ec840805704e641ac3da827524c912fe0138ad088eb173c23a44b982ee0faa25bc08d1a5d) (q (ReplayFast.packedGroup 6 0x2b442f680650062016c013406980ca00c424e405b8fe21272018c05b0102001c01895b11561016e0408007006201a439780770146298c5588b07158e0ed402d40778102001c018872f00ee2ac413882c481030194568808100ca17b4048408180ca2b44018806900ca00142f68027164e56c45478bb902fa173c038811b0336445443c81bd0b36045442488c714da1c3c3b68084806302640cf808100621fb4003806900ca001403885e500ee25bc4b987b3158e0ee48a38af30a3616042e8900d013e02cc3cd94091ad61c8c39582d904ea28dc08583ae816717442c0900d0f66001c4b9896f1aae054c16c81132926019c13a802b06a60eba04fc081000e00c403b820b0e5e0f3416240318102001c0348269013e00c43e681c3160d00c60038ac916120e34018409f8e5e01943dc87fe81330204003806914c5020603285ed013e01a4032800515a20264105807103d6173c5478bb9033e05f4486911510a60e3c4258b65037e15fc81280ab046a060a034c081017201a2040c08101661fb43dc8069000e1cbc0028071158e2c1c57183bb076a13ac19780bf140e029c0548ab70d3e56fc56d82510cfa3c2205fc32f09c203841e4883d0295020603480810173001c1a48ab081034ba405987ed0fa21f1c3e78069000e00145838a0704262bac27683b5010102ce0328069000e001405980a701524ba483e807715c62adc56d86c5066a136433e874b125e07cc8d181f08167019403480070e5e02cc83e82c500ed02ce03480a306920f32051c06520f901a603285ed013e01a4002806507722b4411792e90152029c2c4872f0d3e2d945f18be909b219f405185d10bf255b43c38fd681472d945f1867d17d213645dc872f0c02056c27c8bf3080a48545fc84310e325062034c0650bda01a404fc7ed097d01a603280990236019404c834900d102662f68ad301230664013406980ca0ee40028ad10ba616242f680270f6626bc4d58a43164e07ac04885ff0396073c04c851b201a548c998861f0f2a34ec2098068813326ac4d78bb92ada1e1c5fc9337030a2f8c6458e710146026c26a827521a22fca048c1eb135626bc5dc85cf0ba61624038942f224618045f98be3098204348d48bf9201a079441b884f0292080c19b817705b22d940d28caf013207ec16e4081a32a17942298485092e053407e80c5131a040203bc7ed160901d65918007155901963fd87f50bda035c3fd87f90fea00142f6807500ca00340138787160a2b1c02c8777014e027c05492e9156e1a7c1fd8adb15c619f41ef8fd280eb1fd42f68027160e1fd42f680270ff22c141d880750fea17b401387fb0ff201da03ac7f50bda009c3fd87f907a20f4c00283b122462b0404080b71d1601d402c800c8103174c2c48391285e18042608a071562101c57587c5021a46fc49640778df60954560810307aa2b7c6e940758b022e3c071907b240e46f2002c0b3000a02fc568405981722c12002c0050fda06aa002c12b00ea08a42fd85fd0bfe07340d380590166001403b8c0301222c9c0dc85e503d60ee4103940901021db41fe8bb924821efa048c09103720e245938207253a1e6c0938b65071e2ee2103c22b2ada3a6a03bc1a7000a1ffa03ac1cd034e04ac02c80b3000a06ac3f681b91806173c6008bb900ea08ac2e89453060e50b41fe8be9098213e438c9025087a01dc5f941cd834e04ac02c80b3039a0e2416d8a8e839b08bc54741ab8bda009a0d3c5ed0fea009a095c0b3017e2b4409580bf00b202cc2f6802703370d241c48bb9151e0e3c0da943f16c906663f68c02825702fc0598ad1017e02cc2f680270fda300c05f80590166001409581b9046a300459381839486067c0f581b91772046c486817d2246214c5d59024825702fc059818302562c9a0c1c0b3148504ae05f80b3000a300405f85ed004e1fb43d98059071202cc002812b046a07ac9b68bb917d2069c1159117235219cc2a38be310ba083490d810920062fca095c389025505e69d290948257173c547849d164e290c4a6819b17d102fe2f687f5004e04ac05f805907122b1c531838f156e0ec407192f6825702fc2c083d31455035e0138afe817f00343fc87f507a617b401383e1160a17b401380b9958e298c2138b06814b552475e836b1cf5020e6938eaf054639e2036cd290796365202fc51b017d0166059812b15a204ac05985ed004e1fb46018005016604ac2f680270fda016403683b917722a3c041805f0bfe08a459381eb121a213c819916b021202945f483fd047e03540b240a581f2059202fc5d10a361794a29942d00be2f8c3b78b2681072a3c5fc83d92b622c9a036c22f0692300c97482d1093a2fa41fe8b2703d601b42e8942d12560c1c5f1843d0e322fcc2608077880a34bc76e841f0e622522036cbb917f255b40c287bf129e215c477820714fa03542318be280b304ac2f680270fda02cc002807700b20e8c6018a43093a26bc4d58bb9151e046c0be8075045602e43b68a6d109206f40418be3224609cc11a86850149016609585ed004e1fb40598c03025602cc521812b0bda009c03b80b3000a173c1a485890f661fb42f2849d135e26a44d689ab17722c9c0f5894d17d2174c0cc85ff039a07440d5851b0566079483d83bf04e6213c4a2876d240a481c3b0879517c6080c102870f0f7e) (ReplayFast.packedGroup 6 0x20e04181a11a460aa474241998332068474241bd997e31fc2928cc4834f4e0433a41a5940e2ac43f18aea8343020c14e829b1a59051e2e185f5028e2a820cccb5b17a619f45dd417b8d3e0a34309828d0c0e016a0afc57d033e44c4941414789ba2a5a0a2c57d033e5394941413d8f66469c838879b0bd206b44ac811e826f137409e4131a5e604c41a7411f8e5609fa086ce7b06b639f2085c2430f5d037e286811681bb0ecc01840a3a59617ca018c00d003e00c40c293592ae62252018c0a30062007c59081eb001a15d42e185f312021adc1d8944b175d028e00685750b8600c42f989010d6e028c0f6815e80e317b43fe4031801a01c40189359146a01c600680dd26b201c41d987871aea1fcc00680dd1fce240435b81eb0aea14642e185dd1336265c5ea8bd70f4223cc225916f178e4a9c5e080df045a06b41d8839d0dca090c5c182090db64182038c3b300e1037e585922e80e300347f38903117a037c1d88959073a042c0c280708217003491780dc80e308b43c381771b9a0774104807102161a7c7648e8924763b82085c575270a14945dd8b5b09c610a206fc00d01ba4d6400680dd1fce2404a3d8b0b00190376006801f076655cc63080a3803e2c7a042c3671c1900c6508801f826e198c2e18199034e134c2fa88ff11b6060c2f6812f003e0dfc08480a300621fac3d98007010a07e409b85850a3617ac601819d17d2175c08585b92b422f8a051c03101461fac00f40a38306001c5fc8c030cc22ee2018c1370332060c2f686a106fe042400385c300620ed45c480dd180213a44e54031830617b4403401f8306001c6028137035217ac2e181f90146162c08f8031003e1eb447285d9221e5244225810d2a26137c06f890111aa11bc1ee853903161e32086c0a3023e0434018801f11ca060c003813703f204bc0a2899f0bd617643d6858b0342443c2e183b52306241c5c4900b02121c1c35c8be501ba421426981ef1df64b0a0a2c3b5231d007e018811f026e028c2c587d70306001c00f89b1026206744cf41318c5a3f82018c11f026e028c3eb8183000e00c400f85d92922239413680310a55047e09b8663034a066409b80a30b16060c2e1800702622fb419584d3089a544c06f83b5230623fc480890b1712042446d88d5107e4f944f4814517ee0ca4038811f16bd04c60cc8fe71202235435b88ff11b6069409881370146162c0c185c3000e04341da91831712042406e817b176a137c4f485b7065201c45db8b51023f1a5408f4131826e198c22f832b03323f9c47f8d0f120206f4485883f0d6e236c05181370306001c09883b523062e2408480dd12d6051c194849d0dd205ec5db8b5123161c043de417b830a05ea098c18309a604c20dec5750fae060c003801f13621e844618992814704dc33180a2833706148f04131800e2fca051c199000e060c097819b01460ed45c485c30bea037409b9183021223fc46d89010d6e069c09890bd25cd069e003818317e504363eb81831011028e2e185f511fe1f5c0c18137000e007c12489a323060424a9383b7077100c6350895e803f060c0038c050332060c0d28031026e460c331801f0e0e04242c281830372170c00380a309a61bd43848bb9021a06741398be8834b060c0188183000e2fe42ba9233177106762e1885a821b04bc2e18007033617d447f890111b61adc46394e329a61db43b8853d210e0f744068be5133a26845ec92e70782166405f410b8b16042c27f85d707d23f840868499284249ac1fc41998332060c230419b947a28e20ccc6a1026d06262bd8b68803b1a7c2c592008023004400e811a83074d5409bc1490bda04dc487415f87622e0a0a5c6a9207505261e98928827b1eac0ce4137ab2e17b4a7c81e9026e045c48086b70b86429c22c4137800e565c547413388ea2db2095c285086502ee09980ba821b0f6c086410b936a042a087c2a9021d049e002895c824b0bdc13b4075801a01d2091c4930845047e2648256823726440c740db81b6062208ac0db1329008e0118124822704f4523410d856624ca085c2b306e904062c8882c81fb1edc0f340e386ce352206bc221023d03161d08cd0817f173ca2540b1877602c205cc49103ad02ce1729323131641540a682d7064102c6458843b2066343c2c8858f267d02a63508a0681472a3c3318bf2813f001c0028af8813339447cc85251f4902462ba930c810b0934125830c810316f436388131fcd01ee2e0886280f31b1c07284dd234101de00290d280d300144034065a8d6123a031c3d31d89016e2c1820e80b300146234057800e2b6a018c42f1609003e1d88ac0800b01a43f887f70062001c4b68971160a2c1c0078a63000a56c402d8ab0800b00c40038069001e298c3fb8b050fe22c1c4b9896f00ca001403b8ab103f224a486c81b50bfe17f42fd806307720164579900d0162057c48382790246477403c805706a614d484a83870ad64aaa03bc00712e225b402dc137158d003e018800700d21fdc58287f1160e001402d80a925d2003c56d8ae3249a2bcc563877709de0e4a02dc0690fe200c40038b070fee01940028a0706922ac41dd83b9158e016c03b8ab706660e2c75481d91f1101de2e887f700f609e418387552725016e0038ac7160a2bcc3c385c70eee22047cb878f06664d8455b403180ca))))) (q (q (q (ReplayFast.packedGroup 6 0x31c2e2837d005601ee18a804f21ee01ec29e413383de1d5c29e951707ba2de43d0813282cf34444c5875b074a059c0d8c31506f904de011808301261fcc1d881ad0b0a4b3c136820903c247d40bb8136830706b49ff905705c224fa09bc0230b820ec40c180d522e217140ff8137011a21643ab89512a2e0626a718b7883074ffc688875b023b04840b340938f720ec42eb8093108201f628d807d0ab215742af840f023a252c0a383a9041d01f62eb850727fe006403e81b7036217c40b58167201a048203ec0190bae141c9ff851b1586420403e818f241205cc1c085670f3a1de436d83ff20aa037c3af40938a0e4ffc3dc81ad0b0a4b3c136809304124bcc01585f102ce03344c5408387a6008c04181c30312060a0e1c5ed046e2adc5038a6303860ca4753418980460f4c3dc80be8107008c1d885ed0106040c0c482370f720ec435183a501be435c207837d068a0c5468886bd09521d6c24786b3097a545c37e823327ce244c05b8139143d0626011808307a6060e1d88585068a040c3dc815fa3ea06b40f083b10d4634441d286b30eb6435c1be86fd27ce5092041c3d30105042e979810a8107175c01187f30f720ec405f815f0abe15a42b6856f068a07b443a807b07d213fc220407b8f7248143b6932501062de43d0818900f5057e01187b9017e0ec40af416384ca56e20afcac30bae4ffc121815f081e00641a290810db607f4688415f8bae0d4c1d283a70752179c0b186db07e641548328210817f4ffc1d881ad0b0a08249798ac3017e042e1a792911fc102fe0d68ac323ea07849ff83b11212551c3ce918d0db6344202fc183001d008e0a483b100462b041e880bf00be042c3dc85ed00e74df4039414787a6252c82a407387a6071202fc0230216017c2c18072826f0ec41e9910b20a901ce2e08ab714c6070c558808702bd017e1d887b9068a04f4a0485e907a6017a011c07307364df41d8810b040a01fc48086b700e60e6c0a38b9500fe240435b8023022e08a45c08137170d051e1d887b90bae081c08b817704e6421c9038434822f446c58b407f822e29ea011c7b900462e5403f89010d6e231c0a38177044e1db429e83dd04522e0494c84dd03e108a60be8a7a844f1e243df41478b82446c8778b150f8501fe08b8146804700643cd85e927fe175c0f6920520d601fc8408b8f0c2e2b0c0118a7080ff175c00c879b00fd08161e9820484234a844b34179a28205e4192853c840b01cc1cd937d0f7201cc05f810b0bda07161d8839b27fe07143fe9409040a450410385d70422195c2534211ab720e9418c837d055e0582106c64d2061081e8a08eee840b0e6c0bdc3ef20a901ce1e883d30762042c0398b4f037e05ec2c1869f204e3b0a0dfd519170505ee08583b100e604f45a780bf07620d14a04951702f606fc108818f211a01140b0831b170901ce1e98072838b1bec2eb81c483bf0da45e941c580320deca35929128ea4a2c944862f203207ec35983ae80e70f4405f85c1076204f42f4940900e615cc250941f062e0c6c480808d0d6e231c3e1859b040a03547ab898a80e70ec41a287b900bf0ec402f80df20aa416c24a86ad00e5037e1d290da817f02fc09e879b0b820ec43d991a7040e037c1cd937d076207148a0810b0f72037c113813c838b0ec408580bf027a037c1cd93ff0f66469c3cd85e926fa28a42f682370f7200641fc819d172a175c0e2827300ff1a1403f41c59e9617b4334902f0d2e481c1ff853d1446145c745893881bf02fc08585ed046e0ec45a78ac11452037c1a295bf20a2160c81381c481bf02fc1d8813d021628a41e887b3234e17b411b83b1169e545c966817b0d3e3f840bb81df145a2404a3d8b10817f04f43cd810b0bda08dc3dc83b1017e037c1cd822901be0e6c3d9879b0bd2146c106822f8abe084a106c7b30f72066206fc3d10f6617a43dc83b101be08342c1869f044b545c55b40bf827a1e6c08585ed046e1ee41d880bf07360894114d1410452157c2078353274a252c717928f0d4508a61d89141044f0e6c210909503624e94717853c844b02fc1cd87b9027a1ecc08585ed046e4df40cc42139296047482a86a3041f41b44c541998bd2083205fc3d10f7204f43d985e9021617b411b83b101be08342c180be81bf469c8a08345292e419429f84a10bae0c5c35140bf821602dc34f87b9027a1ecc8d385e90bda08dc2e0820d0ae61284a0f83171202023435b88c70f86166c05f80df0332285a06fc0df13f508361d883f900bf0ec4688898b20b60eac2eb805e823f031c8c6410b821604f43d9811e840f2aac4ff91c30e562af208fc5850762047c1068345040d08360d68420840f146c3cd85e9035a0e741d88b4f07a60894a8b411fa34e41c428d85850f3617a40d6811e821706b40858421027b1ee4038410b8f7217b43fe805b873a4ffc0d68ac30762161428d85e90f661e6c09e92dd044e41c4085940907f21cac18b827f040e3f8402d86fb292e36e2103d3a5252236e2101c57d0af6297a0f9d4d3160507b6944928b03620e020f5c02715f107a62eb860a83cf15f494b40ef94ca09645654029802a00a40b980ee8243048420441e58b0a261c94f939b0c15077e41195131841068e5e881a3187507360ef89f2839723b48c4940883870e3c56341bf87fe0a320d0c01f004d) (ReplayFast.packedGroup 6 0x45616494e70581042e085800513b9042e0078973000e26ba07dc17f1cb60d8c95b40ef876201fc1e98d10817f3bfc78683631c4502de1849142816711543588496810702c487c407f958201fc0138ac1000e2e243fa8082810b0e842c280ad0596450413d927d1fd653742218873272a14cc289407f9582001c03f40839582001c5c4800f174d02068ca83ec80ff003c5c4406f85c201ba03ec8b11172236c80392fa80af015c5f1407b800e281a039c24b249501c622b88a68087161428d81ad0f3a188c31086130086176403891370ae210543e6853b0c16062c854802b08ae188c31085d90a361f1c13a85b880e31f342ec8071073e079429d85f703aa1f3c32e8281191e324462d8cad2652190c1454071850206b4032c79d0709010e0c687cd0a7500c61c58ab68047021470a401986c239f2007c3d100320ec400787ef175e1fcc03d85ed0046010c00c87ef001e00c2021c62700e5008e00c83d30762003c3f78baf28121fcc0328b7680330ecc1d8801900860e6c007807f02f200c200cc00f008601c4018807b0032010c1cd800f0762008c5d7404387a2003c1d88baf0062010c82192af068a01342ae855f07a602da021c00f00e201fc0188b7700f60ec45d783d327fe0ec4a8b816700fa1d743ab92c522ee454c882905500560e940d8804280ff01ec007807f0c4e00c203fc07b00e2003c01883b1175e0e7408e407b801e0ec42f6807b0fde2ebc03f808100620e6c0a482370f6650241d887f30fde020c08f83ef2b72194c306403180622c12041c39b0f3617a428d822f0331020603d81490bda01fc11b800f0fde2ddc1e883b10fde2ebca0487f300cb0ec406f8065255e058a032d05500ca545a03fc00f00f61fbc1d88baf26c60e7403f407b876601ec0078b0480f7003c1d88081076601ec2df801f0bda08dc2e180dd076202cc1cd8145010502ce1e8801f0bda08dc06e800f07622ddc0598345023e4abc09940b7929656e2059d5170eae05ea03dc00f076201ec040c3b3175d01ee1d9807b07a603742c2839d076247d40408137040d02061ce802280f703742df83d30b0a0ec41a2839d017e040c0af4023876609e484a92f7086a0e94059400f801e01ec3f987b9004600c400680b715fe1b1c44d87be80f7017c011800d0aea1ee401880b7123a299457a889480bf008c3dc8031027a2c1c02f822d0f72008c018800d016e1e1c1ce93ff035a15d41d880fb02ee1a9c8ea94d123ce410c4a592b70e9e0484191400f8f72008c018800e80bf05243dc802300620ec4560805f0fe6008c00687b900623f9c48088c7016e534c583405f804600343dc803100f63f9c48089050d0e24c40e6805f0f66469c380859315fd017e011800d1fce240446386870f7200c402f80ee80f701ec0d68421010102de3bb8ac680f7008c00687b9006201ea040c3d1010101ee44d807a8103008c00687b9006217b47f38901120a1a1c463893100f65024380807f046e073406f808d0f7e164c9c2407fa8121ecc3cd85e920e20c5c0d683b107a60824109898b262a4d0203dcac70eee511c0f9405f8f42534c04087771589008e1d880b70736008c02f86270305008e05b807b00450066313839b26fa425421a92f700320d54348868b02a6045203dc39b27fe09e484a843506aa0e94348915880bf01ec1d88ac1004602dc1cd807b00be0ec4085807f12021adc08b817726fa42541aa87b9251a051a085d3ff035a2b0c2c287b9028e548c0858130816f01ec02f83b1169e02dc8a083452b7e410ca4b92af20ca414429f8585009a175c0df8b9507a2377c1e98ea7055234a20a3ca29033a2e5205bc0b707a204bc1d8802300f62d3c5608523028e06fc1e983b1169e1cbc1e195171cfa3a9c3ae875705360a1c7608ec51a523a3c33783410872223c75f904508ca0f9a0a3c3b1035a1614116895903c204c60bb81170d6e2404a7b40b7876201ec56083d100f60ec45a780230bda04c403f8237037e28a448095171cfa3a9c35b875d0536045c7608d2902ee137c05b8273172904c603d83b1169e008c1e98585035a0ec43dc81e12a2e05dc3ab81170d6e2404a0f9197145215ec26f8b8d02622e5208fc45d020501ee0a483b100f60e6c0a3811f03071ee40bcd37d02f1051e1e9802300f60e6c0a34083810605ee9948d1120aa0eb41d2840f07f105161f783b122820e6c142872f0a460f0c0bd808d1e021c7cadc8ecf1da648843488edd030604bc1a1888f1116229482288a9072a0e5c1a383bd02fa05120c1c6a30bae1174099820682f70ec49ce8757008e4e0a0a3c08302f5047e1e9807b073606b42c2950300460ec40f091f5023e09ec09bccdd0bae0df41d286a2823f020c688811f20a9020e3ab869280f70f441e983b1026e008c3dc8083028e01ec1d8818300fa2adc0b390552a2e0e942e2875d06fa0c540b441838eae08920a3c02301060ec408ec22d0412060c82a81ad259e16148fa826d27fe1d6c3a7811d029a0c8a03dc3d3076201ec09bc345255e0994099c40f01270e94adc407b80461fcc09b808301264ffc1d88167211a4b140a3855f026641541d280c70b8a0df403d8a70828f008c3f985c1036e15742b9894b028e507c04687571202545c4638188836f04dc011808301260ec43f987b902ce42348bb915327fe00640999055074a)) (q (ReplayFast.packedGroup 6 0x510208fc10b0e2d03d608580f4822b042c538411182161ea2079c10b02210376085868c814f042c860408f821618ba015c10b0055016e02d83a1014e37341d882790229017e95b8cd906ba396a02dc39d0766071402d80630216071408f81c7045a0ec403f80f300d6344202dc05b01ba016c04783b100fe2ae4002805f1569016e0e283b120ce01ac02d9070838f08b41d88208838b07143f9800f004d07163fd808f001e2ad2047c39d050a0ec483381c5157606fc1d9806b00b70ec4002807f0ffa003ca04805b011e0c5c3c392b6838b0a140df89590d3d06fe00787f30ff607aa029c18f0326014c85141a3a5fa2f7c5f784cd17f9008e01181a306ca447a0d1cec906d639f2086c1a3138204320d1ce131c2a0d6470640238046387a0cdc005000e068c5b08b5f03362d720d1c005000e068c5b041bd80d6049a0dbc37116c9068e003832b26b22c320c6c105197633dc1b08ce6820b04146f28cc4820b0d641b38cee81c70f4c1d8818c811f00140d1406b876200143fe806b0ca61bdc356940880d70ec4047806b07a6063206fc0df1bc60d846eb40df86b20d9c6ed408f800a1ff406f940880d7018c0028495090601ac1d583ad011e1ff42f4908904ba16e2047c5630ace41b2035d25300c6124c24683d3076201ac8ba90630dee18c4082806308be0ec403f808f1d5639e47568ea701c6394c7d18365037d038e07181bf1d5d023e031845f076201fc0de81c505ce3a740478f6f1ed6038c0db408f85ce0a640478e411c8a038c0df408f80820d940df825b011e3dea0e2ce83076201fc73e81c50e863a120e2cbd31c1a0da48ab41bd837a3cb47148f311e3e3cac3a181de837b0b9c7b48e3d1eea3dcc1b281b78e862f4a082c005020a1ecc3fe410582160ec498a804b24a6018c24a83d3026207240db406b87620dec948810b0d5e018c24a83d307620dec929806b02620724082804b262a06de95d906d002209d2082d253092600140db800d016641b41d38e25038902ce6709125190901ae929806309260f4c1d8807f038e0724035851b00024c5400682e7037901ae08586af00c6120c24a81050d5a124c24683b1026202cc06483a703f601ac025811b257501ae085925300c60ec403f8131000a38945e9833106460c7c084814d00d607742f889f5140228c42558a0e83930ec464a807e81bb037401341c787620dec94841c597a2037456341bf8c8a0104150841b243255120dbc5d7252214fa0c6c98b00fd041693f8219042a424a080cdb51e463a5c1ac835b0201040e0818f6f06b23d9a081c36706c23d8a080ce2105d235ea072cf0301560bac1788b6a818b09ac75340bb86c63b22057c0af1b8e05242928f60815f0bac178915081573e346dd40638762018c00283b3015d024e0498f02810b02140558fab06c63f32055c08506d20d6c7dd409380f20d747d28ded05d23df203ccf851bb20ba47b2406387a6416c1e88ec5076201fc1e9807900c6416c049865724be56e470d83a506b63aea049c3b100fe0f4c03c905b1dca0da41ae8e1b1d76024c03180510762539ca4b83b307a20f4c8a08005020646bc8b88105211a029c80894790a220c8c39587fc810b39cc72c835d1cc101e682d83b107662f4c94c83d31d62416c0318bd3010a0f4c1e880ab00f202ec07282bd018903961e983b107664f22062c3b100fe0ecc5e9929900c6416c67d94e720a203149d88a8301ca297203cc3d307a20ec403f83b3253237ac15e94e72762077403c40ab876201fc82d808507a656e45e9905b010a02ac1e983b107664a646cf40bb876201fc1988a2f01ca2802055cbd30e8619e41d8807f0662416c031808507a60ecc94c89c91db20c6451a8df5000a05848858cdd01563a4c28884a3017502161d883b301b22f0c03182652442193406a8bd32532093c00287fd17822f4c00283b109ba04040c689010bde079c9128a87179a02145dd418d91aa231c8f787c282032f4c26e83b100fe0ecc08089011112235417d82fd08e60b343cc844d29762f22080cbd309ba0ec41d980050bde4a949128bbd0afa2f3c0428a8881b300145e84063a0b603bc82d80d917a60f4403183b100fe0f4c0df80d5076201fc1d99299211a01e49d785c520a901e60028a8514ba2a0c54484dd020201e2031c0d920b62f4c1e883b107664a6403140d9a0b600141d883b301b20634057c00f015d06361d8807f031a0f440db418d87a23c9206cc0d920b60ec403f8389031a040c11681bfa0aa0c0c2e281dc81b3416c1d8807f07a634441d8807f20b60f440e280d9074a06fc1e9908d1c1a0d6c73d41c5a0b6070e1e983b120aa01fa0dfd05b076201fc66c80d907a639f20dbd33b01b30e9406c419d86d24ada0ccc36706d639820c6d05b01dd06266588cc305d632d206cc189060606340cc82f901b2372a0cccf8506b23e3a0c6c2f31e5106260e48f22830732cc8eb8c6882f70bcc17c8fa506c23e120bcc179038e0d8417a8dc882f337b417a8dd482cf2d9c69f90d50462378c1b08da882c73c5479b835d1e41057e6838db482a73cf417b8db282933d6c6e041479e8e3e643048fa0828b1bac03f4131823e04c44d5413d9fce42642054137835a0e1a099c3f717b504c6003896e823f001400789d8823b14d424c4117876a01fa00dc007158d0046085801b0021) (q (ReplayFast.packedGroup 6 0x356a075c63f053200e416983c51f5d02de31f829925de21bc8238039025e0b4c00380eb101e3af42348dff02ae3ed2001c045023e4714140835906ce00141c48e25043642745b381030532000c07c80f1016e04bc07f8dff029e3af207fc843124d02de73b8fdd2aee02dc6ff86850352211410b81cf1ab503c61c48e2505022d9c84e821b000a04c4397874110063ed43d9830d016e0ebc078815d02e2046a07cc36706b2011408f91c507122d9c10d81030532000c07c86a9213a18fc08287b90d9e1d047da87c70fa2032407f815d1d7903e631f891f1246413c5a680c125e237fc9518d5a80070114002836706b20a041c480f9016e117c08f91c50436040c3548b67053218fc08b830d10061cbc368814b1246000c5a68d30816f08ec75e404586b20d9c1c48105008a42745b382f505ce3eec7b382cf016d06362ec8272808b0d641b38389008a3e1a06fc0df06ce0d6467840df998e0d7465c40b581be0a9a033ccf906c232f2022c2f301bd01067878041023e01145b3921d05e6031c6eb4045823e3c3c674818d1c4a2d9c90e82f30756375c1d6906d001501067d68f0f0c8638940988fab050e3e9c020846521aa0b0c491881d169a41144498fdf058e0f8c1428d55083201141578e9116ce019ca128741016a04bc0e781e106820a6e003803115610a1e86a8fab1f5a3c3c3218b670e820a1c14d8dd70436040c3548ff5123e248c8278b4d1fbe000c16a429b88d24bbc81f82c2850f2d9c7878285050e0a7414d8e911f5235543378438855f119402082af058711b43a08f7e855f248c5a68fdf050e3dfa0becc8f193a0d6464d40b180362a840be80b0854f369c1ae8db0854334e41538d34853f073c11e427d836a0e1a134c1d503a205aa109c213141502fe05f82691c8e0d84729426986be3d620cdc01b03360822052c0a508b6387a109c0311431006676480191d6d03b601d82811a6e1494464883101da001c1958bf484132d940188aa8840b122423d4181800a4c720a2c373063d047e08f874f02620a041028213028a0602101c2031c563cdc1b48f208407080c73883671cbd080e1b2836b1f8d07ae3cd838683cb0aa414f41a5800a0a04403419f833e3cdc78a83631c55067e0cf8fb506be39c20d1c31b0705067e1b0836b1cad060600288010287029c844413d80364d64195411f8502049a07ac005034600c407a8c47165a132c59c40f5800a047c07a84cd1655047e27184d1165103d60028b3700622fba06ccc8d18f60d7c64c40b1955e027e0188ace8107344c699407786d2050a034d4090f360abc6574031813e001c00d8031010600c403493750786001440381170962001c55b807715e500c60349363006201a40038131160e2c141dd80b1022e0f2419681e5140d00c61e180050f7200c44034083956e0e2c06c403180621ee4002848080630f0c3dc80a1006201a41cf81ad0416001c09894090f361c743a78ac308561c0413e894b023e0d4c104820f01ea0692018c007003600c4003808326ea2c1a03bcfe71a3a0b0a034c069000e2bcc03b8007003604f45314077800e006c0028a6115de067c03b9525022e2bea03bc01b000a067c1c6840b030215e4425901b116a0cbc1e38c470776001c002937515f901a604f82c526ea01dc3dc83c300d101de0f5826900360e34041800716120f0c03b41eb84d2006c1c68007078604c400281170f5a0b143f5849d052a469c73a944903d61cac45c8537200e0a8410142c5803609a41c680d8858753cc00d42118d62194410840d9800e020c583401b81b2006c0078bb885670014a7c42af835a4c3a151c32f022d0a861508ae9099a2b62150c4e309a22b52101c203069902be6e38fa505e2375203ccf5500f20bc46e44099815e02620ffc6370836197ca644059893a003c02c417985ca07fa03fc17900fd0a26172828885170b9495f407380e601fa103c2e5040d0a0ea75807e85030ec403f40b985ca02e213fc2e5181909ee172837a84f30b9475c427785ca463213ac2e522e109ce172919084e30b94885426d85ca558a135c2e516f5099617292ba84c30b94a73425f85ca195a12ec2e52469096e1728cfa84b30b9466e414d85ca053212bc2e51e150956172834a82db0b940b64033806601fa128c2e5292d0936172905084934bd403f41ef85ca07ba0ebc2e503ad090e1729064847f0b94910423785ca497211ac2e5273908ce17293c281eb03d403f423185ca4c8a117c2e523f108b617292ae84530b94846400b85ca002a113c30f00fd089612f807e84470b94824421d861601fa10dc30500fd086617f807e842b0b7c03f42138dba01fa108c2e50df9083e189807e8413098403f42058dce01fa078c0f100fd03e607c807e83ff463498a8e070bae03220d5c49b03fe06ac1028b41001e2c92102c01f004e007c111844e835707fc24d81ab0fea30020ffc49b159e003c0028af683fb3e7c726836b1e0d07ce1158af283e33acc45f41ed81ee03ca081c1031de23bf41ae8ef282f70d74744417987620b940038b610676007c8e7410b82f605e2037c10b00dd01ce085807283d7042c3d741e7821610b20f2c10b0505070608581c081b7042c06d41e1821608720efc10b1221077608585f0839b042c815411b8216046a06bc10b01ad0726085821a838f042c34741c58216) (ReplayFast.packedGroup 6 0x6440028281007a14842b281010136025c0ef823a812f001408f809c805716c42d68521012e0554069802a82030a0411e809c815b155c2b084450c9a110401e800d048e00140808281023e08640568111822e201a080c64d0ac61594111824d04b63bac1c240f781d632241b48cfc81db1af417b80eb190a0da467240e398c631dc1b18c6e81bb322467e836319d502b63a98689089102766338ca7194211ac076400d8ac2155c00681870889003600685610aae0af421f815b12760872006c2470a3614842b0855701c6140427e80f701ba0134929825f051608fc3268445013a02b40158195018e0004080800d047a0362080c29305d602ca06ec0f701c613f427f82470b5a147c2b0859f0aae127c11a8233045a011c2228eeb01ba1b7c035880681db146c6338ca1195631ec05e80ec81ef16b42cf821d023e127a071c5ad0ac2167c2ab84970932110421f8231044d036606c925301c50366646801b262a028406c8c7b074a0dac0468cab0fa6329a071c301011a329a05ccf0f19720042022c01902fa01140bd8010802f0a041e9898b0172016c00b83d107a6006c1408c9522ae008c025818f02e600641ae80108173005c0e183d107a6006c14080e31276095c24a8493004609dc956860b0d09005e14083b303860f44035875b07a6006c32792930f161e1c90280b9002e04441d785b503f603dc09f811d020104fe2d58265021903de140805b1316043407b818e827349dc57c411b801e311a037c1e5054100a6125806e804300840144119823206ca088c131022102066dc820e802f07bc08f40158262046a009c013002e00540404135842a0732095cae7099e2b5a092c1391d5a37cc09a8d2a807300e48cd41239a2a0ba468041139f6e35647d88f851f72043c6fe402d805a090c3e693a50712425200fcad1003e2ffa016c02d2105022e120887d115e21ec413866500ba18dc20f86090d024ef404541059aa23e647a38fa1028e03848ad41039c9638c41558e4e81ff0aac63540f998ae31642dc402d87a200b2078c9c900b100b684183d304be00b40628ec481d731c466f8cf280930cbc198804881833f2c0878e00805b1f4c121802d01724e243b28787040e157c05083cf20ed02e63e981ef0bae1e1a016c7d304860a1411b802d227e097c9c4828904f6028422f872f02da1d6c1e894ed1d823afc76381ff1d8502de17581530292370c1558d04816b08ecadc407f85725702030c18d04d501560bc893a809328fc00f8a028067001c1c68a628023000c1c48e250066004402a804902b239ea02ac0b500aa00440198003000a0e24712815f06fa39ec18a84a51b7d01561c48003002238940e78e7a807304ac0db40118712000c00881631a6600cc78e8e25020a2d9c1528141007201fc84e80611e32396c3a08303016a02843d683ab01723c4478983c500aa0b1a05ac00307a639ea030c0b500c208a205ac2a508be124c7898641006a10741f188c910520e646fc82551cf501fe1c481631a662d9c0a082a502be059418a83191dd23c6c02e86670e762064788888b078a0d0a01cc0390712000c00881631a662d9c0a082a500663c747128105009202d40af8dd1075601fc05b8f1324b214c43e78210816f119c08982cb143501fe1d5802f0e5e050422f86e901420f0c1d6847f1e26190420e83e300ab41d42564039871200cc7128039009309dc49d8e070d0a031c7f081e90246396a01cc3890066000c6e887cf037900461c481051c4a00cc00880b500722b7c1c481051c4a00cc008800302be37441d583ad040900e61c481051c4a00cc0088039000637440b083d300661f3c0504011826201240ae801100aa0c0c1148e5b00c3016c0fb4055891611f424681dd1cb605c41d685b8809309dc49d8e070d0a121c0f44039871200cc0d8838902be396c84e848d04e900ce0018f1d000a0e24712811f1e3218ec01c80b504362d9c08180550e5e1d0439a873f02c63c6c78b82451e2600cc69980350092223c4459045209e03046fc815120be12bc22f844680931cfc78b82451e2634cc01a82a50e6a3c6c14083891cf6057411e81b900920c6c6fc80c1026a4c9a024c2810582080403f8ab280670a04019804880ab0e2401c80b50436040c5b38e2500063c7408f8f190c760a04002805507160a946998061068204bc02440618d52222c446904f11f603043688b591bf101561c4821b02062d9c78e811f1e3218ec7128055103a224c05b833c80ab047c78c8055025e0cfcaa5888a80ab047c78c86a905020014368845f1cee37e442280f08073047c06a8039041d012614f8e7a8073000c08f8f1905023c7400283891c4a2d9c03080391e36012478b805501d620744498341025e04ec078ce7b053e34ca075c6a51e3a18ec71286d1024a117c2348f13122a058a02ac38916ce001c018838d1cf6126c3ae8163027e2ac45318221140d012602a88af1126012405bc3c51e2100e61c48b67000600e2030c38916ce000c08f8f190e6a3c6c01cc039051e0c5c7744039863237e418b8f111dd20f14030400387120d9c1ac8045023e471431f8003016a00e405b80eb1ece2d9c14c873525de3ef443788690632411c4468dff101e001c40a40eb823e0b3410740b78712000c05a8045023e47141ac83671c4a3e1c14080b701d6001409d8ebd053e)))) (q (q (ReplayFast.packedGroup 6 0x39b201bc01b043238dc10e8067017a047c04282bd105600dc054813f06d20d6c6ad8fb3054a04ec0dd898701120ac402e8f4c8153006c10e8067006e047c04282191c6e1aa405e82bd015227ac7c88fc3027603a422f846904de2892054c037017a0af400d83631efe3e9c6aa898702760a14051c0e7000e4bb204fc041001e006c05b80a104c208fc01687cf008a0e9404dc08500ce0bdc09f8b8a808b00b404d801a8083003c00d828107a2010402283a50122098411f802d01373c0c01f810281230e9400b4087833a05fa022c04107a20f4c140801b008a41bc0168087002e031c086804b04ee00540b78ac2810f0a0401680ee808b01041e883d30502003c00d804504c208fc042806705ee04fc4db40678186278a022c01b07a20112020c3b307a21d5c035402781be019a007c01b0c9a191c32480a9001e0a0400b83a51c4a059c2078303213a031c1ff845100b6064a00cc2390021003e02081ad0032003c00380a90c961924326801b000a008c043823b0d3a02443ae87510406052c3f58f95004e2c9c09e935928cd0246003814701362c9a043c0a9001e072c0d040418032003c00380a90c921934002801f803e052200cc00f01521924323864d0036001402080870472053c008c01901723a241ac80df0021021e0da81a108021e6c099404182ee003c003864b0c92185c30a813100821d440e3814b0fa21fac3058027034202448e68b268083003c0028805100e12c4071822a801f02a4323864d000a2b440188ab1013e01040078805100e10042588477074a0202007c041013e05dc0028af915a202a432586490c9a185c30a813100361d440e386910296015c55b87d10fd6182c09491e115c653b423b8b67064e0ccc124800e8083027c5688031156206d4054864b0c92191c32686170c2a04c400d803303261ccc051875d0ea2071c348814b258e2adc3dc90a3010e15740838d631a6a04cc1b08040814706d40028805204204cc200409f8152001404f80a302a62012051c00515f202a432586490c8e193430b86150262006c3ae8751038e080c0a5805709961f4426b8aeb1ff62b8a04fcad100622ac40028af90152192c324864d0c2e1854098801b0cf2027c3ae8751038e080c0a5805709ca132c3f5800f01ae2baa04fc0311562001457c8805013e051c53986a102521c0450385750b7a0ce409c80a282a7192432681cb0293006c0028239004504ce829894b010102a6324864d0c2e185409883d10292054c07180a90eba1d440e3814b0fd62b440718031073e006c002805715f22adc55881330d42003a099c33309ca07f40e88eac81530e241e8814901c6054c002809f02aa00c457c8ab10aea04cc054415595a2038e00d8005000e007c0718b2682a705241e88389003600141d1869102a6001c0c285c9003e2c9c5ff81a7151d054e00283d1100e0e24002849d15f22b44151932a82930f4432586490c8e1934002812902920e8c34882b5100e1f440a9414987a204a432586490292182c3a887d1029504a60948af282a714fc8078a6b029f0e94829808082970014a048800829300144028807096207ca04fc09f0355011614083d30089019e0338ce8828f001429f8f950bae018c403414385d63be205cc36706ba02e209fc13f06d20d6c7c3413f9ca60d747234103815e0da407ccd7f1c6903662eb820681573c0c0498b6b05d63dc405540c38186376c1ad8de281870da41b18dd6816b02d41b181031a2d02d67c08f411a8e0aac7c1404f9f4a39441b18f84807f44fc016801b009e02d46bf82eb2302379c6f6803f06d23c0c03f8d0b06e636dc148808b1bd602de15d824c816b00b4027913f003637146e38d7d06c60da46dd8f0300fe02d41268373016d02d615d82ad016d013e00d82e905ee013a04dc01b000a038c1154099883e026a027cf7d0132390c128804f1e060d747b281731d42014489f8e2f032e074c0f490a315be016c050404fa27e3ddc03f804f1a89026689f8f7706d20d8c7b68f6500fe3514027824d1ef20dcc80481f11e7d013e01d828505760ab47bc808b1e7d012605087cd0bd202843d680050132012411d905501b209b412e404981421eb404c893b0fd6176c2f4805500360014105837f03f2030c117813f04ba013c848860b03564adc0bf804906d632cc78280ad175a149407c8f068133001405a81f9013204fe002823d1a99026605087eb000a02d41058081227e09e484881ab03a2012404c81f2819b03340618080826f04540f540e3a6b22ffa007c00f1411034e071803101a504760fa818e82031eb400d8cf519e63c943e687d11f9a06641b08fab074a05cc1d382ed03ae018495681e9209903fe198832f148503e623c8a510456135457340f784960b8c0a140ed8aba15ac220912a81d746046c340e3801e2912070c1370745034e0078a14815b001449d80a1047609fc9a8409d801e29140038a0881371994341841f122e246c46088271b1e0384212407b8c6e18d43198fd4801f026c03d800f1485026e00287d7004e2812015c01b0b6216bc2d6859f18e6038c07c8c7506e603fa006c00d227e045c006851b239644fc10e85ad0b3e0a0c0d2400d801a00f40568047005608dc11a807f0036025e07580f701da318c1b48c768057091c00680ad008e15842ab82bd087e08640158001023e) (ReplayFast.packedGroup 6 0xee0058039874a0232017c7cf1a2200ec00387cd0f9e002c01c801b227e09441428041074a36746d08d931b320d74062807f055a340c0178d8c80830234005403b800e1f343e7800b007201040468251050a44fc17b801b074a3a9475a8eaf1d560d7401d80c500fe0ab4693808b1d1901063e78d10807300e417b801b011a0e941eb8eb506c63a9201cc08d00360e946d08d9306c635e201bc01b1b620db46bd8363074a369a01ac00b05ea0bbc00d824f0f9e1f344fc83a51d4100ce01980351f760d7c739403586d60d8472c40339e7638b41b18f188007006c3e787cd19da040400180b91e750066904860b18b9002e00c87cf0f8e1f443e6801b1dca32a46538e8706d60d8470d8ebb074a21b40648477003a002c297948a803b11dc305905280331f3c3e387d10f9a001c89f8019050a3b746548ca71da601ec0198ec505720ab46978e93006a013400e812f2816117c30440359a5e02646cf40339dca44fc00d836906ba386c75d805102e619fa017c0350115007601a841f04a500663e78007003a006476e401d851657047588d9f027634ba00cc28b2b8209443e787cd000e006c00e83a5005e0dcc00c402f9e06007e03b8ee4803b0a2cae08251227e0ecc3e787cd003603ac00e801f010a456c74983772126013c01f82a9062a09c4109401f9faa39ac1b18fb0803b35cc68f83631ab10066046886d096e3b746cf8e93227e1f54438400f80da3a9c7638e990d563652006cf051e5e0bac77b4007801a1d440038019074a0512006c041000a201c08b8041000a201c3e888050f664c140938007003200340078131074a0e9c024801d281219a44178d25056a023c18e811901020d5c0ee84b2803b0e9402480050ac61e9c417839f010241540128238800f010400280370eae0074020800f0262001c3d987eb01420a540178064800f01cc3ab87510eba00e400f8033003a00640068041001e001440087d10f8e034c002823b003602940ea89f9024a033404480710106010c003805480e304c4038808e811309dc6884071842a16a403840838d160824021833300a901ce019801d00320104007800500e620043e380830d1619bc33580e0810704c404781f91d2901c6098801b042a083c22494fd064603249388e7700e202fc0a0819e80e71fac0508295005e0c32038c0831a26356c1b58d188073007c019801d00320034020800f0262006c00283a3047a0ad405287330d0a00e43ae868b011e24a409880db025a46142b681c1070d00e60208005006d007e0028041003e00de40287b3006600da00fc0410ea2007c3f5814a803f1d74019801d00320034020800f0036001440087d10072007c1d18239057e1a540b580a501aa05dc14d805715a22ffc593857b23fd007e007804100320074019875d000a20043e8803900e2075413481d1009605a414d8131003e0152038c53b00cf0a6c02acad101c62fe201cc5eb026200e41d182b50d16023c0fc827d0ac603f201cc131062100ce00e8041001e04c40028625211620043e38070803f062c090401d8082001483787cd0eca533a00cc019003a1da4837401d8082001400e880710021d44a04401d8f8e1f3c00c800d0082007400f8117074a006c04380550101007e2f58066803b00743e78019001a045c1d28cd8803b006400680410072007c0199311003600740d0814880674c44039401f807200640068041003600149b18033003e01ce0b98dab25ed00e6020800f007201cc3f5828c80e71f1c3e887cf00320034020800f0262006c00288050ea2045c1d283a71aea021c040931508ee182c02181d7011e169c35d40198112006408b4071839a1daa00cc01b01121f3400680190f9e017a032d08b052a1f7c6579111011d00863ef80f68033010401080890fa2006c00687cd004e1f1c1718e250f9e003c098800502ce015484e8029003201c40e6838080531a840fa80288043003404487cd0f8e1f44020800f013e1dac00d8e2502620854047866f00ca00849dd81ad00ba01ca04fc13102690226020800f02620014050880710021d443d98089042a029c3f440898082001440088070f66028408f800f0262022486740198036001400c4089814e0ebc2da8710810f021c66c407380a60522038c131003642740e440678036001411d8cad191e0d9c64e405d835e06a43be402f80e60e94845400d801a261c04f82bd0082003c002802f0eba1d44076811721122002006c0050082003404f8117100100760198ad0801b50243f38751013e089415d82b1003a087408f82bd00820014403820d0f9a1f4400683850262157c2b68115035a11049458071239500360078131281219a42f4809f008200143a888070fa2083400687e70f660894158821907ca045402e85b901960c7202ec0cf063900de0078131038900be0028110803b0074028951f0562003c99a837c803b010401782bb074606b400e87510296027c08b401d85761a7c00682bb260a0072017c09f0082001408b802f1f9e533a017c21d023e086415e801b00ce021471b80bd0d524c6c4418885110e413c8228825208e207401b805d1a36398c724802f02761b540748e5d08be11a41378e5e80bb006c08f8085043238dc354821d00ce02f415e813f00ba0d7468c82a5005e04ec051405d93d600bc09d80e908be11a42358a2504de)) (q (ReplayFast.packedGroup 5 0x17ac0fc80c903cd00861d9800500160e7c11c4009a27e00e401f8045015e01fc1b9800904ce18ec1788f5b1e7a3d746a08297013100260828dd280030004127803d004200fc0048ce2804300f42ab80050516013412a90d904760dbc11c40018002006c04092b7262a05fc1b58cc105d632ca001c7cf0f9a006c01083a500064c5401e810b0305000e1d9800b00420e943e787c70fa21f340038003004e094401781d12129009e1d583a50036001401781cf03a2059c013909d05962d9c030803504ca075c17a806f088600a4305819a805f001411c81f500764282001c3b3001600841d287cf0fa21f3400380050066000c0c081d1005e4282019c3a5003644fc1288051006e073c1fa8315062e044c02081d106ba00ca020cfa51fb23f547058d73021e3f6a019c0331f8100de002811d047100ce7e48f8f039e0fd46b08315062e0302010c033074a093c3e787d10f9a001c00d80370042002406e40218066006c3e687cf074a00dc04d83ab07661f1c3e88131008217a42dc80d10042013c1568263026d013e03483a2808300cc00d87cd0f9e0e9401b809b227e3e5400583b3000e0eac1d2913f003601fc03381a115a20acc110821f013a0c54196804f016a3e8c7cd8d5305563d2201bc3ab0f9a00cc89f8f9500160ecc0988005018e0a2c026830104aa079c37282388067002c1d987cf0f8e1f443e6800700360e941d580bf00660bd417b8cb7190200dc0eb865b0082016407f873f0e82057479940418756002c1d987cf0f9a04c40038005008208ec0ae875f1aea37ba020c00529f2088410f80ad293900ee2af8052805f157c02e402b81ca3c0c055835d05ee02ba005c00b005d00262d6851b0036060c89f849f007a025c03f802b05ee02cc0048ce08073006c01f80af00f20d8c07c4035a62a012c3b98487003100462328143086d002e3e887c7001600d401c808d00760ecc3e787cd0262001c00d83ab00823a146468c8f014a004413581d70ee6233c0f6865b1d023a0c20d873d00aa01641d181ad1aea0fc40d180da80ab0ecc003805524b603d202ad26100ad0106005808d07561f443e3803900760ecc3e787cd0262001c89f823f051646bc3098615119e010498a8055012a07740b7806507e20c5c18c816905720df2032c00b011a1f3c00380f1062e07ac39640558ee6141c64b8ca50e7e0162020c04d051646bc89f83ab00360104032805502d21dcc6558c9906c631ea032cc9b18fa0d8c6564055857209641be40439d6e02ec70a4041826203cc1d5814d0632054409089c907e2110c0ba80b101ea386201dc00b0f9a006c017803b011a031c13b825d0149) (q (ReplayFast.packedGroup 4 0x400d801100d61d6c3a7872f002600b4929822d046a00341428047074a0de400783691c2235e47078e1d02460024355401380464a4c086401180060f441e9828100360044048810c8023006c016800d074a023400f8f00801b010c0068e1f06b63af2006c35d06d2384a005c00b001a0bdc0628d9306ba3682006cebb1dca0d74762400b9d6a28847534009828204ec6c240038002001420888068003045c001800b07661f3c3e387d10f9a001c00d80010012020400e800d01f6012c0c0825521b100363e687d10f8e1f3c1d98003000e002c0008009003a4adc040801b074e00840bf836b004a14ec00c81d900360dac0408005001a1494009823b00ea05740188443056e2fd45ee813d09ae004479a401383b60e24002821f044204241178049015a24ec04e80130342434415b8aef02562b9c03e9370804b000c3e78009001602041d980050472009411e402183a2414a00ed2b70102006c043805f19b20e9c00e8367003306240eb40098006002c3e787c70fa21f3400d913f0012014400c8021005207440134029a82a38ba013c279295200ac049402180121f343e8913f00a2006400187c7003a0eba004c0070f9a1f443e783b30016000c00087c702620014004828b009a0954013823b047205640e4802126fa078a013c04d0262) (ReplayFast.packedGroup 2 0x180090122000c004801707a20004008806b07a6001c002811b21b62722004c00900060a041e88001002201ac1e9800b00a2000c140802d227e0f44008806307a6003c13b801500b605cc0064011837e000a007c68503d2381a005c02d003656e41d2800a801b064c20780d88013000c1e883d30502)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33892 : (runProg 6 (evenMask 217) (s33892,get4 s33892 0) p33892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h60 h64 h78 h87 h88 h90 h91 h93 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u29 := (R u93 Z1466 93)
  have u95 := (R u93 (R u91 (R u87 Z1609 87) 91) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R Z3313 u124 124) 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z693 u16 16),(R (R Z4755 u78 78) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1782,(R (R Z5783 u60 60) u124 124),Z1782,Z1782⟩,⟨Z2483,Z7133,Z2483,Z2483⟩⟩,⟨⟨Z158,Z3519,Z158,Z158⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4982 u90 90),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1976,Z6176,Z1976,Z1976⟩,⟨Z2651,(R Z7300 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z296,Z3759,Z296,Z296⟩,⟨Z1127,(R Z5188 u78 78),Z1127,Z1127⟩,⟨Z2088,Z6714,Z2088,Z2088⟩,⟨Z2787,(R Z7424 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z475,(R (R Z4243 u60 60) u124 124),Z475,Z475⟩,⟨(R (R u91 Z1409 91) u95 95),(R Z5439 u90 90),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u107 Z2269 107),Z6906,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2978,(R Z7636 u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3339,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,(R Z4800 u90 90),Z808,Z808⟩,⟨Z1856,(R (R Z5832 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2513 113),Z7189,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z181,Z3581,Z181,Z181⟩,⟨Z1004,(R (R Z5051 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1995,(R Z6266 u16 16),Z1995,Z1995⟩,⟨(R Z2680 u124 124),(R Z7328 u16 16),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3811,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5245 u90 90),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6762,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2823 87),Z7447,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z521 43),Z4559,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1456,Z5495,Z1456,Z1456⟩,⟨(R u109 Z2315 109),(R Z6930 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3108 45),(R Z7678 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4864,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,Z5859,Z1885,Z1885⟩,⟨(R u49 Z2530 49),Z7222,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1036 u88 88),(R (R (R Z5099 u60 60) u78 78) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2049,Z6334,Z2049,Z2049⟩,⟨Z2745,(R Z7356 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,⟨(R Z1225 u23 23),Z5303,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u43 Z2210 43),(R Z6806 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2856,(R Z7501 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4640 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z5629 u60 60) u90 90) u124 124),(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z1598 u23 23) u27 27) u29 29)⟩,⟨(R u45 Z2332 45),Z6964,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7750,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,(R Z4916 u78 78),Z922,Z922⟩,⟨Z1950,Z6008,Z1950,Z1950⟩,⟨(R u49 Z2577 49),Z7253,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z263,Z3684,Z263,Z263⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5168 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2065,(R Z6466 u88 88),Z2065,Z2065⟩,⟨Z2770,(R Z7390 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4037 u60 60) u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1316,Z5377,Z1316,Z1316⟩,⟨(R u107 Z2232 107),Z6844,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2893,(R Z7576 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z614,(R (R Z4711 u60 60) u124 124),Z614,Z614⟩,⟨Z1743,Z5757,Z1743,Z1743⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6997,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4767 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1802 43),(R (R Z5799 u60 60) u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2495 49),Z7164,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z162,Z3528,Z162,Z162⟩,⟨Z991,(R Z4989 u90 90),Z991,Z991⟩,⟨Z1983,Z6218,Z1983,Z1983⟩,⟨Z2660,(R Z7305 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨Z1131,(R Z5192 u78 78),Z1131,Z1131⟩,⟨Z2092,Z6725,Z2092,Z2092⟩,⟨Z2795,(R Z7429 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z485,Z4338,Z485,Z485⟩,⟨Z1413,(R (R Z5470 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u107 Z2275 107),Z6915,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7644 u88 88) u95 95),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,(R (R Z4810 u60 60) u124 124),Z812,Z812⟩,⟨Z1863,Z5837,Z1863,Z1863⟩,⟨(R u113 Z2517 113),Z7195,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,Z3606,Z185,Z185⟩,⟨Z1008,(R Z5057 u78 78),Z1008,Z1008⟩,⟨Z2020,(R Z6280 u16 16),Z2020,Z2020⟩,⟨(R u49 Z2688 49),(R (R (R Z7335 u16 16) u88 88) u95 95),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3821,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1213,Z5278,Z1213,Z1213⟩,⟨Z2177,(R Z6769 u16 16),Z2177,Z2177⟩,⟨(R u87 Z2832 87),(R Z7464 u95 95),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4577 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u94 (R u93 Z1499 93) 94),(R (R Z5503 u60 60) u124 124),(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,⟨(R u109 Z2320 109),Z6936,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3137 109),Z7692,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3433,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4873 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,Z5864,Z1889,Z1889⟩,⟨(R u113 Z2550 113),(R Z7228 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),(R (R Z5125 u78 78) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2053,Z6350,Z2053,Z2053⟩,⟨Z2750,(R Z7360 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R Z378 u16 16),Z3875,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1275 u27 27) u29 29),(R (R Z5310 u60 60) u124 124),(R (R Z1275 u27 27) u29 29),(R (R Z1275 u27 27) u29 29)⟩,⟨(R u43 Z2217 43),(R Z6819 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2865 u64 64),(R Z7510 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z593,(R (R Z4664 u60 60) u124 124),Z593,Z593⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5636 u90 90),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),(R Z6971 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u94 Z3193 94),Z7759,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,Z4936,Z932,Z932⟩,⟨Z1959,Z6042,Z1959,Z1959⟩,⟨(R u113 Z2602 113),Z7272,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,Z3708,Z270,Z270⟩,⟨Z1098,(R Z5173 u78 78),Z1098,Z1098⟩,⟨Z2069,Z6496,Z2069,Z2069⟩,⟨Z2774,Z7400,Z2774,Z2774⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4110 u60 60) u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1323,(R (R Z5387 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u107 Z2237 107),Z6863,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),Z7590,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,(R (R Z4723 u60 60) u124 124),Z618,Z618⟩,⟨Z1768,(R (R Z5765 u60 60) u124 124),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7025,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z748 u16 16),(R (R Z4781 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5811 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2505 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z167,Z3550,Z167,Z167⟩,⟨Z995,(R (R Z5026 u60 60) u124 124),Z995,Z995⟩,⟨Z1987,(R Z6240 u16 16),Z1987,Z1987⟩,⟨Z2667,(R Z7315 u16 16),Z2667,Z2667⟩⟩,⟨⟨Z328,Z3773,Z328,Z328⟩,⟨(R u94 Z1141 94),Z5214,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2096,Z6745,Z2096,Z2096⟩,⟨Z2815,(R Z7436 u95 95),Z2815,Z2815⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4360 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1430,Z5483,Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R (R Z6920 u16 16) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3011 43),(R Z7650 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z822,(R Z4833 u90 90),Z822,Z822⟩,⟨Z1873,(R (R Z5847 u60 60) u124 124),Z1873,Z1873⟩,⟨Z2522,(R Z7203 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z189,Z3614,Z189,Z189⟩,⟨Z1019,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1019,Z1019⟩,⟨Z2034,Z6300,Z2034,Z2034⟩,⟨(R u113 Z2713 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,Z3829,Z354,Z354⟩,⟨Z1217,Z5288,Z1217,Z1217⟩,⟨Z2199,(R Z6776 u16 16),Z2199,Z2199⟩,⟨Z2841,Z7472,Z2841,Z2841⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4582,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u94 (R u93 Z1547 93) 94),(R (R Z5507 u60 60) u124 124),(R u94 (R u93 Z1547 93) 94),(R u94 (R u93 Z1547 93) 94)⟩,⟨(R u109 Z2324 109),Z6944,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3145 109),Z7714,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,(R (R Z4891 u60 60) u124 124),Z894,Z894⟩,⟨(R u45 Z1905 45),(R (R Z5870 u60 60) u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2554 113),(R Z7234 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3660,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R (R Z5154 u60 60) u78 78) u124 124),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2057,(R Z6418 u95 95),Z2057,Z2057⟩,⟨Z2757,(R Z7377 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z383,Z3879,Z383,Z383⟩,⟨(R (R Z1280 u27 27) u29 29),(R Z5342 u90 90),(R (R Z1280 u27 27) u29 29),(R (R Z1280 u27 27) u29 29)⟩,⟨(R u43 Z2223 43),(R Z6825 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z2871 128),Z7529,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z603,(R (R Z4682 u60 60) u124 124),Z603,Z603⟩,⟨(R u128 (R u94 Z1664 94) 128),(R (R (R Z5644 u60 60) u90 90) u124 124),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u109 Z2356 109),(R Z6977 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u94 Z3200 94) 128),(R Z7806 u95 95),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z141,Z141⟩,⟨(R (R Z957 u23 23) u27 27),Z4957,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1966,Z6062,Z1966,Z1966⟩,⟨(R u113 Z2613 113),Z7281,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z276,Z3716,Z276,Z276⟩,⟨Z1105,(R Z5179 u78 78),Z1105,Z1105⟩,⟨Z2079,Z6528,Z2079,Z2079⟩,⟨Z2779,Z7412,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1333 u30 30),(R (R Z5405 u60 60) u124 124),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2241 107),Z6872,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2953,(R Z7608 u95 95),Z2953,Z2953⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4728 u60 60) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1772,Z5770,Z1772,Z1772⟩,⟨(R Z2457 u16 16),(R (R Z7056 u16 16) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z773 u95 95),Z4789,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1837,(R (R Z5825 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R Z7182 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z175,Z3557,Z175,Z175⟩,⟨Z1000,Z5034,Z1000,Z1000⟩,⟨Z1991,(R Z6250 u16 16),Z1991,Z1991⟩,⟨(R Z2676 u124 124),(R Z7322 u16 16),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u87 Z332 87),Z3795,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1190 87),Z5220,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6753,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2819,Z7440,Z2819,Z2819⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (R Z4459 u60 60) u90 90) u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1439 u60 60),Z5490,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2310 45),(R Z6925 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3042 107),(R Z7669 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z826 u78 78),Z4859,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1879,Z5852,Z1879,Z1879⟩,⟨(R u49 Z2526 49),Z7217,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3618,Z193,Z193⟩,⟨Z1029,(R Z5086 u78 78),Z1029,Z1029⟩,⟨Z2044,Z6308,Z2044,Z2044⟩,⟨(R u113 Z2726 113),(R Z7347 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z363,Z3847,Z363,Z363⟩,⟨Z1221,Z5294,Z1221,Z1221⟩,⟨Z2203,Z6788,Z2203,Z2203⟩,⟨Z2847,Z7479,Z2847,Z2847⟩⟩,⟨⟨Z565,Z4624,Z565,Z565⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R (R (R Z5614 u60 60) u90 90) u124 124),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u109 Z2328 109),(R Z6959 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z7727,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3458,Z88,Z88⟩,⟨Z906,(R (R Z4901 u60 60) u124 124),Z906,Z906⟩,⟨(R u109 Z1930 109),Z5956,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2558 113),Z7244,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,Z3677,Z256,Z256⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5160 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2061,Z6434,Z2061,Z2061⟩,⟨Z2762,(R Z7384 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z390,Z3884,Z390,Z390⟩,⟨Z1309,(R Z5348 u90 90),Z1309,Z1309⟩,⟨(R u107 Z2227 107),Z6835,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2878,(R (R Z7570 u88 88) u95 95),Z2878,Z2878⟩⟩,⟨⟨Z608,(R (R Z4698 u60 60) u124 124),Z608,Z608⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5753,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2361 109),Z6988,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3229,Z7844,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z152,Z3503,Z152,Z152⟩,⟨(R u91 (R u87 Z967 87) 91),Z4962,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1970,Z6118,Z1970,Z1970⟩,⟨Z2628,(R (R Z7295 u16 16) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z289,Z3735,Z289,Z289⟩,⟨Z1114,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1114,Z1114⟩,⟨Z2084,Z6564,Z2084,Z2084⟩,⟨Z2783,Z7417,Z2783,Z2783⟩⟩,⟨⟨Z465,Z4229,Z465,Z465⟩,⟨(R u91 Z1395 91),(R (R Z5416 u60 60) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2246 43),(R Z6901 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2966,Z7623,Z2966,Z2966⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4747,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1778,(R (R Z5776 u60 60) u124 124),Z1778,Z1778⟩,⟨(R u128 Z2475 128),Z7071,(R u128 Z2475 128),(R u128 Z2475 128)⟩,(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3314 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4758 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1784,(R (R Z5786 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z7155,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z159,Z3521,Z159,Z159⟩,⟨(R u91 Z982 91),(R Z4983 u90 90),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1979,Z6182,Z1979,Z1979⟩,⟨(R Z2652 u60 60),(R Z7301 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z297 u78 78),Z3760,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1128,(R Z5189 u78 78),Z1128,Z1128⟩,⟨Z2089,(R Z6715 u16 16),Z2089,Z2089⟩,⟨Z2789,(R (R Z7426 u88 88) u95 95),Z2789,Z2789⟩⟩,⟨⟨Z476,(R (R Z4244 u60 60) u124 124),Z476,Z476⟩,⟨(R u91 Z1410 91),(R (R (R Z5440 u60 60) u90 90) u124 124),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2270 107),Z6907,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2989,(R Z7638 u88 88),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,Z4804,Z809,Z809⟩,⟨Z1858,Z5834,Z1858,Z1858⟩,⟨(R u113 Z2514 113),(R Z7190 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z182,Z3582,Z182,Z182⟩,⟨Z1005,Z5052,Z1005,Z1005⟩,⟨Z1996,(R Z6270 u16 16),Z1996,Z1996⟩,⟨Z2681,(R Z7330 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z340 87),Z3813,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),Z5271,(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨Z2155,(R Z6764 u16 16),Z2155,Z2155⟩,⟨(R u87 Z2828 87),Z7448,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z525 43),Z4562,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5496 u60 60) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2316 109),Z6933,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3113 45),(R Z7680 u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4865 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1886,(R (R Z5860 u60 60) u124 124),Z1886,Z1886⟩,⟨(R u49 Z2531 49),Z7223,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1037 u88 88),(R Z5100 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2050,Z6336,Z2050,Z2050⟩,⟨Z2746,(R Z7357 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R Z374 u16 16),Z3868,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1226 u23 23),(R (R Z5304 u60 60) u124 124),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2212 43),Z6812,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2859,(R Z7502 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4661 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,(R Z5630 u90 90),Z1625,Z1625⟩,⟨(R u45 Z2333 45),Z6966,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7752,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z925,(R (R (R Z4918 u60 60) u78 78) u124 124),Z925,Z925⟩,⟨Z1953,Z6034,Z1953,Z1953⟩,⟨(R u49 Z2578 49),Z7255,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z265,Z3686,Z265,Z265⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2066,(R Z6478 u88 88),Z2066,Z2066⟩,⟨Z2771,(R Z7392 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z401,(R (R Z4038 u60 60) u124 124),Z401,Z401⟩,⟨Z1317,Z5378,Z1317,Z1317⟩,⟨(R u107 Z2233 107),Z6846,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2902 49),Z7578,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z615,(R (R Z4712 u60 60) u124 124),Z615,Z615⟩,⟨Z1754,(R (R Z5758 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6999,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z724,Z4768,Z724,Z724⟩,⟨(R u107 Z1815 107),(R (R Z5804 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2496 49),Z7168,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z164,Z3545,Z164,Z164⟩,⟨Z992,Z5013,Z992,Z992⟩,⟨Z1984,Z6226,Z1984,Z1984⟩,⟨Z2661,(R Z7307 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z302,Z3764,Z302,Z302⟩,⟨(R u94 Z1138 94),(R Z5195 u90 90),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2093,Z6727,Z2093,Z2093⟩,⟨Z2801,(R Z7430 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z489,Z4339,Z489,Z489⟩,⟨Z1424,Z5473,Z1424,Z1424⟩,⟨(R u107 Z2277 107),(R Z6917 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2997 u90 90),(R Z7646 u88 88),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z813,Z4811,Z813,Z813⟩,⟨Z1866,Z5839,Z1866,Z1866⟩,⟨(R u113 Z2518 113),Z7196,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z186,Z3608,Z186,Z186⟩,⟨Z1009,(R Z5058 u78 78),Z1009,Z1009⟩,⟨Z2021,(R Z6286 u16 16),Z2021,Z2021⟩,⟨(R u49 Z2694 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3823,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1214,Z5280,Z1214,Z1214⟩,⟨Z2178,(R Z6773 u16 16),Z2178,Z2178⟩,⟨(R u87 Z2833 87),Z7468,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4578 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u94 (R u93 Z1500 93) 94),Z5504,(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,⟨(R u109 Z2321 109),(R Z6938 u95 95),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3139 109),Z7693,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4880 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,(R (R Z5866 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2551 113),(R Z7231 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3652,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1041 u88 88),(R (R Z5126 u78 78) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2054,(R Z6402 u88 88),Z2054,Z2054⟩,⟨Z2751,(R (R Z7370 u16 16) u95 95),Z2751,Z2751⟩⟩,⟨⟨(R Z379 u16 16),Z3876,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1276 u27 27) u29 29),(R (R Z5311 u60 60) u124 124),(R (R Z1276 u27 27) u29 29),(R (R Z1276 u27 27) u29 29)⟩,⟨(R u43 Z2218 43),(R (R Z6821 u88 88) u95 95),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2866 u64 64),Z7512,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z596,Z4677,Z596,Z596⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5639 u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),(R Z6972 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3195 128),Z7763,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z933 u90 90),(R Z4939 u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1962,Z6046,Z1962,Z1962⟩,⟨(R u113 Z2603 113),Z7274,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z271,Z3710,Z271,Z271⟩,⟨Z1099,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1099,Z1099⟩,⟨Z2076,Z6518,Z2076,Z2076⟩,⟨Z2775,Z7401,Z2775,Z2775⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4112 u60 60) u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1327,Z5391,Z1327,Z1327⟩,⟨(R u107 Z2238 107),Z6869,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,Z7592,Z2942,Z2942⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4724 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1769,Z5766,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7027,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z749 u16 16),Z4782,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),(R (R Z5814 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2506 113),(R Z7177 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z172,Z3551,Z172,Z172⟩,⟨Z996,Z5030,Z996,Z996⟩,⟨Z1988,(R Z6242 u16 16),Z1988,Z1988⟩,⟨Z2670,(R Z7316 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u87 Z329 87),Z3774,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1144 u88 88),Z5217,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2099,Z6749,Z2099,Z2099⟩,⟨Z2816,Z7437,Z2816,Z2816⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4430 u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1434 u27 27),Z5484,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u45 Z2307 45),(R Z6921 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3016 43),(R (R Z7661 u88 88) u95 95),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3385,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z823,(R Z4834 u90 90),Z823,Z823⟩,⟨Z1875,Z5848,Z1875,Z1875⟩,⟨(R u49 Z2523 49),(R Z7207 u95 95),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3615,Z190,Z190⟩,⟨Z1023,(R Z5078 u78 78),Z1023,Z1023⟩,⟨Z2038,(R Z6302 u88 88),Z2038,Z2038⟩,⟨(R u113 Z2714 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z356,Z3830,Z356,Z356⟩,⟨Z1218,(R (R Z5289 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2200,Z6782,Z2200,Z2200⟩,⟨Z2843,Z7474,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z556 107),Z4592,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 (R u93 Z1549 93) 94),Z5508,(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,⟨(R u109 Z2325 109),Z6946,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7716,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z898,(R (R Z4895 u60 60) u124 124),Z898,Z898⟩,⟨(R u109 Z1918 109),Z5871,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2555 113),(R Z7236 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨(R Z1065 u23 23),(R Z5155 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2058,Z6422,Z2058,Z2058⟩,⟨Z2758,(R Z7379 u16 16),Z2758,Z2758⟩⟩,⟨⟨Z384,Z3880,Z384,Z384⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5344 u90 90),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u43 Z2224 43),(R Z6827 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2872,Z7557,Z2872,Z2872⟩⟩,⟨⟨Z604,(R (R Z4683 u60 60) u124 124),Z604,Z604⟩,⟨(R u128 (R u94 Z1667 94) 128),(R (R (R Z5647 u60 60) u90 90) u124 124),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 Z2357 109),(R Z6978 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u94 Z3202 94),Z7825,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨Z146,Z3498,Z146,Z146⟩,⟨(R (R Z958 u23 23) u27 27),Z4959,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1967,Z6074,Z1967,Z1967⟩,⟨(R u113 Z2614 113),Z7288,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z277,Z3719,Z277,Z277⟩,⟨Z1107,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1107,Z1107⟩,⟨Z2080,Z6554,Z2080,Z2080⟩,⟨Z2780,Z7413,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1388 91),(R (R Z5409 u60 60) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2242,Z6879,Z2242,Z2242⟩,⟨Z2963,Z7612,Z2963,Z2963⟩⟩,⟨⟨(R u45 Z633 45),(R Z4733 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1774,(R (R Z5771 u60 60) u124 124),Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7062 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u95 95),Z4791,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1849,Z5828,Z1849,Z1849⟩,⟨(R u113 Z2510 113),(R Z7184 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,Z3559,Z176,Z176⟩,⟨Z1001,(R (R Z5039 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1992,(R Z6252 u16 16),Z1992,Z1992⟩,⟨Z2677,(R Z7325 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z333,Z3799,Z333,Z333⟩,⟨(R u87 Z1193 87),Z5221,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6754,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2820 87),Z7441,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z512,(R (R (R Z4460 u60 60) u90 90) u124 124),Z512,Z512⟩,⟨(R u91 Z1444 91),(R (R Z5491 u60 60) u124 124),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2311 45),(R Z6926 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7671 u88 88),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z827 u78 78),Z4860,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1880,(R (R Z5854 u60 60) u124 124),Z1880,Z1880⟩,⟨(R u49 Z2527 49),(R Z7219 u95 95),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,(R Z5094 u78 78),Z1030,Z1030⟩,⟨Z2046,Z6310,Z2046,Z2046⟩,⟨Z2731,(R Z7349 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z365,Z3848,Z365,Z365⟩,⟨(R Z1222 u23 23),(R (R Z5295 u60 60) u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2204,Z6791,Z2204,Z2204⟩,⟨Z2850,Z7484,Z2850,Z2850⟩⟩,⟨⟨Z579,(R (R Z4637 u60 60) u124 124),Z579,Z579⟩,⟨Z1582,(R (R (R Z5622 u60 60) u90 90) u124 124),Z1582,Z1582⟩,⟨Z2329,Z6960,Z2329,Z2329⟩,⟨Z3163,Z7728,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z907,(R (R Z4902 u60 60) u124 124),Z907,Z907⟩,⟨(R u109 Z1931 109),(R Z5968 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2574,Z7246,Z2574,Z2574⟩⟩,⟨⟨Z258,Z3680,Z258,Z258⟩,⟨(R u87 Z1071 87),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2062,Z6438,Z2062,Z2062⟩,⟨Z2763,(R Z7386 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z392,Z3885,Z392,Z392⟩,⟨Z1310,(R (R (R Z5349 u60 60) u90 90) u124 124),Z1310,Z1310⟩,⟨(R u107 Z2228 107),Z6837,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z2880 128),(R Z7571 u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z610,(R (R Z4699 u60 60) u124 124),Z610,Z610⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5754,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2363 109),Z6990,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3232 u64 64),Z7849,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z153,Z3505,Z153,Z153⟩,⟨(R u87 Z968 87),(R (R Z4963 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1972,(R Z6170 u16 16),Z1972,Z1972⟩,⟨Z2640,(R Z7296 u16 16),Z2640,Z2640⟩⟩,⟨⟨Z292,Z3741,Z292,Z292⟩,⟨(R Z1120 u30 30),(R Z5185 u78 78),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2085,Z6638,Z2085,Z2085⟩,⟨Z2784,Z7419,Z2784,Z2784⟩⟩,⟨⟨Z470,Z4231,Z470,Z470⟩,⟨(R u91 Z1400 91),(R Z5433 u90 90),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u43 Z2247 43),Z6902,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2968 u60 60),Z7625,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4748 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1779,Z5778,Z1779,Z1779⟩,⟨(R u128 Z2477 128),Z7089,(R u128 Z2477 128),(R u128 Z2477 128)⟩,(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R Z3315 u124 124) 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4763 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R (R Z5787 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),Z7158,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z160,Z3524,Z160,Z160⟩,⟨Z989,(R Z4986 u90 90),Z989,Z989⟩,⟨Z1981,(R Z6186 u88 88),Z1981,Z1981⟩,⟨(R Z2653 u60 60),(R Z7302 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z298 u78 78),Z3761,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1129 94),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2090,Z6718,Z2090,Z2090⟩,⟨Z2792,(R Z7427 u88 88),Z2792,Z2792⟩⟩,⟨⟨Z478,(R (R Z4304 u60 60) u124 124),Z478,Z478⟩,⟨(R (R u91 Z1411 91) u95 95),(R Z5441 u90 90),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u107 Z2272 107),Z6911,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7639 u88 88),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,Z4805,Z810,Z810⟩,⟨Z1859,(R (R Z5835 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2515 113),Z7191,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z183,Z3583,Z183,Z183⟩,⟨Z1006,(R (R Z5054 u60 60) u124 124),Z1006,Z1006⟩,⟨Z2017,(R Z6276 u16 16),Z2017,Z2017⟩,⟨(R u49 Z2682 49),(R (R Z7332 u16 16) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3816,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),Z5273,(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨Z2175,(R Z6766 u16 16),Z2175,Z2175⟩,⟨(R u87 Z2829 87),Z7449,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u43 Z530 43),Z4574,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u94 (R u93 Z1497 93) 94),Z5499,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨(R u109 Z2317 109),(R Z6934 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3117 45),(R Z7683 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3418,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4867,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,(R (R Z5861 u60 60) u124 124),Z1887,Z1887⟩,⟨(R u49 Z2532 49),Z7225,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1038 u88 88),(R (R Z5123 u78 78) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2051,Z6342,Z2051,Z2051⟩,⟨Z2748,(R Z7358 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R Z375 u16 16),Z3873,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1227,(R (R Z5307 u60 60) u124 124),Z1227,Z1227⟩,⟨(R u43 Z2213 43),Z6814,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2861 u64 64),(R Z7507 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4662 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1630,(R Z5632 u90 90),Z1630,Z1630⟩,⟨(R u45 Z2334 45),Z6967,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7755,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z930 u90 90),(R Z4920 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1955,(R Z6037 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2579 49),(R Z7268 u95 95),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3688,Z267,Z267⟩,⟨Z1095,(R Z5170 u78 78),Z1095,Z1095⟩,⟨Z2067,(R Z6486 u88 88),Z2067,Z2067⟩,⟨Z2772,(R Z7393 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4039 u60 60) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1321,(R (R Z5379 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u107 Z2234 107),(R Z6857 u95 95),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2921 113),Z7584,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z616,(R (R Z4721 u60 60) u124 124),Z616,Z616⟩,⟨Z1755,Z5761,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7012 u95 95),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z746 u16 16),Z4769,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),Z5805,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2497 49),(R Z7173 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z165,Z3546,Z165,Z165⟩,⟨Z993,Z5017,Z993,Z993⟩,⟨Z1985,(R Z6234 u16 16),Z1985,Z1985⟩,⟨Z2664,(R (R Z7308 u16 16) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z309,Z3765,Z309,Z309⟩,⟨(R u94 Z1139 94),Z5198,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2094,(R Z6732 u16 16),Z2094,Z2094⟩,⟨Z2804,(R Z7432 u88 88),Z2804,Z2804⟩⟩,⟨⟨Z500,(R (R Z4357 u60 60) u124 124),Z500,Z500⟩,⟨Z1425,(R (R Z5478 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2299 45),(R Z6918 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7647 u88 88),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨Z820,Z4812,Z820,Z820⟩,⟨Z1867,(R (R Z5840 u60 60) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2519 113),Z7198,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z187,Z3609,Z187,Z187⟩,⟨Z1017,(R Z5067 u78 78),Z1017,Z1017⟩,⟨Z2022,(R Z6288 u16 16),Z2022,Z2022⟩,⟨(R u113 Z2708 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z348,Z3826,Z348,Z348⟩,⟨Z1215,Z5281,Z1215,Z1215⟩,⟨Z2180,(R Z6774 u16 16),Z2180,Z2180⟩,⟨Z2834,Z7469,Z2834,Z2834⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4579 u60 60) u124 124),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u94 (R u93 Z1501 93) 94),Z5505,(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,⟨(R u109 Z2322 109),Z6940,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7695,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4886 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),(R (R Z5867 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2552 113),(R Z7232 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3653,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,(R Z5151 u78 78),Z1042,Z1042⟩,⟨Z2055,Z6406,Z2055,Z2055⟩,⟨Z2754,(R (R Z7371 u16 16) u95 95),Z2754,Z2754⟩⟩,⟨⟨Z380,Z3877,Z380,Z380⟩,⟨(R Z1278 u27 27),Z5319,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2221 43),(R Z6823 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2867,Z7520,Z2867,Z2867⟩⟩,⟨⟨Z597,Z4679,Z597,Z597⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z5640 u60 60) u90 90) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),(R Z6975 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u94 Z3197 94) 128),Z7764,(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z934 u90 90),Z4944,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1964,Z6050,Z1964,Z1964⟩,⟨(R u113 Z2604 113),Z7276,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z272,Z3712,Z272,Z272⟩,⟨Z1101,(R Z5176 u78 78),Z1101,Z1101⟩,⟨Z2077,Z6520,Z2077,Z2077⟩,⟨Z2776,Z7406,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4177 u60 60) u78 78) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1330 u30 30),(R (R Z5394 u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2239 107),Z6870,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,Z7593,Z2946,Z2946⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4725 u60 60) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1770,Z5768,Z1770,Z1770⟩,⟨Z2435,Z7032,Z2435,Z2435⟩,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,Z4783,Z761,Z761⟩,⟨(R u107 Z1830 107),(R (R Z5815 u60 60) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2507 113),(R Z7178 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z173,Z3553,Z173,Z173⟩,⟨Z998,Z5032,Z998,Z998⟩,⟨Z1989,(R Z6244 u16 16),Z1989,Z1989⟩,⟨Z2673,(R (R Z7320 u16 16) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z330,Z3793,Z330,Z330⟩,⟨(R u87 Z1186 87),Z5218,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2100,Z6751,Z2100,Z2100⟩,⟨(R u87 Z2817 87),Z7438,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4457 u60 60) u90 90) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R Z5485 u60 60) u124 124),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u45 Z2308 45),(R Z6922 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3037 107),(R (R Z7663 u88 88) u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z824 u78 78),(R (R (R Z4835 u60 60) u90 90) u124 124),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1876,(R (R Z5850 u60 60) u124 124),Z1876,Z1876⟩,⟨(R u49 Z2524 49),(R Z7215 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3616,Z191,Z191⟩,⟨Z1024,(R Z5083 u78 78),Z1024,Z1024⟩,⟨Z2041,(R Z6304 u88 88),Z2041,Z2041⟩,⟨(R u113 Z2718 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z359,Z3831,Z359,Z359⟩,⟨Z1219,Z5290,Z1219,Z1219⟩,⟨Z2201,Z6783,Z2201,Z2201⟩,⟨Z2844,Z7475,Z2844,Z2844⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4596,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u94 (R u93 Z1554 93) 94),(R Z5609 u90 90),(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,⟨(R u109 Z2326 109),(R Z6947 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7721,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z904,(R (R Z4898 u60 60) u124 124),Z904,Z904⟩,⟨(R u109 Z1924 109),(R (R Z5872 u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2556 113),Z7238,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨(R Z1067 u29 29),(R Z5158 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2059,Z6426,Z2059,Z2059⟩,⟨Z2759,(R Z7380 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5345 u90 90),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u43 Z2225 43),Z6829,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z2874 128),(R Z7567 u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z605,(R (R Z4684 u60 60) u124 124),Z605,Z605⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5650 u60 60) u90 90) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2358 109),(R Z6980 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u94 Z3204 94),Z7828,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨Z149,Z3500,Z149,Z149⟩,⟨(R Z959 u23 23),Z4960,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1968,Z6082,Z1968,Z1968⟩,⟨(R u113 Z2616 113),(R Z7293 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z3721,Z285,Z285⟩,⟨Z1108,(R Z5182 u78 78),Z1108,Z1108⟩,⟨Z2081,Z6556,Z2081,Z2081⟩,⟨Z2781,(R Z7415 u95 95),Z2781,Z2781⟩⟩,⟨⟨Z455,(R Z4181 u78 78),Z455,Z455⟩,⟨(R u91 Z1390 91),(R (R Z5412 u60 60) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2243 43),(R Z6885 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2964,Z7613,Z2964,Z2964⟩⟩,⟨⟨(R u109 Z657 109),(R Z4738 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1775,Z5774,Z1775,Z1775⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7064 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z775 u95 95),Z4795,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1850,(R (R Z5829 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2511 113),(R Z7185 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z177,Z3566,Z177,Z177⟩,⟨Z1002,(R (R Z5044 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1993,(R Z6256 u16 16),Z1993,Z1993⟩,⟨(R Z2678 u124 124),(R Z7326 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u87 Z334 87),Z3800,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R Z5243 u90 90),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6758,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2821,Z7442,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z516 43),Z4557,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1445 91),Z5492,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2312 45),(R Z6927 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7673 u88 88),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z829 u78 78),Z4861,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1882,(R (R Z5857 u60 60) u124 124),Z1882,Z1882⟩,⟨(R u49 Z2528 49),Z7220,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1031,(R Z5095 u78 78),Z1031,Z1031⟩,⟨Z2047,Z6312,Z2047,Z2047⟩,⟨Z2734,(R Z7351 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨(R Z1223 u23 23),(R (R Z5300 u60 60) u124 124),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2205,Z6796,Z2205,Z2205⟩,⟨Z2852,(R Z7489 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4638 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),(R Z5623 u90 90),(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u45 Z2330 45),Z6961,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3179 u64 64),Z7730,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z908,(R (R Z4908 u78 78) u90 90),Z908,Z908⟩,⟨Z1939,Z5978,Z1939,Z1939⟩,⟨Z2575,Z7250,Z2575,Z2575⟩⟩,⟨⟨Z261,Z3682,Z261,Z261⟩,⟨(R u93 Z1076 93),(R Z5163 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2063,Z6442,Z2063,Z2063⟩,⟨Z2764,(R Z7388 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z394,Z3886,Z394,Z394⟩,⟨Z1311,Z5373,Z1311,Z1311⟩,⟨(R u107 Z2229 107),Z6842,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z2883 128),(R Z7573 u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z612,(R (R Z4700 u60 60) u124 124),Z612,Z612⟩,⟨Z1731,Z5755,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6995,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z155,Z3506,Z155,Z155⟩,⟨(R u91 Z970 91),Z4964,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1973,(R Z6172 u16 16),Z1973,Z1973⟩,⟨Z2647,(R Z7297 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R Z294 u78 78),Z3756,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1121 u30 30),(R Z5186 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2086,Z6694,Z2086,Z2086⟩,⟨Z2785,Z7421,Z2785,Z2785⟩⟩,⟨⟨Z471,(R (R Z4241 u60 60) u124 124),Z471,Z471⟩,⟨(R (R u91 Z1407 91) u95 95),(R Z5435 u90 90),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u43 Z2249 43),Z6904,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2971,Z7628,Z2971,Z2971⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4752 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1780,Z5779,Z1780,Z1780⟩,⟨(R u128 Z2480 128),Z7124,(R u128 Z2480 128),(R u128 Z2480 128)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R Z3316 u124 124) 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z696 u30 30),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1801 43),(R (R Z5793 u60 60) u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2492 49),Z7160,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z161,Z3525,Z161,Z161⟩,⟨Z990,(R (R (R Z4988 u60 60) u90 90) u124 124),Z990,Z990⟩,⟨Z1982,Z6210,Z1982,Z1982⟩,⟨(R Z2654 u60 60),(R Z7303 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z299 u78 78),Z3762,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1130 94),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2091,(R Z6719 u88 88),Z2091,Z2091⟩,⟨Z2793,(R Z7428 u88 88),Z2793,Z2793⟩⟩,⟨⟨Z484,Z4337,Z484,Z484⟩,⟨(R (R u91 Z1412 91) u95 95),(R Z5442 u90 90),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u107 Z2273 107),Z6913,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7641 u88 88),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z4809,Z811,Z811⟩,⟨Z1862,(R (R Z5836 u60 60) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2516 113),Z7192,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z184,Z3585,Z184,Z184⟩,⟨Z1007,(R (R Z5055 u60 60) u124 124),Z1007,Z1007⟩,⟨Z2018,(R Z6278 u16 16),Z2018,Z2018⟩,⟨(R u49 Z2687 49),(R (R Z7333 u16 16) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3817,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1212,(R (R Z5274 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2176,(R (R Z6767 u16 16) u88 88),Z2176,Z2176⟩,⟨(R u87 Z2831 87),Z7451,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4576,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 (R u93 Z1498 93) 94),(R (R Z5500 u60 60) u124 124),(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,⟨(R u109 Z2319 109),Z6935,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3134 109),Z7690,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4868,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,(R (R Z5863 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2549 113),(R Z7227 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1039,(R (R (R (R Z5124 u60 60) u78 78) u90 90) u124 124),Z1039,Z1039⟩,⟨Z2052,Z6344,Z2052,Z2052⟩,⟨Z2749,(R Z7359 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R Z377 u16 16),Z3874,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1254,Z5308,Z1254,Z1254⟩,⟨(R u43 Z2214 43),(R Z6818 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2864 u64 64),(R Z7508 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z592,(R (R Z4663 u60 60) u124 124),Z592,Z592⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5635 u60 60) u90 90) u124 124),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2335 45),Z6969,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u94 Z3188 94) 128),Z7757,(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z931 u90 90),(R (R Z4934 u60 60) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1956,(R Z6038 u16 16),Z1956,Z1956⟩,⟨(R u49 Z2588 49),(R Z7270 u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z268,Z3707,Z268,Z268⟩,⟨Z1096,(R Z5172 u78 78),Z1096,Z1096⟩,⟨Z2068,Z6494,Z2068,Z2068⟩,⟨Z2773,(R Z7399 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4040 u60 60) u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1322,Z5384,Z1322,Z1322⟩,⟨(R u107 Z2236 107),(R Z6861 u95 95),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2924 113),Z7586,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z617,(R (R Z4722 u60 60) u124 124),Z617,Z617⟩,⟨Z1756,Z5764,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7018,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z747 u16 16),(R Z4771 u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5808 u60 60) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2499 49),(R Z7175 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z166,Z3547,Z166,Z166⟩,⟨Z994,(R (R Z5018 u60 60) u124 124),Z994,Z994⟩,⟨Z1986,(R Z6236 u16 16),Z1986,Z1986⟩,⟨Z2666,(R Z7310 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R Z323 u23 23),Z3767,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1140,(R (R Z5205 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2095,Z6742,Z2095,Z2095⟩,⟨(R Z2809 u23 23),Z7434,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4358 u60 60) u124 124),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1427,Z5481,Z1427,Z1427⟩,⟨(R u45 Z2300 45),(R Z6919 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R Z7648 u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z821,(R Z4830 u90 90),Z821,Z821⟩,⟨Z1869,(R (R Z5844 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2521 113),Z7200,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z188,Z3613,Z188,Z188⟩,⟨Z1018,(R Z5069 u78 78),Z1018,Z1018⟩,⟨Z2032,Z6298,Z2032,Z2032⟩,⟨(R u113 Z2712 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z353,Z3827,Z353,Z353⟩,⟨Z1216,(R (R Z5282 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2196,(R Z6775 u16 16),Z2196,Z2196⟩,⟨Z2840,Z7470,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4580 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u93 Z1518 93) u95 95),(R (R Z5506 u60 60) u124 124),(R (R u93 Z1518 93) u95 95),(R (R u93 Z1518 93) u95 95)⟩,⟨(R u109 Z2323 109),Z6942,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3143 109),(R Z7710 u95 95),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,Z4888,Z883,Z883⟩,⟨(R u45 Z1904 45),(R (R Z5869 u60 60) u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2553 113),(R Z7233 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5153 u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z2056,Z6410,Z2056,Z2056⟩,⟨Z2756,(R (R Z7373 u16 16) u95 95),Z2756,Z2756⟩⟩,⟨⟨Z381,Z3878,Z381,Z381⟩,⟨(R Z1279 u29 29),(R (R Z5324 u60 60) u124 124),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2222 43),(R Z6824 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z2868 128),Z7526,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z602,(R (R Z4681 u60 60) u124 124),Z602,Z602⟩,⟨(R u94 Z1663 94),(R Z5641 u90 90),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 Z2339 45),(R Z6976 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z7804 u95 95),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3495,Z139,Z139⟩,⟨Z936,(R (R Z4949 u60 60) u124 124),Z936,Z936⟩,⟨Z1965,Z6058,Z1965,Z1965⟩,⟨(R u113 Z2605 113),Z7279,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z273,Z3713,Z273,Z273⟩,⟨Z1102,(R Z5178 u78 78),Z1102,Z1102⟩,⟨Z2078,Z6526,Z2078,Z2078⟩,⟨Z2777,(R Z7411 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1332 u30 30),(R (R Z5400 u60 60) u124 124),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u107 Z2240 107),Z6871,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,Z7595,Z2952,Z2952⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4726 u60 60) u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1771,Z5769,Z1771,Z1771⟩,⟨(R Z2456 u64 64),(R Z7055 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z772,(R Z4786 u90 90),Z772,Z772⟩,⟨Z1833,(R (R Z5820 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2508 113),(R (R Z7180 u16 16) u95 95),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z174,Z3555,Z174,Z174⟩,⟨Z999,(R (R Z5033 u60 60) u124 124),Z999,Z999⟩,⟨Z1990,(R (R Z6248 u16 16) u88 88),Z1990,Z1990⟩,⟨(R Z2675 u124 124),(R Z7321 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z331,Z3794,Z331,Z331⟩,⟨(R u87 Z1187 87),(R (R Z5219 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2101,(R Z6752 u88 88),Z2101,Z2101⟩,⟨Z2818,Z7439,Z2818,Z2818⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4458 u60 60) u90 90) u124 124),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1438 u27 27) u60 60),Z5486,(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R u45 Z2309 45),(R (R Z6924 u16 16) u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7665 u88 88) u95 95),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z825 u78 78),(R Z4836 u90 90),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1877,(R (R Z5851 u60 60) u124 124),Z1877,Z1877⟩,⟨(R u49 Z2525 49),Z7216,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3617,Z192,Z192⟩,⟨Z1025,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1025,Z1025⟩,⟨Z2043,Z6306,Z2043,Z2043⟩,⟨(R u113 Z2719 113),(R Z7343 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z3843,Z360,Z360⟩,⟨Z1220,Z5293,Z1220,Z1220⟩,⟨Z2202,Z6787,Z2202,Z2202⟩,⟨Z2846,Z7477,Z2846,Z2846⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4612 u60 60) u124 124),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u94 Z1560 94),(R Z5610 u90 90),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u109 Z2327 109),Z6955,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7723,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3456,Z87,Z87⟩,⟨Z905,Z4899,Z905,Z905⟩,⟨(R u109 Z1925 109),Z5954,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2557 113),Z7242,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,Z3675,Z249,Z249⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5159 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2060,Z6430,Z2060,Z2060⟩,⟨Z2760,(R Z7383 u16 16),Z2760,Z2760⟩⟩,⟨⟨Z388,Z3882,Z388,Z388⟩,⟨(R u93 Z1299 93),(R Z5346 u90 90),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2226 107),Z6833,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 Z2877 128),(R Z7568 u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z606,(R (R Z4697 u60 60) u124 124),Z606,Z606⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5651 u60 60) u90 90) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),Z6982,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,Z7835,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z150,Z3501,Z150,Z150⟩,⟨(R Z960 u27 27),Z4961,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,⟨(R u113 Z2617 113),(R Z7294 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z3733,Z286,Z286⟩,⟨Z1111,(R Z5183 u78 78),Z1111,Z1111⟩,⟨Z2083,Z6562,Z2083,Z2083⟩,⟨Z2782,Z7416,Z2782,Z2782⟩⟩,⟨⟨Z459,(R Z4183 u78 78),Z459,Z459⟩,⟨(R u91 Z1394 91),(R (R Z5415 u60 60) u124 124),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2244 43),Z6898,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2965,Z7614,Z2965,Z2965⟩⟩,⟨⟨(R u109 Z659 109),Z4741,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1777,Z5775,Z1777,Z1777⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7065 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3337,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z776 u95 95),(R (R Z4796 u60 60) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1853,Z5830,Z1853,Z1853⟩,⟨(R u113 Z2512 113),(R Z7186 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z178,Z3569,Z178,Z178⟩,⟨Z1003,(R (R Z5048 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1994,(R (R Z6264 u16 16) u95 95),Z1994,Z1994⟩,⟨(R Z2679 u124 124),(R Z7327 u16 16),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z335,Z3810,Z335,Z335⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R Z5244 u60 60) u90 90) u124 124),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6760,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2822 87),Z7446,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4558,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1447 91),Z5494,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2314 109),(R Z6928 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z7676 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4863,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1884,Z5858,Z1884,Z1884⟩,⟨(R u49 Z2529 49),Z7221,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1035,(R Z5098 u78 78),Z1035,Z1035⟩,⟨Z2048,Z6322,Z2048,Z2048⟩,⟨Z2737,(R Z7355 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z369,Z3861,Z369,Z369⟩,⟨(R Z1224 u23 23),Z5301,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2206,Z6800,Z2206,Z2206⟩,⟨Z2853,Z7497,Z2853,Z2853⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4639 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),(R Z5626 u90 90),(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R u45 Z2331 45),(R Z6963 u95 95),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7749,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z921,(R Z4912 u78 78),Z921,Z921⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨(R u49 Z2576 49),Z7251,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z262,Z3683,Z262,Z262⟩,⟨(R u93 Z1077 93),(R Z5166 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2064,(R Z6454 u88 88),Z2064,Z2064⟩,⟨Z2768,(R Z7389 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z397,Z4010,Z397,Z397⟩,⟨Z1315,Z5376,Z1315,Z1315⟩,⟨(R u107 Z2230 107),Z6843,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2889 u88 88),(R Z7574 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z613,(R (R Z4709 u60 60) u124 124),Z613,Z613⟩,⟨Z1742,Z5756,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6996,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z156,Z3517,Z156,Z156⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z4981 u90 90),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1975,Z6174,Z1975,Z1975⟩,⟨(R Z2650 u60 60),(R (R Z7299 u16 16) u95 95),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z295 u78 78),Z3758,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1126 94),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2087,Z6696,Z2087,Z2087⟩,⟨Z2786,(R Z7423 u88 88),Z2786,Z2786⟩⟩,⟨⟨Z472,(R (R Z4242 u60 60) u124 124),Z472,Z472⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z5436 u90 90),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u43 Z2251 43),(R Z6905 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2972 u60 60),(R Z7633 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4753 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1781,(R (R Z5780 u60 60) u124 124),Z1781,Z1781⟩,⟨(R u128 Z2481 128),Z7126,(R u128 Z2481 128),(R u128 Z2481 128)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33892 ok33892)
