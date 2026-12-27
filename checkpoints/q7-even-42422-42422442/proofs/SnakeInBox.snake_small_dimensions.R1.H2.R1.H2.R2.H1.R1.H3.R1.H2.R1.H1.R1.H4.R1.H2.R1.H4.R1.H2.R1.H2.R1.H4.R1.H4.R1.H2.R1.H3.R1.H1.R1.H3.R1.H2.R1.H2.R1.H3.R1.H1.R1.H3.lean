import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 57349) (lf 57349)) (node (lf 1279072873654468620) (lf 13087604776) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115943859833552900) (lf 105563719991326) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 1153025967607234572) (lf 1843423) (lf 1843423))) (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 1135019269370642508) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 123158187999296) (lf 13893214411) (lf 13893214411)) (node (lf 7449927719) (lf 104466222415934) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789811215) (lf 3539291) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819161231) (lf 864774695634042904) (lf 12819161231) (lf 12819161231)) (node (lf 114912858317001) (lf 9372081013107238862932) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718443) (lf 140753863868464) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108257235091) (lf 878304191582781456) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227823600260169882) (lf 918821190502694940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002143725928598) (lf 103364831543304) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1693418338862825528))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 13423370312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6912811079) (lf 9298023791147809767454) (lf 6912811079) (lf 6912811079)) (node (lf 9445746397716005191840) (lf 936852086116188174) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 92919001391241) (lf 3277107) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 9371630615761105649680) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947140) (lf 123159530176596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282128667113555558440) (lf 1098986071956291652) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13892706439) (lf 3228009) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 92369177608216) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 12617777247) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248936145) (lf 140750240579646) (lf 17248936145) (lf 17248936145))) (node (node (lf 1253527) (lf 837753098071392280) (lf 1253527) (lf 1253527)) (node (lf 140200686117051) (lf 12885426204) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101272217) (lf 6789149491433807593480) (lf 15101272217) (lf 15101272217)) (lf 17114816755))) (node (node (node (lf 4630683653) (lf 3457297) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 16912449603) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 113260972589096) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 140750106034196) (lf 1892515) (lf 1892515))) (node (node (lf 5033517067) (lf 3522881) (lf 5033517067) (lf 5033517067)) (node (lf 1342104577679573002) (lf 7526983229984559317008) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8707854107422429315212) (lf 7822347331036307374138) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 936852087592583204) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750792) (lf 3375481) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16577405095) (lf 7527109335172172431384) (lf 16577405095) (lf 16577405095)) (node (lf 119311307415701) (lf 116011094704184) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 1153035866970128452) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954929301) (lf 1597468) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581121) (lf 900825483422728220) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 1153022668803866632) (lf 1810587) (lf 1810587)) (lf 141304224719037))) (node (node (node (lf 2617368583) (lf 3473693) (lf 2617368583) (lf 2617368583)) (node (lf 1324080283297005574) (lf 927847087293972544) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128107668971721) (lf 8265096200508301541416) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 101165807632432) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 3457359) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684927117) (lf 138548129792016) (lf 12684927117) (lf 12684927117)) (node (lf 8191291231262545068174) (lf 7822347334334842257472) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676941) (lf 103366441500720) (lf 15906676941) (lf 15906676941))) (node (node (lf 936836693155233928) (lf 3383707) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105565532782744) (lf 9371846792941266337816) (lf 105565532782744) (lf 105565532782744)) (node (lf 974919) (lf 5239505895649074839560) (lf 974919) (lf 974919)) (lf 138554908639444)) (node (node (lf 7969822190145161560200) (lf 878294296917508126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1153027620231151800) (lf 1144026463994478620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389369941) (lf 7674485122781442850828) (lf 8389369941) (lf 8389369941)) (lf 141304358985975)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 34636696870935) (lf 1008898686447255592) (lf 34636696870935) (lf 34636696870935)) (node (lf 125908377215173) (lf 116558836432926) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 103364831592462) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869320014209028) (lf 3195179) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 1144030866671910996) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 123158724870216) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 129754989854828) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593089371192508422) (lf 3440993) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 104465014505614) (lf 954846689523630104) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085573321) (lf 1004417075240370184) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 882808893406216248) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558434312338) (lf 918841536031588368) (lf 116558434312338) (lf 116558434312338)) (node (lf 16980123837) (lf 1134993975837704220) (lf 16980123837) (lf 16980123837)) (node (lf 729173) (lf 1044923083607834632) (lf 729173) (lf 729173)) (lf 2056315))) (node (node (node (lf 1335443) (lf 3293449) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 13825761358) (lf 106113677910161) (lf 106113677910161)) (node (lf 15503794375) (lf 9371864810638310735902) (lf 15503794375) (lf 15503794375)) (node (lf 876645) (lf 9002947934765865107470) (lf 876645) (lf 876645))) (node (node (lf 6198790635083801870468) (lf 3359035) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 837748699420655632) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 139653010145376) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 1099008062188847212) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 3195245) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289920815357025861650) (lf 8264898033328603856920) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 696403) (lf 127554087092307) (lf 696403) (lf 696403)) (node (lf 17248886993) (lf 1044949475376562256) (lf 17248886993) (lf 17248886993))) (node (node (lf 1302679) (lf 918841536568459288) (lf 1302679) (lf 1302679)) (node (lf 12953575583) (lf 14227767324) (lf 12953575583) (lf 12953575583)) (node (lf 761883) (lf 7674611221371986198536) (lf 761883) (lf 761883)) (lf 16846250171))) (node (node (node (lf 11074084997) (lf 3227925) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 17046683715) (lf 1351843) (lf 1351843)) (node (lf 99135754527523827993837576) (lf 139649252048936) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990819) (lf 1153055654958497812) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3293509) (lf 13624254603) (lf 13624254603)) (node (lf 1532075) (lf 6862945479326081286160) (lf 1532075) (lf 1532075)) (node (lf 61028197556295) (lf 9298167921729048674362) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 103365233475622) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 3473785) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107986675349635222) (lf 9297996766251510611992) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8117540287063797563540) (lf 134153036005471) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389566579)) (node (node (lf 88520954912905) (lf 109964249595932) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 1008911876090232860) (lf 175926223028272) (lf 175926223028272)) (node (lf 1728715) (lf 140750105935880) (lf 1728715) (lf 1728715)) (lf 9445872513900345131196))) (node (node (node (lf 11208302727) (lf 3408159) (lf 11208302727) (lf 11208302727)) (node (lf 1384615) (lf 1008911880586788928) (lf 1384615) (lf 1384615)) (node (lf 8560262142083443769540) (lf 105565599039546) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 114359947362352) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797112474035109892) (lf 3391829) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103365502861452) (lf 7379562399781945344016) (lf 103365502861452) (lf 103365502861452)) (node (lf 1712209) (lf 9298113881832055013440) (lf 1712209) (lf 1712209)) (node (lf 1941709) (lf 104466221613104) (lf 1941709) (lf 1941709))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 9371873814539030609944) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827033) (lf 7674476113383164837896) (lf 1827033) (lf 1827033)) (lf 974951)) (node (node (lf 2080595987) (lf 13087522846) (lf 2080595987) (lf 2080595987)) (node (lf 1597507) (lf 1144027563506122780) (lf 1597507) (lf 1597507)) (node (lf 8389369885) (lf 103364831576076) (lf 8389369885) (lf 8389369885)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777367054) (lf 12483584058) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377182341) (lf 7084387480700872769566) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348688) (lf 1044923084010487822) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92919001325703) (lf 3178801) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 1144052856904466556) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710789) (lf 116561923440716) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 882809991307231294) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3539297) (lf 9731956871) (lf 9731956871)) (node (lf 130854635749518) (lf 6198817661073102192664) (lf 130854635749518) (lf 130854635749518)) (node (lf 14027448465) (lf 103363488931852) (lf 14027448465) (lf 14027448465)) (node (lf 1958095) (lf 140750106329144) (lf 1958095) (lf 1958095))) (node (node (lf 1677910035) (lf 107212584484888) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956091) (lf 864783491727163420) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288921) (lf 140748226887688) (lf 6510288921) (lf 6510288921)) (lf 8389615675))) (node (node (node (lf 872488965) (lf 3244301) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 14227767363) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503777927) (lf 9298113863140357341214) (lf 15503777927) (lf 15503777927)) (node (lf 1892581) (lf 855771900063236116) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399558) (lf 3244351) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160329) (lf 927820693310242832) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 7600923351756606799930) (lf 130306155323589) (lf 130306155323589)) (node (lf 1049465172316979368) (lf 1153012775078117412) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44531361898505) (lf 3162479) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213598867) (lf 112160387203096) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728707) (lf 134155385176180) (lf 1728707) (lf 1728707)) (node (lf 140753462198480) (lf 140753059151976) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 31337759301641) (lf 1143997876691820568) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325087) (lf 864793387331960860) (lf 12819325087) (lf 12819325087)) (node (lf 1007691) (lf 1044909887320358920) (lf 1007691) (lf 1007691)) (lf 1711436586065756268))) (node (node (node (lf 13221601413) (lf 3408153) (lf 13221601413) (lf 13221601413)) (node (lf 1315073083908046852) (lf 918841538850160698) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 110514274869385) (lf 7527136365566029725736) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726437) (lf 855774099891798052) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 3424585) (lf 11476885643) (lf 11476885643)) (node (lf 12550758539) (lf 9371702673355143708688) (lf 12550758539) (lf 12550758539)) (node (lf 100948774286038799349235726) (lf 7822320312737077985344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639370194860933196) (lf 855787294433984550) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 88520417976457) (lf 3219847) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362543145) (lf 7600923333064909127704) (lf 4362543145) (lf 4362543145)) (node (lf 729159) (lf 17181696188) (lf 729159) (lf 729159)) (lf 7852564565)) (node (node (lf 101715631349897) (lf 116561319460892) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691389089) (lf 927851479636181020) (lf 106115691389089) (lf 106115691389089)) (node (lf 2056347) (lf 8707800026287440527368) (lf 2056347) (lf 2056347)) (lf 9445872510601273245884))) (node (node (node (lf 13356032135) (lf 3522847) (lf 13356032135) (lf 13356032135)) (node (lf 1368199) (lf 1144021520621748288) (lf 1368199) (lf 1368199)) (node (lf 8560262142083443769480) (lf 116560715481146) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 140749435043890) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472331) (lf 3539285) (lf 13758472331) (lf 13758472331)) (node (lf 1062952877562298508) (lf 7822320286348798918672) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 53331750412361) (lf 8265096218100487585864) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484301) (lf 134153036005424) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220629) (lf 878285499884830736) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 9298167903037351002136) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728711) (lf 846754804398145544) (lf 1728711) (lf 1728711)) (lf 2023667)) (node (node (lf 10671579275) (lf 954870333990141982) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 1135030259721961500) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 140748226920460) (lf 14832804045) (lf 14832804045)) (lf 17249067261)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 8191075032088930599054) (lf 12886237248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670170696942895236) (lf 9371783745845017919518) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345441441) (lf 103363622862862) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 92918464454789) (lf 3309873) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 7084234350616960499728) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388872717) (lf 116562057658446) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274569) (lf 1071961175657136190) (lf 7047274569) (lf 7047274569))) (node (node (lf 10671480971) (lf 3309923) (lf 10671480971) (lf 10671480971)) (node (lf 167129056083984) (lf 7822131139562495524888) (lf 167129056083984) (lf 167129056083984)) (node (lf 15101206733) (lf 122606687879206) (lf 15101206733) (lf 15101206733)) (node (lf 17248936173) (lf 1153055657374416952) (lf 17248936173) (lf 17248936173))) (node (node (lf 2080563207) (lf 10939990040) (lf 2080563207) (lf 2080563207)) (node (lf 1432213955031851066) (lf 1008898681950502940) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15101272277) (lf 7674584199774221926408) (lf 15101272277) (lf 15101272277)) (lf 17114833147))) (node (node (node (lf 1409392645) (lf 3244303) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 15033172035) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 40136939708425) (lf 102265856147496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 103364025516052) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3408193) (lf 2885787659) (lf 2885787659)) (node (lf 1044936279962468488) (lf 6198817656675055681552) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854109071898132676) (lf 7822320309438543102010) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 140748494602276) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398541) (lf 3342703) (lf 44533509398541) (lf 44533509398541)) (node (lf 12416606359) (lf 138548666662936) (lf 12416606359) (lf 12416606359)) (node (lf 64327135043605) (lf 140752454991910) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 140753864458356) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988180) (lf 92369915805724) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564831) (lf 954865381221548060) (lf 1564831) (lf 1564831)) (node (lf 1827037) (lf 846777894142672904) (lf 1827037) (lf 1827037)) (lf 141304224768245))) (node (node (node (lf 7231862348606289805445) (lf 3522841) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342749829) (lf 1144021520219095098) (lf 11342749829) (lf 11342749829)) (node (lf 128107132035269) (lf 9298023796645367906344) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 855775199403425830) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 3457357) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906201765) (lf 112159850332176) (lf 15906201765) (lf 15906201765)) (node (lf 131405666967695) (lf 7600977398250670227520) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941739) (lf 936852087995236394) (lf 1941739) (lf 1941739))) (node (node (lf 720655664502898824) (lf 3441021) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953526441) (lf 9371810764144247308312) (lf 12953526441) (lf 12953526441)) (node (lf 974931) (lf 140751447679056) (lf 974931) (lf 974931)) (lf 1135041812513980628)) (node (node (lf 7969714099905612644488) (lf 139646432731164) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 141300197728441) (lf 1144024264971190300) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510321741) (lf 1153052355618258952) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902398014))) (node (node (node (lf 40133852209159) (lf 3260709) (lf 40133852209159) (lf 40133852209159)) (node (lf 26940786663461) (lf 1144024269602144328) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181279307) (lf 109964048269376) (lf 7181279307) (lf 7181279307)) (node (lf 1892455) (lf 1044936279357980728) (lf 1892455) (lf 1892455))) (node (node (lf 13758472325) (lf 3359067) (lf 13758472325) (lf 13758472325)) (node (lf 16040419495) (lf 711652306021744664) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 9298113889528636407886) (lf 44535388905489) (lf 44535388905489)) (node (lf 1648386740300103782) (lf 140750239547440) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 46731190542357) (lf 9663963152) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 10603446300) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826967) (lf 738678308946083848) (lf 1826967) (lf 1826967)) (lf 7986913385)) (node (node (lf 837756402512576650) (lf 1144021518340046878) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734412161093) (lf 7084306415907579953182) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 1153022669072302092) (lf 794719) (lf 794719)) (lf 17249067201))))) (node (node (node (node (node (lf 90117) (lf 17248821441) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 878304193193394216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747322053) (lf 109961766567966) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 1153035863212032012) (lf 1827023) (lf 1827023))) (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 1144026468625399884) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 138551351017536) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 107764757299268) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789794827) (lf 3318163) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040583335) (lf 900803493189877784) (lf 16040583335) (lf 16040583335)) (node (lf 123709085573325) (lf 9372081019704308629600) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943823) (lf 1153022671622438962) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108257235077) (lf 864780748316999696) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559227) (lf 927828389891653660) (lf 12953559227) (lf 12953559227)) (node (lf 1777753) (lf 855771899257929736) (lf 1777753) (lf 1777753)) (lf 1693418338862694456))) (node (node (node (lf 1204363) (lf 3178761) (lf 1204363) (lf 1204363)) (node (lf 88521357598865) (lf 13690830883) (lf 88521357598865) (lf 88521357598865)) (node (lf 4899528711) (lf 9371810767442782191646) (lf 4899528711) (lf 4899528711)) (node (lf 9445746397716005126304) (lf 1062952875682791438) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 110511187435657) (lf 3309875) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402149) (lf 711647907975233552) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344237589254090412032012) (lf 138552693194836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257865) (lf 1098992669026058320) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892837519) (lf 3309929) (lf 13892837519) (lf 13892837519)) (node (lf 1378133375235407890) (lf 6862945483724127797272) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 14027399313) (lf 104464342736958) (lf 14027399313) (lf 14027399313)) (node (lf 17248919785) (lf 936856487249707076) (lf 17248919785) (lf 17248919785))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 13422362652) (lf 1581247) (lf 1581247)) (node (lf 14564270233) (lf 7674593206973476683784) (lf 14564270233) (lf 14564270233)) (lf 17114816747))) (node (node (node (lf 4630814725) (lf 3490065) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 116559507521576) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 7674728321559367811092) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (node (lf 1342130966965346338) (lf 9297870661063897497616) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8707854109071898083468) (lf 8265096210403906191418) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250155) (lf 1044938478649671716) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605734408) (lf 3408249) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 855785096216887446) (lf 7600896311467144855576) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 121510330671253) (lf 140749837066296) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315699) (lf 1153055658179723332) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462613) (lf 107214866432028) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356228145) (lf 918839882200645660) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827019) (lf 855787292420718600) (lf 1827019) (lf 1827019)) (lf 141304224653501))) (node (node (node (lf 4765048839) (lf 3490077) (lf 4765048839) (lf 4765048839)) (node (lf 1324114368224616482) (lf 954868679756480547) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 119311039013001) (lf 9298167911833444024360) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 12617777200) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887580933094851559428) (lf 3539279) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906349221) (lf 139647641436176) (lf 15906349221) (lf 15906349221)) (node (lf 8781650092566125297806) (lf 9298086860234290741312) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941733) (lf 936849882931986480) (lf 1941733) (lf 1941733))) (node (node (lf 936836693155217544) (lf 3408255) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1531963) (lf 9371864807339775852568) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 720652915320127496) (lf 581655) (lf 581655)) (lf 2023543)) (node (node (lf 1269787) (lf 10603487262) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151776) (lf 954876376337989660) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6241820701) (lf 1152999579327774732) (lf 6241820701) (lf 6241820701)) (lf 141304358985967)))) (node (node (node (node (lf 155659) (lf 3195139) (lf 155659) (lf 155659)) (node (lf 10551960965571011592206) (lf 1008913530189774888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 123155906297886) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 855771899660582926) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84122371432583) (lf 3244331) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061861) (lf 1135030264486920288) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634004080183119200394) (lf 138551887888456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 130854501482606) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593097067841052682) (lf 3473761) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 130854635782310) (lf 1008889885857382424) (lf 130854635782310) (lf 130854635782310)) (node (lf 14027448521) (lf 140746615840776) (lf 14027448521) (lf 14027448521)) (node (lf 1958119) (lf 936852088934760504) (lf 1958119) (lf 1958119))) (node (node (lf 116558232961156) (lf 1008913528579162128) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551351550138) (lf 1144001175226662940) (lf 138551351550138) (lf 138551351550138)) (node (lf 5973385241) (lf 1062937482117349384) (lf 5973385241) (lf 5973385241)) (lf 8523849851))) (node (node (node (lf 1597587) (lf 3326217) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 13826023502) (lf 123705863954577) (lf 123705863954577)) (node (lf 13490512007) (lf 7822347315643144585246) (lf 13490512007) (lf 13490512007)) (node (lf 876647) (lf 1153055654555844622) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 3391803) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 864770297587531792) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 139654889193596) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241449) (lf 140753864228980) (lf 15638241449) (lf 15638241449))) (node (node (lf 26939175854093) (lf 3244397) (lf 26939175854093) (lf 26939175854093)) (node (lf 12550824083) (lf 102264782405656) (lf 12550824083) (lf 12550824083)) (node (lf 680003) (lf 129757338665068) (lf 680003) (lf 680003)) (node (lf 1153052362330144976) (lf 1062963873886077008) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1237127) (lf 954870333587488792) (lf 1237127) (lf 1237127)) (node (lf 17114341567) (lf 15033171996) (lf 17114341567) (lf 17114341567)) (node (lf 680011) (lf 828737101985349640) (lf 680011) (lf 680011)) (lf 9372081034555501134010))) (node (node (node (lf 13221568645) (lf 3277077) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 7084387486198430908456) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1597603) (lf 90170691289124) (lf 1597603) (lf 1597603))) (node (node (lf 10403045515) (lf 3342661) (lf 10403045515) (lf 10403045515)) (node (lf 1400971) (lf 7084306408210998558736) (lf 1400971) (lf 1400971)) (node (lf 61028197556239) (lf 9371954898024021098554) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792478797) (lf 1044926379994775590) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 88520417992841) (lf 3506553) (lf 88520417992841) (lf 88520417992841)) (node (lf 1107989974287171734) (lf 9371783742546483036184) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9003002018649834406036) (lf 17181409363) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852679253)) (node (node (lf 101715631349909) (lf 112161125400604) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187619047669808) (lf 1135012667535654940) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056403) (lf 7674701293364533772296) (lf 2056403) (lf 2056403)) (lf 9445872513900345000124))) (node (node (node (lf 13355786375) (lf 3440927) (lf 13355786375) (lf 13355786375)) (node (lf 11342766215) (lf 1008913531800387648) (lf 11342766215) (lf 11342766215)) (node (lf 7969930299079227113608) (lf 109963645616186) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 127554087092272) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797112474236461060) (lf 3424597) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 129754989936804) (lf 9298023783451228373008) (lf 129754989936804) (lf 129754989936804)) (node (lf 44535523156041) (lf 9371900858127027437632) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 114361826410544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 8265096191712208519192) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777863) (lf 1152998479547695112) (lf 1777863) (lf 1777863)) (lf 8523800691)) (node (node (lf 2080595979) (lf 878307491057238046) (lf 2080595979) (lf 2080595979)) (node (lf 565315) (lf 1008922871206674460) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 855771899526365196) (lf 15101305045) (lf 15101305045)) (lf 9445881521099197104318)))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 1138821) (lf 1138821)) (node (lf 88521357615247) (lf 12482797626) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670172896167502018) (lf 7379535385880762466334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457315920) (lf 1098966279539032078) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110511187370119) (lf 3211569) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 684626310076760080) (lf 57728185999397) (lf 57728185999397)) (node (lf 42336231399437) (lf 123158993305676) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 936853186835775550) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 3162467) (lf 10671497359) (lf 10671497359)) (node (lf 35737416572945) (lf 86871619387416) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556937) (lf 140746884276236) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943823) (lf 1153029269094957112) (lf 16040943823) (lf 16040943823))) (node (node (lf 2080579607) (lf 878288798956634136) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 900812289282998300) (lf 69823350956063) (lf 69823350956063)) (node (lf 729161) (lf 6125057697579801018376) (lf 729161) (lf 729161)) (lf 8523833459))) (node (node (node (lf 1409359877) (lf 3293453) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 14228676692) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 9371900839435329765406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 882793497827508244) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793767399556) (lf 3326271) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 828755251310133384) (lf 1008885487810871312) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724033677) (lf 7822284280641524072506) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 828752495148138532) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398543) (lf 3211631) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089973376418857106) (lf 113259898847256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990867) (lf 17181179987) (lf 1990867) (lf 1990867)) (node (lf 140753462165712) (lf 1099008064067895404) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 31337759285257) (lf 1143997876692082712) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325179) (lf 900822184887795740) (lf 17114325179) (lf 17114325179)) (node (lf 614427) (lf 140746615554056) (lf 614427) (lf 614427)) (lf 1711436586065756252))) (node (node (node (lf 11074183301) (lf 3424537) (lf 11074183301) (lf 11074183301)) (node (lf 1315106069458231330) (lf 954870335869190202) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 128107132035271) (lf 7600923341861002149928) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 1044925284241702948) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3457353) (lf 13624500363) (lf 13624500363)) (node (lf 15772115115) (lf 102264245534736) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465358) (lf 8265042170506912530496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441399517260) (lf 936852087726800934) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 114908697043081) (lf 3375485) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543129) (lf 7822284261949826400280) (lf 4362543129) (lf 4362543129)) (node (lf 974937) (lf 936856480203276356) (lf 974937) (lf 974937)) (lf 13724936101522781798484)) (node (node (lf 119309428072601) (lf 123156241842204) (lf 119309428072601) (lf 119309428072601)) (node (lf 141300197744825) (lf 954873077803057180) (lf 141300197744825) (lf 141300197744825)) (node (lf 9224371956932425629850) (lf 8781587002582412951560) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089087))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1892519) (lf 918844288233209928) (lf 1892519) (lf 1892519)) (node (lf 8560262142083443753096) (lf 123157785346106) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 103366442352696) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731940485) (lf 3359063) (lf 9731940485) (lf 9731940485)) (node (lf 129754989887628) (lf 9371864802941729341456) (lf 129754989887628) (lf 129754989887628)) (node (lf 44535523123217) (lf 9371900862525073948744) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 17181409328) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496403) (lf 107212047613968) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001394393267) (lf 9371954879332323426328) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023635) (lf 7674485120582419595272) (lf 2023635) (lf 2023635)) (lf 17114783975)) (node (node (lf 12550660251) (lf 1008913529518686238) (lf 12550660251) (lf 12550660251)) (node (lf 1630403) (lf 1144037459110920220) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 103363488645132) (lf 16980353237) (lf 16980353237)) (lf 141304359002337)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104918) (lf 12885450816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 7379562407478526738462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345375905) (lf 936826793187737614) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 110510650499205) (lf 3326257) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128457) (lf 7379382255796850196496) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162573) (lf 123159127523406) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274537) (lf 1098982773421408318) (lf 7047274537) (lf 7047274537))) (node (node (lf 113810124955787) (lf 3342691) (lf 113810124955787) (lf 113810124955787)) (node (lf 167130062790672) (lf 8264852997332330070040) (lf 167130062790672) (lf 167130062790672)) (node (lf 123709085556881) (lf 14966587440) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040960209) (lf 936853188714823742) (lf 16040960209) (lf 16040960209))) (node (node (lf 10268893331) (lf 10201096216) (lf 10268893331) (lf 10268893331)) (node (lf 12953575611) (lf 1134999473395925020) (lf 12953575611) (lf 12953575611)) (node (lf 14564368585) (lf 8560027915313891016712) (lf 14564368585) (lf 14564368585)) (lf 16980599027))) (node (node (node (lf 2483134469) (lf 3293455) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079192) (lf 15033983072) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259986953) (lf 105564391079976) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 846777894947979284) (lf 1925351) (lf 1925351))) (node (node (lf 5033271307) (lf 3440961) (lf 5033271307) (lf 5033271307)) (node (lf 1044936279962452104) (lf 86871082516496) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8117504253868195217548) (lf 8265042167208377647162) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7181262891) (lf 846777896021721124) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398537) (lf 3482023) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577405107) (lf 139648178307096) (lf 16577405107) (lf 16577405107)) (node (lf 102762974726248130400632900) (lf 17181696048) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1153035866567475262) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252196339615170568) (lf 286748) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2089151) (lf 1008908577555300380) (lf 2089151) (lf 2089151)) (node (lf 1810643) (lf 7674674271766769500168) (lf 1810643) (lf 1810643)) (lf 141304224768189))) (node (node (node (lf 1105927) (lf 3375389) (lf 1105927) (lf 1105927)) (node (lf 15369314469) (lf 900827140743299136) (lf 15369314469) (lf 15369314469)) (node (lf 114912455598217) (lf 9371810772940340330536) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 140748629737510) (lf 7315693637) (lf 7315693637))) (node (node (lf 42332338626571) (lf 3359055) (lf 42332338626571) (lf 42332338626571)) (node (lf 12684976269) (lf 113259361976336) (lf 12684976269) (lf 12684976269)) (node (lf 113813078204559) (lf 8265060184905422045248) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639757) (lf 1098981674580869162) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674566190327676371080) (lf 3506557) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953526425) (lf 7822320290746845429784) (lf 12953526425) (lf 12953526425)) (node (lf 679959) (lf 140753059438696) (lf 679959) (lf 679959)) (lf 138554908754148)) (node (node (lf 7969822190145161576596) (lf 139648916504604) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 141300197728417) (lf 927853678659469340) (lf 141300197728417) (lf 141300197728417)) (node (lf 8389402717) (lf 720654015100207116) (lf 8389402717) (lf 8389402717)) (lf 14093884496544365527102))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 954875282128011340) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996939) (lf 112163071557696) (lf 5167996939) (lf 5167996939)) (node (lf 7449944167) (lf 1062950677867495480) (lf 7449944167) (lf 7449944167))) (node (node (lf 918813498284261508) (lf 3391835) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819193999) (lf 756688302966538264) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395921) (lf 9371900865823608832078) (lf 53331750395921) (lf 53331750395921)) (node (lf 1648378493627318350) (lf 140750642249776) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 46731190509573) (lf 10939924496) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150620029082) (lf 837756396002066460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023623) (lf 747685508200841224) (lf 2023623) (lf 2023623)) (lf 7986815033)) (node (node (lf 1279038238836817932) (lf 11274616867) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 7527028273677414498334) (lf 55531042086981) (lf 55531042086981)) (node (lf 778319) (lf 855787292689154060) (lf 778319) (lf 778319)) (lf 141304358772929))))) (node (node (node (node (node (lf 155653) (lf 1157564759124213952) (lf 155653) (lf 155653)) (node (lf 1279072873654419468) (lf 864783498371137576) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125907840344261) (lf 112160789856286) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 1153052355886694412) (lf 2089183) (lf 2089183))) (node (node (lf 79791760605864921497911300) (lf 3326247) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 1008922877850550356) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 139650862661696) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 114361827065936) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794823) (lf 3375457) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040386703) (lf 918817891967795224) (lf 16040386703) (lf 16040386703)) (node (lf 14027448525) (lf 122606285029384) (lf 14027448525) (lf 14027448525)) (node (lf 1958123) (lf 140750106279986) (lf 1958123) (lf 1958123))) (node (node (lf 83572884127876) (lf 878307490117713936) (lf 83572884127876) (lf 83572884127876)) (node (lf 139101174472891) (lf 954849988058529820) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510288981) (lf 882793497022201864) (lf 6510288981) (lf 6510288981)) (lf 1693418338057388088))) (node (node (node (lf 1335435) (lf 3211529) (lf 1335435) (lf 1335435)) (node (lf 106113677910169) (lf 13691543628) (lf 106113677910169) (lf 106113677910169)) (node (lf 6912860231) (lf 7822320294045380313118) (lf 6912860231) (lf 6912860231)) (node (lf 9445746397715736690848) (lf 140750105985038) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 110512261177481) (lf 3326259) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335497) (lf 756683904920027152) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939107644646129676) (lf 139652204838996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257833) (lf 140751448309840) (lf 15638257833) (lf 15638257833))) (node (node (lf 7600770206283894702214) (lf 3342697) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1378164162030886946) (lf 7084306412609045069848) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 15101206673) (lf 107762877620292) (lf 15101206673) (lf 15101206673)) (node (lf 15906709713) (lf 1098986073835339844) (lf 15906709713) (lf 15906709713))) (node (node (lf 1237139) (lf 878307490654584856) (lf 1237139) (lf 1237139)) (node (lf 12953575583) (lf 13690830876) (lf 12953575583) (lf 12953575583)) (node (lf 761931) (lf 8560036922513145774088) (lf 761931) (lf 761931)) (lf 17114816699))) (node (node (node (lf 9463472261) (lf 3522833) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 17046683683) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877828) (lf 123156577386536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 9002893894868871446548) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3195205) (lf 10403029131) (lf 10403029131)) (node (lf 1342130965958639626) (lf 9371657637358869921808) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1695823) (lf 9298113878533520130106) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 140750106165284) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724190736521) (lf 3424633) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287270054) (lf 7822257240352062128152) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 134704470204565) (lf 107764756668484) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 9003056057440805912656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715631349911) (lf 105564055535644) (lf 101715631349911) (lf 101715631349911)) (node (lf 1441187619047669808) (lf 927847081589604380) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056415) (lf 936852085713534984) (lf 2056415) (lf 2056415)) (lf 139104664527037))) (node (node (node (lf 9597689991) (lf 3522845) (lf 9597689991) (lf 9597689991)) (node (lf 10847144904496058220550) (lf 954868679756505152) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035209) (lf 9371954888128416448552) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 104464342564912) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797105876965343236) (lf 3211601) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15906152589) (lf 7084387473004291375120) (lf 15906152589) (lf 15906152589)) (node (lf 8781650092566125265038) (lf 9371873836529263165504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484301) (lf 1044936275599491120) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115755) (lf 7822347312344609701912) (lf 34638576115755) (lf 34638576115755)) (node (lf 974871) (lf 630578717843881992) (lf 974871) (lf 974871)) (lf 974963)) (node (node (lf 2080612379) (lf 10940039198) (lf 2080612379) (lf 2080612379)) (node (lf 1153027620231119008) (lf 1008919572671741980) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8389369933) (lf 720657313635139596) (lf 8389369933) (lf 8389369933)) (lf 140204578824383)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 10551960982613777399830) (lf 1144021519011135528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 138549069316126) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 882793497424855054) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454791) (lf 3309867) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786647049) (lf 1144037461594194016) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 139651399532616) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 134153036365940) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956875) (lf 3490145) (lf 9731956875) (lf 9731956875)) (node (lf 130853293572238) (lf 1134990677302804504) (lf 130853293572238) (lf 130853293572238)) (node (lf 15101206735) (lf 140752454746120) (lf 15101206735) (lf 15101206735)) (node (lf 17114718415) (lf 1044938479991849016) (lf 17114718415) (lf 17114718415))) (node (node (lf 116558434312324) (lf 1135014318145765392) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564735) (lf 11274616860) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 1071944681372106760) (lf 6510288969) (lf 6510288969)) (lf 8389615731))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 14227767331) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503843527) (lf 9371873817837565493278) (lf 15503843527) (lf 15503843527)) (node (lf 942187) (lf 828750302298963988) (lf 942187) (lf 942187))) (node (node (lf 7379454313395251101828) (lf 3506491) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 900799095143366672) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713566560397) (lf 7379562422871689527354) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108474212521) (lf 747687701318516772) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361898509) (lf 3309933) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308986035) (lf 105563317338136) (lf 16308986035) (lf 16308986035)) (node (lf 679955) (lf 130856850292846) (lf 679955) (lf 679955)) (node (lf 140753462198504) (lf 1098992670905106512) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1253401) (lf 1008913529116033048) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 16912449564) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007699) (lf 103363220209672) (lf 1007699) (lf 1007699)) (lf 2072701))) (node (node (node (lf 10000375941) (lf 3293461) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 878307492936286266) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 9371783751342576058408) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 828752502127525924) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3375433) (lf 11476787339) (lf 11476787339)) (node (lf 1925291) (lf 7527028265980833103888) (lf 1925291) (lf 1925291)) (node (lf 61028197523471) (lf 9372080998813587701818) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792429645) (lf 140748628820006) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 114908697059465) (lf 3539321) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989973884518550) (lf 7379562404179991855128) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9002984002601856041108) (lf 17181597884) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389566565)) (node (node (lf 101715094446217) (lf 112163272884252) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926222979120) (lf 1144019866924613660) (lf 175926222979120) (lf 175926222979120)) (node (lf 2056395) (lf 7674728314962298044424) (lf 2056395) (lf 2056395)) (lf 9445872513899808129212))) (node (node (node (lf 11208351879) (lf 3473695) (lf 11208351879) (lf 11208351879)) (node (lf 15503532199) (lf 1135014321366990912) (lf 15503532199) (lf 15503532199)) (node (lf 8560226109437932765320) (lf 112162668904506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 134151156957232) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940491) (lf 3473749) (lf 9731940491) (lf 9731940491)) (node (lf 129753781928076) (lf 9371810759746200797200) (lf 129753781928076) (lf 129753781928076)) (node (lf 53331750412365) (lf 9371954901322555981888) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484325) (lf 127555966140464) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013756563) (lf 112163272884259) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 9298113859841822457880) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023641) (lf 720654014831771656) (lf 2023641) (lf 2023641)) (lf 8523800679)) (node (node (lf 3959676955) (lf 900827138461597726) (lf 3959676955) (lf 3959676955)) (node (lf 581699) (lf 1135023662652096540) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 936836692819181580) (lf 15101305037) (lf 15101305037)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 88521357582479) (lf 13087752250) (lf 88521357582479) (lf 88521357582479)) (node (lf 7822338331541218279556) (lf 7822257243650597011486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345474209) (lf 846766899428884494) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 110512261111943) (lf 3244337) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 6198790635077291409424) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 138552156323916) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266164902) (lf 1044939577892864062) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124972175) (lf 3195235) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369129474381381648) (lf 7084261376612771282968) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14027432137) (lf 140752454844436) (lf 14027432137) (lf 14027432137)) (node (lf 17114718415) (lf 1153035866164822072) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910023) (lf 878294296514854936) (lf 1677910023) (lf 1677910023)) (node (lf 69823216705567) (lf 918826688060915740) (lf 69823216705567) (lf 69823216705567)) (node (lf 5973286937) (lf 738665108900970504) (lf 5973286937) (lf 5973286937)) (lf 8523833451))) (node (node (node (lf 2483101701) (lf 3326221) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 15033172003) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 9298167906335885885470) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 1098966279941685268) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 1044936279962468516) (lf 1134986279256293392) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323533) (lf 8265006138411358617658) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742795) (lf 103365099257892) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175837705) (lf 3244399) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819308723) (lf 116558433779736) (lf 12819308723) (lf 12819308723)) (node (lf 1728659) (lf 17181696160) (lf 1728659) (lf 1728659)) (node (lf 140753327947984) (lf 140753327587436) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10330428896601853558792) (lf 1144021517937393688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819325087) (lf 918836583665713180) (lf 12819325087) (lf 12819325087)) (node (lf 1007643) (lf 7674647250169005228040) (lf 1007643) (lf 1007643)) (lf 1711436586065690716))) (node (node (node (lf 13221666949) (lf 3473689) (lf 13221666949) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 1008913531397734458) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455614601) (lf 7822284270745919422504) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 140748495519780) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684976293) (lf 105562780467216) (lf 12684976293) (lf 12684976293)) (node (lf 100949364644900102929432590) (lf 9298059838636526469184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441399468108) (lf 140750106181670) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 114909770817677) (lf 3391869) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825541145) (lf 8265006119719660945432) (lf 3825541145) (lf 3825541145)) (node (lf 729111) (lf 1044942872669478980) (lf 729111) (lf 729111)) (lf 139104664576213)) (node (node (lf 119309428007049) (lf 123158389325852) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197744801) (lf 1008916274136809500) (lf 141300197744801) (lf 141300197744801)) (node (lf 1810525) (lf 9002947931467330224136) (lf 1810525) (lf 1810525)) (lf 69827243663423))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 15503515783) (lf 954873085252239432) (lf 15503515783) (lf 15503515783)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 855785095008075832) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3424599) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819194023) (lf 9298167898639304491024) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412305) (lf 9371954905720602493000) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438324303) (lf 1044939574134423600) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190509587) (lf 878288798419763216) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911276715) (lf 9372080980121890029592) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 1152999579059339272) (lf 1728663) (lf 1728663)) (lf 2089207)) (node (node (lf 12550627475) (lf 1134996726899245086) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1144052852273938460) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 936825693676109836) (lf 16980353229) (lf 16980353229)) (lf 141304359002305)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104910) (lf 13087801408) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 7600923336363444011038) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191888) (lf 140747018207246) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 92919001325701) (lf 3162419) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 7822104113566684741648) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458639373) (lf 138552290541646) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047258185) (lf 140750240350270) (lf 7047258185) (lf 7047258185))) (node (node (lf 13892706443) (lf 3178857) (lf 13892706443) (lf 13892706443)) (node (lf 1369129474381381648) (lf 9297870665461944008728) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14027432081) (lf 101165807853624) (lf 14027432081) (lf 14027432081)) (node (lf 17248936169) (lf 1044939579771912254) (lf 17248936169) (lf 17248936169))) (node (node (lf 10671562903) (lf 13087473688) (lf 10671562903) (lf 10671562903)) (node (lf 12953575611) (lf 1144006672784883740) (lf 12953575611) (lf 12953575611)) (node (lf 14564368537) (lf 1153011673687425032) (lf 14564368537) (lf 14564368537)) (lf 16980599019))) (node (node (node (lf 4630618117) (lf 3375377) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079184) (lf 16912449571) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874309) (lf 109962437656616) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 9002839851673342902292) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3473729) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 6862900443329807499280) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 9371846811632964010042) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 1153022670682914852) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389073414974177288) (lf 3277173) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819308711) (lf 7084387477402337886232) (lf 12819308711) (lf 12819308711)) (node (lf 102762089264516544363790356) (lf 140752455090226) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 1153055657777070142) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560988168) (lf 1335324) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325151) (lf 1135009369000722460) (lf 17114325151) (lf 17114325151)) (node (lf 1810635) (lf 8560117987306438590472) (lf 1810635) (lf 1810635)) (lf 139105067245757))) (node (node (node (lf 1006706695) (lf 3391773) (lf 1006706695) (lf 1006706695)) (node (lf 15369281669) (lf 918839888039215168) (lf 15369281669) (lf 15369281669)) (node (lf 128107668906181) (lf 7822320299542938452008) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 103365502828586) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932939) (lf 3408207) (lf 42333143932939) (lf 42333143932939)) (node (lf 15906349227) (lf 116557896908816) (lf 15906349227) (lf 15906349227)) (node (lf 131405532684431) (lf 9298077853035035983936) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484331) (lf 140750106214442) (lf 16980484331) (lf 16980484331))) (node (node (lf 936828446616682632) (lf 3539325) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416524441) (lf 8265042148516679974936) (lf 12416524441) (lf 12416524441)) (node (lf 778311) (lf 140753327874156) (lf 778311) (lf 778311)) (lf 138554908754132)) (node (node (lf 7969822186296669536392) (lf 139646432993308) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197695649) (lf 1008918473160097820) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321693) (lf 639588116121894924) (lf 6510321693) (lf 6510321693)) (lf 14093884494345342271550))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241189) (lf 954875284275494988) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295691) (lf 113262583201856) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 1071957877122252856) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 16040583339) (lf 10200776728) (lf 16040583339) (lf 16040583339)) (node (lf 53331750363153) (lf 9298167936022699835476) (lf 53331750363153) (lf 53331750363153)) (node (lf 1648386740300103758) (lf 1098992666072973360) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10182981044251920580612) (lf 9664225296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 864777994168942620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1630359) (lf 87970057420808) (lf 1630359) (lf 1630359)) (lf 7852597305)) (node (node (lf 10478164980977407000588) (lf 11275624488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 9371702681051725103134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 936852085981970444) (lf 1040479) (lf 1040479)) (lf 17249050849))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 90119) (lf 90119)) (node (lf 1302559) (lf 918841537642201128) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 113260301500446) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 87970460073998) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869320014209030) (lf 3162411) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 1135023667417153620) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 116561655005256) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 127555966599272) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961376916589078724614) (lf 3408225) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583311) (lf 927825091356753944) (lf 16040583311) (lf 16040583311)) (node (lf 114912858316945) (lf 950373879711924232) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 855787295641944120) (lf 17114718439) (lf 17114718439))) (node (node (lf 954846693886673028) (lf 900827137522073616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16980091067) (lf 1008893184392282140) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 936836692550746120) (lf 5973385289) (lf 5973385289)) (lf 1693417238545760312))) (node (node (node (lf 1597579) (lf 3227913) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 13691805772) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893181639) (lf 9371846796239801221150) (lf 13893181639) (lf 13893181639)) (node (lf 843877) (lf 7674728318260832927758) (lf 843877) (lf 843877))) (node (node (lf 110512261243017) (lf 3211577) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 9663905808) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114897932) (lf 138553498501216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 140753058922600) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1187857) (lf 3178861) (lf 1187857) (lf 1187857)) (node (lf 1378164161560985618) (lf 7822176175558769311768) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8265082710607389065360) (lf 114359947386960) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17248919761) (lf 140750643232836) (lf 17248919761) (lf 17248919761))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 13825064988) (lf 17114341567) (lf 17114341567)) (node (lf 1007709) (lf 1153012773199069192) (lf 1007709) (lf 1007709)) (lf 16846315707))) (node (node (node (lf 10000343173) (lf 3178773) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 17046986878) (lf 417827) (lf 417827)) (node (lf 99135164195684672269221896) (lf 138549740404776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 9002947938064399990804) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 92368640737296) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028331806735) (lf 9371900854828492554298) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 828753594659766310) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88520417992845) (lf 3449251) (lf 88520417992845) (lf 88520417992845)) (node (lf 1107989974287270038) (lf 8264979098121896673304) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9003002018649834406084) (lf 134153036005459) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 1153055658985029712) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462601) (lf 107215269134364) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028280) (lf 954868679756480540) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826971) (lf 1044938476770623496) (lf 1826971) (lf 1826971)) (lf 9445872513900345131228))) (node (node (node (lf 10134560903) (lf 3359007) (lf 10134560903) (lf 10134560903)) (node (lf 10847144904496058220550) (lf 954870336271843392) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906121) (lf 9372080988917983051816) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 107762877497392) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797112474236461066) (lf 3375445) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 15906349197) (lf 9371783738148436525072) (lf 15906349197) (lf 15906349197)) (node (lf 8781650092016033906830) (lf 8265096213702441074752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072813) (lf 140749836845104) (lf 2072813) (lf 2072813))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909018) (lf 9298086838244058185752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 103367511432038938879508502) (lf 846753704886501384) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1040503)) (node (node (lf 3959660571) (lf 10603749406) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620096901280) (lf 1135020364117164060) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 6241755165) (lf 87970325856268) (lf 6241755165) (lf 6241755165)) (lf 9445881521099734106334)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 12482723875) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747289221) (lf 139648580960286) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 936836692953399310) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110510650499207) (lf 3326251) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128485) (lf 1144037463741677664) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 113263388508236) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911015) (lf 17181409440) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431691) (lf 3514795) (lf 113809185431691) (lf 113809185431691)) (node (lf 130854635782286) (lf 1143997876691763224) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085573265) (lf 87970326142988) (lf 123709085573265) (lf 123709085573265)) (node (lf 2089199) (lf 1098981675520393272) (lf 2089199) (lf 2089199))) (node (node (lf 1237015) (lf 1144021517400522768) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 837761893560287260) (lf 35738356244511) (lf 35738356244511)) (node (lf 794713) (lf 1098966279136378888) (lf 794713) (lf 794713)) (lf 8389615723))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 14228414548) (lf 106113677861009) (lf 106113677861009)) (node (lf 13893165191) (lf 8265096195010743402526) (lf 13893165191) (lf 13893165191)) (node (lf 106994141370981130044981282) (lf 103364831641620) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3162431) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 918813493921284112) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 7527136375461634375738) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638012073) (lf 8560036937906308562980) (lf 15638012073) (lf 15638012073))) (node (node (lf 26939175854089) (lf 3342701) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308920467) (lf 109961363914776) (lf 16308920467) (lf 16308920467)) (node (lf 1745107) (lf 134154579869812) (lf 1745107) (lf 1745107)) (node (lf 130857723298000) (lf 140751448539216) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 31337759301653) (lf 1135014318682636312) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564859) (lf 17046683676) (lf 1564859) (lf 1564859)) (node (lf 679963) (lf 936823494652854280) (lf 679963) (lf 679963)) (lf 14020088513050675347548))) (node (node (node (lf 11074117765) (lf 3375385) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 900827140340645946) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 7379562412976084877352) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876069) (lf 103365100175396) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3408201) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 7822176171160722800656) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465414) (lf 7527172407557188288576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1639378441399517284) (lf 8560118003799113007142) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 114909770817679) (lf 3187075) (lf 114909770817679) (lf 114909770817679)) (node (lf 1515577) (lf 7527136356769936703512) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 17181409375) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566549)) (node (node (lf 119309428007061) (lf 116559171977244) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115691421857) (lf 918844280247222300) (lf 106115691421857) (lf 106115691421857)) (node (lf 1663131) (lf 8560226073697495678984) (lf 1663131) (lf 1663131)) (lf 9335178535360133824700))) (node (node (node (lf 13355835527) (lf 3490079) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 1144019869408149568) (lf 15503532199) (lf 15503532199)) (node (lf 8560262138234951729288) (lf 113262180548666) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 17181179952) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787531) (lf 3490133) (lf 112709673787531) (lf 112709673787531)) (node (lf 129754989936780) (lf 7527172381168909221904) (lf 129754989936780) (lf 129754989936780)) (node (lf 44535523155985) (lf 9372081002112122585152) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676941) (lf 129754989428784) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 139651063988259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 9371900836136794882072) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777815) (lf 639585917098639368) (lf 1777815) (lf 1777815)) (lf 17114783987)) (node (node (lf 10671579283) (lf 918841536971112478) (lf 10671579283) (lf 10671579283)) (node (lf 614467) (lf 1144030862041055260) (lf 614467) (lf 614467)) (node (lf 16980386013) (lf 1098966279404814348) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 105014166282383) (lf 12885426211) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412634141899923931268) (lf 9297996769550045495326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709622460577) (lf 846767998940528654) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 84122371432581) (lf 3260721) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 83572547584016) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928820162629) (lf 139651667968076) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 1062953976402378814) (lf 1908841) (lf 1908841))) (node (node (lf 13892722831) (lf 3228003) (lf 13892722831) (lf 13892722831)) (node (lf 167130062790696) (lf 7379409281792660979736) (lf 167130062790696) (lf 167130062790696)) (node (lf 114912724066449) (lf 122606553661476) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040960233) (lf 1153051259327840312) (lf 16040960233) (lf 16040960233))) (node (node (lf 2080563219) (lf 10200834072) (lf 2080563219) (lf 2080563219)) (node (lf 1432179870104240158) (lf 954855485616750620) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 729113) (lf 846766899026231304) (lf 729113) (lf 729113)) (lf 8523833403))) (node (node (node (lf 4630585349) (lf 3162383) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745617040) (lf 15033720928) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729259987013) (lf 9372080983420424912926) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 140748226986004) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3375425) (lf 1006739467) (lf 1006739467)) (node (lf 1044928033423917192) (lf 1143993478645252112) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 9371810782835944980538) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742763) (lf 1044925280483147812) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 3285391) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416606375) (lf 123155503644696) (lf 12416606375) (lf 12416606375)) (node (lf 1744981) (lf 140752454975524) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 140753461805166) (lf 1990771) (lf 1990771))) (node (node (lf 10330573011789929414664) (lf 107212987154460) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551866527) (lf 927843783054671900) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584825608356753915930) (lf 1153019370268934152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1711436585663037532))) (node (node (node (lf 13221798021) (lf 3490073) (lf 13221798021) (lf 13221798021)) (node (lf 1315106069256880132) (lf 1135014320964337722) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128106595147913) (lf 8265006128515753967656) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 103365234393126) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 11476967565) (lf 109960827043856) (lf 11476967565) (lf 11476967565)) (node (lf 100949364644899552838074382) (lf 9371846814931498893376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726093) (lf 1153022671085568042) (lf 15906726093) (lf 15906726093))) (node (node (lf 114909770817673) (lf 3416479) (lf 114909770817673) (lf 114909770817673)) (node (lf 1405158271937216536) (lf 9298023787849274884120) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 680007) (lf 140750642372676) (lf 680007) (lf 680007)) (lf 139104664461525)) (node (node (lf 6789122479188201341064) (lf 138551552344092) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115557171361) (lf 1135017065582231580) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510321749) (lf 1153035862943596552) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902529118))) (node (node (node (lf 22541666164743) (lf 3227941) (lf 22541666164743) (lf 22541666164743)) (node (lf 1384489) (lf 1135017070347386952) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 139650460008506) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 936849888300892216) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13758505101) (lf 3490135) (lf 13758505101) (lf 13758505101)) (node (lf 11476983951) (lf 9372080975723843518480) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 8265096221399022469198) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 1098982770468175920) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15944596496389) (lf 878294295977984016) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010609527555859234970) (lf 756691601501437980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827015) (lf 7674512142180183867400) (lf 1827015) (lf 1827015)) (lf 2023655)) (node (node (lf 12550627467) (lf 1135014319085289502) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 92369580261406) (lf 1613893) (lf 1613893)) (node (lf 1135030266232471756) (lf 140746883989516) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17249067233)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843072142) (lf 13423108168) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302198343) (lf 7822284265248361283614) (lf 5302198343) (lf 5302198343)) (node (lf 8302034753247350751392) (lf 855787292823371790) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110511187370117) (lf 3227955) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168335525) (lf 9297843639466133225488) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 139651802185806) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047028777) (lf 936856485370658884) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671480967) (lf 3211625) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381381648) (lf 9371657641756916432920) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15101206729) (lf 12617777235) (lf 15101206729) (lf 15101206729)) (node (lf 16040927441) (lf 1098982775300456510) (lf 16040927441) (lf 16040927441))) (node (node (lf 10268893319) (lf 837753097467224088) (lf 10268893319) (lf 10268893319)) (node (lf 106115691405471) (lf 12482723868) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272265) (lf 747672308155727880) (lf 15101272265) (lf 15101272265)) (lf 16980598971))) (node (node (node (lf 2483200005) (lf 3408145) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453030032) (lf 16912769148) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 44535120437257) (lf 112161460944936) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 936852086518841364) (lf 1892547) (lf 1892547))) (node (node (lf 5033287691) (lf 3506497) (lf 5033287691) (lf 5033287691)) (node (lf 58827831861259) (lf 7084261372214724771856) (lf 58827831861259) (lf 58827831861259)) (node (lf 8707854109071898132620) (lf 9371864826031473524794) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 855787294299766820) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090457605750796) (lf 3252619) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416508055) (lf 7379535382582227583000) (lf 12416508055) (lf 12416508055)) (node (lf 102762974726248130400632852) (lf 103366441721912) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 9002947964452679057476) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560971784) (lf 548892) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 1144016568389681180) (lf 17114325151) (lf 17114325151)) (node (lf 2056413) (lf 9002839845076273135624) (lf 2056413) (lf 2056413)) (lf 141304224719085))) (node (node (node (lf 2617319431) (lf 3440925) (lf 2617319431) (lf 2617319431)) (node (lf 1026913085091496068) (lf 918841539252813888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595131529) (lf 7600977385056530694184) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 140748898172970) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559941) (lf 3440975) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906201741) (lf 123154966773776) (lf 15906201741) (lf 15906201741)) (node (lf 8781650092566125297862) (lf 9371864829330008408128) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484325) (lf 1153055656434892842) (lf 16980484325) (lf 16980484325))) (node (node (lf 936836693155233932) (lf 3359103) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 106115288604825) (lf 9298059816646293913624) (lf 106115288604825) (lf 106115288604825)) (node (lf 778263) (lf 140753462091886) (lf 778263) (lf 778263)) (lf 134706416615636)) (node (node (lf 7969822190145161576584) (lf 139651063988252) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 869299194305118368) (lf 1135019264605519900) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6241820749) (lf 846754804666581004) (lf 6241820749) (lf 6241820749)) (lf 115457101795695841518534718))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061863) (lf 1008918479804039244) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302214667) (lf 116561118134336) (lf 5302214667) (lf 5302214667)) (node (lf 7449927751) (lf 140749837697080) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204107) (lf 3490139) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040419471) (lf 837753097467166744) (lf 16040419471) (lf 16040419471)) (node (lf 12396644407632368042000) (lf 9371954912317672259668) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1648386740300070990) (lf 140753058463792) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10182981046450943836164) (lf 13087408144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224218816401005428890) (lf 900806791724777500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2023575) (lf 828750301493657608) (lf 2023575) (lf 2023575)) (lf 1693418338862825560)) (node (node (lf 1279072873654468628) (lf 11274838056) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115941660810297348) (lf 102265185058846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778271) (lf 140750105968652) (lf 778271) (lf 778271)) (lf 17249050817))))))
set_option maxRecDepth 524288 in
private def p37014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36ec15f8d991b5e0a2c1208ffd04c609846d4862b1019403e8098dcb201221cc4a78887057e366412082f506060c048078da8a027070c6dd8daf07860afc6cc828b039e40227f1c3151fc621d2804c1c31b760afc6cc8daf05160afc6cc824104a6094432f90091ba94036127900ca02319c43ad500f9ba635cc404c6b9201509960308241201e0994313862b04a62024805500f848221fc440894f12a221cc44482530c52402a30bc56b0ada185a806c16b1f6d402e05e82c49fab212c49b8878919317ac2a548099f7e21ca3a0c9031191150e7f08872895b072c1b043718d0e19321b7c42b0059070e15f8d991b5e070c13c880883870cdc0e141cf90ea3f8c18b41c39b46093c15f8d990482341c6848fd5129e21cc6e2900b04aa00bc0008003008600fc01d8dcd1aee35a41f8816b030a062c0e781c30396150c1b786350e861d047a68581005a10ac0378417095a174c1b881f9066a087a1b7c16b049e0afc6cc824106660d8c1b782611b5222047e582c0a0170afc6cc865f1baa1cfc15f8d990c9e19746e887c50eb5402615f8d99005e010c01f8dcd1aee15140b5818a9fab368c7ea8dae925f374c34086b9125d3fbe35986ce9fcf02dc09580e29fab221c43f82bf1b3209047ea82610c561a0400380611ba635cc16282ff1b513f9612082c09fab0afc6cc8241066e368c13c826290130cdc6d142e38b361602170c6d90c990b5602a8f90857f37147ea82bf053e36ec16a8da9048a09dc6d782e305c237446b486b701720b14443880911220c5c18c83c302563fbc6e54921927e24827efc1f703ea00b27edc39d06ed0afe6e28fd504ee0b546d48da3057e0ab46e7867d1fb624bc4048927123a0b8c1708dd11ad219447f386a10da2373421a848d1f893f6e16a8da90d6e1ae46e88dd30e32375a7e9c3d91bad0afe7ea82771b76368c15f8dcb1b5e0f0c16a8da9048a3f6c7ec8262925f091443f888704ca203600382c4857f3f6c16a8da31b5209147ea8277057e098c16a8da91ba61ae41228881101a22247ef82c4857f0b546d48245125e3f4c7f282bf20113f9616a8da9048a24bc7f2482f92a220ba497cfd51fb60b546d18da904ee222440688811f5a24ba804c2d51b5209148044fdb85aa36a47ed8fdf81723f7a7edcfd51b461a046e9862b05aa36a41228277058a2224406888104c201846b983071b960b546d482451faa09dc31582c5110e20244488dbb1fb636ba804c2c5017a24ba7f2c2c50d6e3f92803c88b10223eb2403c807001d4016121868104c5400e4488316a00304ac18a4fff84d20ae2405c80b001d3ff6121826304c21a040308dd305fe35ca361c6c30ba53fee49f892a9ff33f5c18e441b87e212dc20d4849909224fc4184ff7908e3fd64a7889c90b306f4410c82110b13fce2e684be9fe3227c49f888a8fa31acc33d86cf0c5e249c4a789128f931f242df87d09fdf0c046b94fed87e2106a49ec93712793fae7f189289fcf1adc1228fe69fab0b547ea4fe9905e3f8e4a888929fab37146d48fd51ba21adc12282e11fba35a46e680b9093e196c7f14fe78172127c7f14fe59faa37427f1c6d1124e202444382c4925f0c1c6b9481b903624ba7f0c94f10fd3f7e6b482e11b890b1e05c849f1f620b1a7eec24900ae19d412f4883924e1b42408c8111105246e317881b123513761f9806f09ba1a342194fdb87860c5a7ecc3171faf21fc4a7889084eb193401682750c9a00b43bb81ab06950b5616a8dc49fab0b8c6e24fd39f9e0b0c6b486b705ca37427e8c7c10eb53f3e05c82c09f9b22047e5c95111113f260b383229f8f3efc4164fc587e2015c33a84169f870fc402b867508313f061218262909b05f440bc81710993efe4a78886898715bc1a544bd898616f425e4fbd890a12fa419c90310653eee4188fb9927e231a7dbc73f06653ed649f88769f670bfc39749179022245c3174fb18da2221c4a789269f5f17ac2cc861e9f5b091403082649f5725844334fa98cda1f1a7d3c73f0ebd11ce02f8472903f1d9c3c2881d879625144a388ba8c2f180430c86170fce173426f41bb9292252c40e881f11a6215c225856303753e964a48fa39276234a7d0c6010b3e148430f4f9f8c0214bc2cc85809b370a0c13c8d9a9f3b1804281848109c13e6e3018f729f33117422785809f2f1ea43d3864c9f2b1bac1108f9383e200b2239c67d04cd11b6239856b08d93e461f885450ce2106a360c6c10d7e174a7c7c73b0ffe1d6a7c6c5a303b93e2e2d181de9f13241c7c3c95711d13e162f1853d1f0707f47c0c8eb128e217a7bfc5dd03fa18347bec85d1ef7255c4834f7988ee128a7bbc48909cd157e2b2855f0fb13dd63cf82c9070e0df27b9c42709c93dc621386010a1213827b7c6010a2617b430e4f6d8f3e1f3a7b5c48109713da630287750f4a1fbc17f837c9ecf367c6d582871b613d960de8f6390ce25844274f618bfe07b43cb820f1ebf1f64437890f12d13d763bb864c9eb7079c1b341e18d8a174a0ebc1e10ade075a1bcc43f07fa13fc462895111c90dde1bc85d106ed3d6633d86b90df51bae0d181ef04411b6e36d86eb0c991b7636e86ed0c993d5e0f9821a9eab029c2374f538bf216142eb860e9ea3176427d84a29e9f17642fc84fb0c1716443054f4d818a03242e94f4b848209527a4c04d01f5) (ReplayFast.packedGroup 6 0x802844c7990fd1421e03e81bca10b05e40dc50838b1e177430750818fb24054307507f8a4a188a83ec80120f141ee30383b71ead41e62f78620a0eb3e5c83a50778a66174a83ac3af06f60df41968ffca0e701f400250719e9a00b2837c51109c941b62b0844aa0d717b428c861c8f970e143e5506987f23a7a6b9c1e50f160e54194c1ff065235ca830c60720c1419e30383a520ca019410f50658c0e0e9480d82dd03de00b2831c58d09fa1832830c39f1ead417e2ee8faea0bb044c11f5027916e22fc4b0890f10ce2434813820c919314bc464505b9f5e064c488820d10e3230c43850598bda146c30f50578bba16447d781b920ab2424829c94710a51f2e3cf87caa0a322dc45f8961121e219c486820d0b52183a43bc87704191a4e349895ea09f181c1da8f56a09b0ed4192504b8e1a137a824c605075a086c2e887e8a03b407443347a38f461e8432650478a5e17c42a550458a5e152a821c4030a8d410606b8200a07f080406b8158a07b14bc2a3503b921e243281cc1e703fd40de0dc903583fe40ce44388508c5b07940c9862d041940c67b181b8a05f064c6e740b3871a0f22058c0b1002202ca816c605077e1fa2815c6050e1e0efc3f6502990ce258445b83c8a04f155430750258e1e1f9a811c7890f6540860bc8d098a52342280fc7910f651c0638087070c99405e2fe9016a03b25844824d738bfa35ca80dc607074a40660d4821aa02f183c48289611ae7219c4af8d729aef17a46bb4d998b1614a46cc4da3878e243448788be91d3368c4745015920a404e4b0895ea01f04a40fe50098bea1b943e64fe58762181c7f24ffd85a619327f2c1a91ead35de1c98d769fa709cc1a64faf8b22183a7c8c7d912be25847bdc8b7078d37561c985ff0bb61a446d789550aa6255c483860e9ba7109c2384dd192ae25526e7c5ff071e07b41064dcd91de243c4ad87b29b97038403e8d629b7723a4467c957119d23ae4a388ea9b6b14a42c2853f1f123d4a6d7c5fd0f161a443ec8da992aa368e4ab89629b3314fc0dc8d8791d2255c4284d778bfa1e2c348895512ae21a44b18d73841a15943ec4d6987661fa2684c53f11d6251c42f81fe9a0f1a143f34af38f66183c560cf7b12a9229e2da87b291431d1c3d9486f921e21ba44ec38d0419221e4ab885c90ff1e0c43cc90d121e252a43bc3c7101b219c349c961116d1a463c587b28c5b07fc1abc8670653258442d4325833a3d5a191c6011f5d0b760f8821a84ab010c12a42658be2100c2a4426386a6165c0de41c38d261a442c0400d8f4a002e3ba87e880131fc43f6400584c636bc0e18db5057e366412080091b4609946e7828f0cae2034439894f110e22744898005065200340058fe51b520be46e9867b0c5e1acc16e8dd0800b36bc15f8d9904ca373c147880d10ee24fc4958873129e22744438263038636d4120862d1f9235dc0048da3000a049c1318daf057e366412082c31b520bdc6b9812b1ad2013406380fb05be12346e8865d0da109961328dc485b7252c153c90f10ad0996002812704c636bc1328dcb057e36641538dbb05160f0c406887310ea253c4a888af114e0e5c1ab8207035a361c6eb83db046d0a9e0e18db505b6375439c82bf1b32197c0048da304c60a9c34581c31b6a0afc6cc82411a0e342419f8341064a3e644508dcd126e010c43c42db8012368c153868b04c6070c6da82bf1b32341c684833f06823e646e6804315e6059c6bb82651a12375c3e083d9158100160028da3001336bc15f8d9904f2070c6da826304822034439894f10fe227413080090645001616d8daf1f22375c002893f112a0c627c8c2651b9636bc6c383c31b760f0413181c31b6a0afc6cc8277051e373c2568d77007e059c579c68b038636d415f8d990482341c684833f06820c8c7cc88a11b9a24dc330887990f2095a444c88912a2224c18d42db9bae0b6c49f800495830a9c33283610ec21d6c1a081cb0e3a3ebc39e87ef10090b6e6d78895063500161318daf057e366443b889f101a0a3c6e781c31b6a0afc6cc87231ba2197400242639b5e0afc6cc8dc51f220a2c6dd8fd304ca372c0e18db506ca36a413182f91ba60bdc16d8daf057e36646b48d7302563ff46e886b30cba37141b18ac10636224c4a889290d9e1eb41c54ac1857e366413282631b96070c6da83651b520bdc16d815d1b5e35a46b9812b1f2209dc1458dbb051e373c7fe82f9071e0e446e8868b1ad2341c684833f06823e646e684bd093e2b048048af29f33199c7cc86b0a0131fbc2e882209ffb372c0e18db506ca36a416ec2dd1b893e464068daf04ca372c0e18db506ca36a413182f71ae60b6c6b4812b10ea2544497c89306310b6e1328dcb038636d41b28da905b63712131c2651b96070c6da83651b5236bc15f8d990482368c13c892f1ae60bfc6e986811f22098a497cdaf057e36646d18279048201847c88260800b0904191800504ad099613282bf1b3236bc14582791b760cf46d14265857e366412082651b460bd418183011b52374c6b98809111624fc43b880c84cb3ff46d482bf1b32203413288731ae6253c183892e9ffb0bf46e986811f823e4643f894f10e6203615f8d9904820944129802f008600fc01d865d0cbe37346bb8d691ba2375425b8f908387403c6d1900910e6253c443887f0386)) (q (ReplayFast.packedGroup 6 0x1876300861c8a9f14bc2a745498a5e15222a6c52f0a99122e1fa848a882b0fc420a519d818a3d2220bc3f1082d138630184e08c4b1804312443387e610ca271c60309c5137e30184de89cb180c27244e78c06139a3f7c6050fdd1f9e30287e68fd718143f54333849e0cca10fc607043d086630382188437181c10d421d8c0e08723f4c6050fd11fb630287ec8a27167c28950dd876243723fac3a70fe93dbe2cf8f6e8dd7181c375519b833607628a2c4f9228946660d483b90443181c1105197885216028cac20b0b661342305c5910bf206f482a860a90b321644885193a12e1e0a8c8c2730d29463e02280a8a31b055c05851778bb61e2c3b39176a1ff14bc3ab90fe9a0f1dcc683518b8eae1d5438045478d3e151a8c4c6870d61461e30184270b01427e0ed81df0302427a8c2c3b103520d1a8c1c6c9097941ae34b84688a2718042f685130c3d417e0d08f8c9ff717a44a448c78da23fec4634faf8bd240e26b4c8ef12b52bce300906a919f107c7bc8447119e235a4a4c1e503fd24363c585e90f65234e2fc8af290af18143d28d6890a717e47d7890d1212243c4a3894b10a6458a42ac5f920bd151e29780810b2e0d544a485650ac206f442a88571276243c469894b08921e1c1fb87470a8d42ee2cb85e92175458e2cb835501021a7c8b1507b833a41ea307c5f90c1d45de2c79176a3031e4484d517fa06a06d287bc19321ed2526297859706aa1a7c8be87850ac625244a5893b121e234c42b8449036a0fdc0b88548a2fb165c1aa80810d3e06f416d8784864b18041138324a2f71d9c3c585e922f316243a791778f0625564a1895712aa1eca8bac519097145ce4a1877ea2e317fc0c9820ca2df178c0bc9038a2db13c487d516b921a243c45f8351079945a60b890448d2705c40ed43c58d260f123cec79d0f361932468c94711a114f6294817920723e0429e48c3a0aa06d2432c8c310c9459e2f18179036a40cc81c510f8bde443a8b2c5ef20fd458e89981bca2c30674111915f814607627b9c7111ee545760898160a2071e6488150b58bfa1e5c85a50b18c0217bc858515b8f0a25044afc9610bfa257c3ec50798c0241e28acc7fd2275227e49f889ea2af21e43c2515581c235aa8a9c5dd0f2e45460f38395202f405c8a7c5550aa63d7a8a6c0e11bd941fe300822b20fd429e3cc87f1001521764ab885d214d452e3cc90258c0a1dd481251498b1e1e5c1ca9016a287181c8a151478f32002a8a2c69f00fe0fe4226400b8c0e0ef40055143877e086a466c1bf1199450609f829702793dce3038f72a27f03d40164f7382463dca89ec5290a7944ee30385ef0b42089c310510ba2160f3289cc6010c42187489bc525046d44d62f181791b3142ce2ff90b2a26715943c25131910e22e2897c5e321e543ee20f844aa1b3179c86c4d098bc63422433c3930ece0d442ff81930b2e43ec433512d914620560078903102944ae2ee81e520b717fc82d5129832606e22a5c52f0be6152a44ec5ff1139449e1c983c6a24b028c891c52302c122763b18565113a0d1a890c07b037942e630290b8a23f241c88ec95710ba0802881c38d2205446e85581d8a23306847c551178342160288ac1a103b1412e213904aa22711ac888c57d03b143f64a2894721f923be48788ee91b7180483f4845918621120dfc96111b506d60df85550369443e3fe9090a09b1804113904ca2071814881510d8b6a169c0ff510b8372414c45d50438a5e410a884c0e109de04fa132c52f04c9441e34f859300fe107c279844aa20b23041e651038fe2002a880c5f50dca1f1a87fc4090a8d43f645d83cc9eaf0ec40d481f30c0e3d5c82e8220a10b162c8424f679d960a747b350fb92c222dc4a0884f07961e1414d81bca1f3142c7cd50f78f221d9c87350f5832621da879c17903fd21de2ff8876a1e31a44877c783068b0d144aa480d871e064c1e3880d1b9d43b63fb8f20a1d7374445c400d8c020ecc3fb800ca1d31e5c873c3951ebd439640183e09ebf17f47af50c58b2e4312871c5970bd214a40bc874f0a7e438685087829f2317f47c850df874e18143fc800ca17714a40bc90baa1bb181c0d481f30441436e2be857b068d436607081fca1af1ffc1f050d58eea42b630290aca1a712042e950ad876642b2868c775219318143cc83bb2191433e30283b30fe20032866c1810059432e06b813ca1931fc43f450c78eaa1932840c5f90bb61e2c840486790ce257c10685b50fb143160dc82db0f05430e1cd86010ff600321a2c95712850d0e1a1857f06894306431890f12b542fe2f1817903263662836d06d0efd3d7e7af820c8feb1dd43fa5089834216740ed47f58c0a1fd4844437b8b7e17041bd50bd8a5242ee3a7853ea1730ecc00650b78bd2165c3a79020a16b1d9c1c88f90a167083440683caa06f165c2f18179206d42c63fe8620a15f1a4c1e450ad8f4a1c3c3f750ab82e207fa854c6e50981429e0708200a03317042dc9018a14b028c7c550a38c02200c83f50a19f0e250a84fc097011600b284ec7671b5d426e2fc858f0bb62bca455c957115542664a18782a12f404c4a048f392c223cc2b350958ede1dcc326454b8b3a152a849c7470f054246300851f0b3e1872460c8c31181423e4b388e192762382846c6e50a3a12fa845c1790e9e36627a8cf510b66) (q (ReplayFast.packedGroup 6 0x4a7e7be860ea53b252c81d860ea5371cf43ad52998202383a94bc6e50dbe105a94ac9130f054a4e3d287eea52301d40ef528f8342077a946c42709bd417e053835d20bd474e4438dd123a54a2e23b88f6a513014420a52878afe076a942c101041d4a0e20f91a6a3bf175c2c284f707f2477a8f2d1e50a7d4a0620c866d097d49fe110927d8232047c016527b81fa49e6282848123dd49de23d847923813dae2828f6a910718bc44146b58d6a23da836c07f0d3e41b293ac711127549ce80e860ca4e302840eb526f8d921302936c32d0e8949ae2b5857d03b949a60c7820aa4cf19d47f652658afe077a931c56309a1498627691a6a4bf16cc105522187ee1d1c81e5147a44221423f9c7f3228d49762bd84e6a4430384910525b8202251292cd0e10a7d495e3b386f30fad49561ca9170a4a7014420b52518902493e38884dea49b414c906524b8afe086a923c1a9248d361e6c3853ea493234422352478772086a905c5950e8e153c1fb844d2416111a922c5630379490e13787770d29490602580aaa47f035c260523d8eea0ef43f7523b81fa088291cc8d910c140b63cc902ca46f01940555235815648ce00e8184a4631e943f4522f91c221b2916c79d0ba548ae3c587d6a45315943c152278d2e11ba912c04b008a12f2911c5cd097e12e40288418a443179c44388d703fa16cc25146db8db6120c25c521f8b621f5a90ec5b50fb1452e3f9914aa04f166481347038c9a121c38184dea437258c6e891baa3f31e2c2f4874f1b9a42ea40cc7670f16159c40c896512b2252c8fc52198f161d9c3eb521783e6088290ac0470155484e0118184a423011425d520f8ace483643588df2015482e2b1877d037948263cb92078ece1f628b4c74722d148161fc91eca407121425d52018ece42028ffc41f09a147f60258414a3f7019482880aaa04306ac81051f98fae1dfc3d786f30d2e1b2439751f792d221bc10851f5822e138a7c1c5e902f23e0c85d51f3822e05828f8c19303ca082a8f7c71109c547b62eb874f1ea647ae7c4853aa3d3177430781e5120a3eac10551e7a02a183a8f2cf87120e183a8f1c8d911d9478607e84d2a3bf44f47c391dd920e18328edc8f912d147468e887eea3b31d9c8ebc78b0fb147562e784e6a3a744343d951d18de613528e7c9590f6547363388416a397035c07e815a8ec3120426f475d8ec218d43ae50998b161d3c2f0853f1b323e1c2b290989fc73f8c7a551c988ee13428e3c5b309a147163068f890a7d470e0d1816e9b7736ec223509f8bce05e484283f9213d470640a88fea3631fcc8d851bf8eea1fa28dec667082d44ce82989130b2e44cc84251bb8bd2407a8dcc59702f242ec6c3cd87036d46de1348310a36b09a41a551b3899623da423c6971ffd201e4038846a3631dd43cc87e8a35f3eac8d6c9050c2546ae3cc87e6a353205c44c518ba3161f9a8d3c477099d46862ee91a0a32b12842d887b4a293015420b5067a0ce03928a2c11321b943de24084e0a13f361c89e508384d20d0a837c6670825419e4078830a0cb21ec41980eaa0c705c48235057815e4146023804b0a91412e0d5806b0b01409e2f5861ca0430694016500b8bf646527f7c59d213d0b1e32d82c686f30fac1bc4fcf835241927e4c1a920cd35ce2f48d729f2b17e482b4f858bf24142316c5ff0c593dfe2f190209ed317e481341bb8b2a06ea7b0c6071f2936d62948f849b3717e47bf496183da43da4abc1ed229125462c39144929f175c6da4947875e3da24a2c3951ec124fe285904a9277180c83749398bf2418a12ac66104a924de2fc9082926319447f740098c0a0022494c243201512b61eb84ac924b0a046cd4919848e3f22239c28908e5243e1228fce841f17fc107426184860982309c5f90c250c9e1238326858b091416242c1848a0b02161c24505850ff61f583fc87ff0fac1ff440187d61002129c24104a5095e120825689a317ec268453f8a5214fa29dc5290a7518462fc86108fb317f43ec420b8bfe082a108c5ff04211f6e2fe87da8faf17f43eb47df8bfa1f7a26bc5fb09ad13562fd84d4899f17ec26744d38bf6134a128c24104a123e648788f89033243c40c4843921e210a431c90f10c5203e49f880e904f24fc41348fd92a223f2405c951101523164a888c490eb254443a491592a224a246cc93b11b1210649d88408acf251c2b34913928e251247ac95711e9235e4ab88d691ef258447b48a992c222a245ac8b51271240e45a8924919722d4465483b920620ea414c9031051212e49b884a8c5f253c3174807929e201a480c94f126122be4a788ae906f253c41b462f922618ba47fc9190c5d23f648a862e8b6f24042db48fb91fa16da47cc8ff0b6d23de47c85b691eb23ec2db456791ea159a40cc8f70acd003e40c800e9027204c007480f901e003a8d2c76721cf1e5c0f690e6a34719f4133c24304cd3f463328fd0841b17fc10651a18b2218362fc860ca087166c2f89042a33f067410d47dd8bfa1f7287fc5f321fd341e3028d06a0b3180482c51658ffa45928b0c5a322c13dce2858f7285bb181c16e50a3846a428a83ec60120f9202612288089f4f19cc7d34fb7849e3eda7bbc6031eed097e124825e88270fc4209441987e210623a2c5330e8905be29a816e8c47180431146218c02188230fc6010c3d) (ReplayFast.packedGroup 6 0x17c424085050dc2500e20684b8a45b17d4916540188be199c0258418a59f13bc9674f818a7e3e0486c53ff8b1a13c430640cb82d2032c01653cd8b1a4f329fec58d0c251f4632887d0a7f7144439753f98aa2158c306901d04194fde2ce8097030607629d3c5dd1b46183a84bc04b0cce117c20b4ead8ece425a6cfc66d0ce21f226cac4f7274d364e6ca828f05060a6c6c94d959b2a0a5413e8d9e9b2b3ab46ca53f5886a0ff29f9c1c9015147162c291c4a7e30d9476e53ef908a24429f6c2250435050e0708142a7d7140c30e53e9846641f2939d27304153ea62f987571f5240f28eec88723b921e643c8784a7cf0274048802c9d5b0a247565157a2ae183a9f2d03d031508162f585990c4107ee0fd85a904094f8e23482b108d54f862c7860ea7bf17cc36f87570f8d4f7626985a50c1940ae2b6902aa7b7134460353338d5e4cca9ecc5d90c194f5e02893d5818603ea9e9c74720853d4648388d7110e17747a84807818e03ea26cc52707db1cd426c872c83d7014c2a741e980a6015c2a4417f8c72005c32481850eb64112019c03322e208442d781e503d607a402e856702fe0fb440353d18dca1cd29e7c5db0bb232529e6c5db0c1916ae43688e110d617fc080841f0ace16ac26853cb8b2e06e29e4c73f278f19ac3ad53c58b3217ac9ded03d277a41129e1c5f10a9d4f063ad86710a914efe822903d02d64ef602a8184a77716fc2e0837ca7730b2417550978f06425c3eb53b78f3a4a6a9dac01101f54ece244802ca7631394271857d275f173c11042658b3609929d6c59b08e13e4e02680510a91069e0d1821f043a069c7c95359821a0444016408d81320234016533589fa4d6247fc70d1939205e9b08c8a89431644307407989ee176c2c885f90c1606e4019843b00f2110447985ab0a5a128c25086cb11fe205c99a53ab814a05829d4c6a1120621f2925c22924954e9e1fc85d71ef2235c8ee53a58f2e4c829d1c1f304394e862b7857d08dd4e7e28b846ca73b12e42e69100a737064c98d5361814a4d829a8c76726a10f4e1e883d2a7331ffc80441a383de068c10d51e58bae47929cbd2c507f94e562918162a38707bc8e153938dce1cd29c8c2c905dd4c3606f930c92471a84042882912454e3e02280faa71b13b49c5c47709a54e263a390c4a70f1b9c3e64dfb81c237ea9c2c2c906ed4a862cf92a0a70717343f54437886e14ea9b8c5ed26e14e062c4859316b54dfe1ce83e2a0931fec824524b8752044c10f5049a49618842b6856f2091492e2e085bf075a492c9bec3ad0fd14dee1d4821ea64b1b2499250e18e9e438299cc5ed26714de62cf85210c494d061c19340a6ef07948b8537592261e129b9c6e70f914dc628d8622a6df03842f38200a6db1e443da536b8b3e147c31253698ece438a9b3c3f90e9e3d0a870d0e10a754d9624585d2a6c70eac3f64dcd8bc21d3c6e6853ea6c31abc291846ca6bf15bc310535d8e9e32829adc6e705e511862c78460a063064c8189170a6b301f430553578b4e183a344d0150c1911862c4859716d5114e23084530b011a1e34486870b014d56339875ea60f19949835353848a0952990d3210c194d462eb925887a70f4c747534f9ad21a428c9c78b23261f629a6c78310f321e4306534b8b2e244c82987850aca06e29a4c1011ad94d1e1fc91e2a68b02f416053438a1a188a9a0c39d267f0b241be533d85920ba299dc5890e9e178492c53398a32188a99bc59f0c413f2e7e58892a66b05fc06e88149c0f079c2f482009adb376c6b681351c0d4cce213850b08e14cc62c78d9a929317744a44f859f0a0f1a97ec5dd25fa24da88cc0a706ba4462997c0e11bf14cb640d86d0a657079c1005223a21e17bc28c86e524464022994c78b072a46ec6d487d8a64f200c97b53258de61cb2874c767032607948745323a1761e2c3a78dcca643257c482531f86aa01ec0da418d8bea1b9425c4189831a00540c4531d89f603846cd531b82f23e5298cc74f0f054c5e97e8f52a62b1d3c3d953138a3a05727c4cf531f1242ea807c0130155361e0c981e50b1605e42f18d870a7e239c4788fab10ca403c105531183ce42da987c8f710b54c3607080d907fa232c007530b819a00b2984c09500594c1e33187c8a60b1204981c12309cd4c067be8854a5ff05e42f1885525fb241c4438948a5f7143497cc7110e654bde1d392f58eea4b9a979c5bd0c394bc61d190d6a2430d5489052ef8a0a138a976c3f50ba54bae3a7909aa5d30d641f052e78e1e1fb2972c8791ea54b8e1ce83e0a5c3175c30652df8e1a137a96ec27100594b6e3d187e6a5b31d9c3c152d784d20ad2356c6a70d5a193296ac71506214b4e47f874107f90a9e15381bca5a33eec1fe525f8202497c26952cf820204f2966c10104154b2e6e885e10f6549560f69254a5930e8c1f052c7851a3b9a962c8cb10f94b0e822903d0f8e060c960c66d082d4afe28c8322a57b079410652bb8866160295cc75d1e714ade08091fea3c7177c7bc91e30a754ad629d90a1a1421dfa46ac8f711a94ace3c888f6a56317b4957c5190c3d4ab648988d10ace1e14225818f25230d3c94852ab91c621c410752a990b63eac0df92a7a4c6082a952c42f02423e7288ed11d11b94a8e31e875a85ab029c28f86af0b424a8423682d524d54a86357851f08e1)))) (q (q (ReplayFast.packedGroup 6 0x548636482eeaa3f1c2c34a551d8ce6097aa8dc3551889546628884e2aa2f0b24187551587463c82a89c76729d1544628891f58e2247d2a87c4f9083e539aa86c2692a170b2418555098ece45f27bbcf7709ca541e090802caa0b176430755039582407a43fc76710fd540614d8780a9ff244c96c4f9b8a163e6aa79c0750d2e53ca3b9c77325cd130e2b684c2a9fb1dcca7e429d85320a740a054fd8ff20eac97354fb872a482297ac3a307bd0b2e18882cb061d48c61d387f925e90e861d09230a967142ca5954f987f23d023d7cdd11f0e17942c4874f0a761ebca5a51eb89ee0fe48f5860ca9ef19cc3ad54f586ee0cdc18547af89221ebaa79c3591ffd09d616982d104e953c62ec84a0a74b0e549d25055a252415425054ef8ada15bc7bf54eda0a207621a2c3450f0153ae1a98b2ea9d3064c87350eba1d60f226e9c59f0a12374a40fc39329b2155440f54e788ee0404105922f09a13b8e7718e60a9a3534473954e5a1d60f32a6fc39329be535e7d5901329ad538e1c988770b6a3e4277ecf011cda186c77e50b383da0e3c85954e186660d32a6fc3531ef553763bb842d1f3d536e1d78f74a9b31d9c1c983cb216622dc2da895ea613167c284842708d211c40259308a9af0e4c773d2070b6a45c21e2c391078a5292771cee30c363b9a7b1c38f032651b47b18262a9ab3eac809820f0b6a481aa69c59706a61e12a68cf0b0c363c42a67c3450f5d533635286ab0f45532e38783bb06215326641874f18fd531e1f985310b015316a6084ed17a1530e07680f30059466e2ce81812335530627584f717c952f60888271297952fe0cd816ea50f15b49434073833e01ca8f9c51123e515ce2b9853306660d22a4cc1a12932077a888c56b222152f62158072a92b0e4c1c88bfea917028ca4a948aa977019402280aca973258c4558366a96f147c30f54b58a52273e2ef88f48113273c4e8802c810f021c00080888f031e042a98786a9671c44946538ba11e4e2a959c1ed256552c60d080a106ba077a8dac3bb0eea06841ae91b49eef04747bb54ad93ea27dc01653a3876a4e8a9afc3912959087610e821f0b824d7aa57c767072636ba7cdc7111f3552b63b385df0e9e36baa55c5e507f24382a54c1a90772087aa53c56b0c3d4eae29193aaa84f143c30f856b0ade13842e78218a82f0a0ca0b53518b1e4d42911c7fd244544862cb9120a40b163490253f3808e4fca9f6c293284d47162eb91c4a3db16148f64d7783ca35da9f5c5ed27d54e060ce93eca287165c9c0493f8352450a12ac605127d09061208254a0c3067483054738b3251ca9f4c5a127d141261169048a1ff166c87f54a58f2e0e44903508b8bd2422aa07c35b0342503aa44c78b0726405a456c367115a22ac437896329114ece27284e3085e4ecaa51c7f907c152861198204a0c3089483047738ee61dbc3d187010fd50b8e29782e2899f13c420f84cea1e33eac2ff87911b9e07b42ad88f692171d9c878445180d6114421944a789f6129c48592e0a93f07cc303879f0bea174aa4ec1f30431526e23b9410a93315b41a4549794661d3c52154958c7e18dc6c986b0a927147425d4dcd8b0a3732a48c9631ba21ebaa47c5990bd640f2a46c3f10c8e18dc2ce875b207942a63d585d29d6f1d9c9d24eaf8ba21f326c9c523215124966c98eb7124a3abc1468da4a9170fc41f985a308dd52260f69487872a1f64a42c5650419483e20f81010ece483aa41c51d031952061d183e29eab168c1f883f30d5e3d52a3fc6050a620fcc88bc775222d51f63cf85d2a50b0e54942547b8a0a06361f883f50319242e46c890aa1530fc41f980a30b4611aa765c3f107ea17d48544eb79b2636c475b827b1d95447e2eb911f25c151e65418a7907f22a22a3bc3532795043e087848909c151d634b872ca8e717ac2a44f7f84d20ebc1a547b78b163dfa35fc6850d7e19323d8c7b10b4e1eda80ec611203a083a82dc5a70b6a416a20dc0510cda106aa38c70b0e0a193296ec2690691232e62a874f18b111ce03088ca8487090c23945698c0215e4303856925ba076aa37c827111551b60f69170a8d702847ff4d958b263652a34c0a10475519e414887aa8cb119405652dd847a05440ee42cb85964b72a31c6e70f9d518635b82c4a8bf1acc368545d82520174041545b84d20acaa2cc5db12ad515e41980e2a8ab175c4ab5453862e22544088fc0a2a317a43c89150a8a3017ca1d544f817a0b12a26c05f04cd5126301860701865122a25c6b9058951260a2942aa88f19ec350544580c250eaa21c06104c131361c98c4ca8830184133543f90e650f67f08260a8771a041335439817a5072a1bc061234550d60f285dd03f950ce3b38944a863163c30952e18b0a4b82801cfbf200550be0428827112950b64818884a8570194092541b817a506c18a425180760942a14c5a10c41509e14782951b55509601a8f4aa75319ec32b93a9284700ec7a554219f8a105c02582baa83f116c7e2541d8d720c64a0dcfcb0589505e0309416a8330c647f480e4a82f19f4465c3191fae099a313c6270c561b42415c085119620aaa0ac0b90589504e2d0823120b146be08084f5235e083aa08c41f09e2134253dca7d14f600b2a07c5a10466076aa06c12321b9502e11783dea81301140a293d4a80f1c2421684dea80b) (ReplayFast.packedGroup 6 0x11d423b80fd1d0e3274394871d09c557661c783bb1d01148629095e90a4218241e0909fa1aa427a8afc3c1213f20146558f7b872625961d78e9c8a433dec290909f175207946508c872bda123e2c98a2d0bca17fc3b3803307261e2cad494af2bc22cd47af896312ca1df42d0855b0ac6374447a92ad091e1ed284fcca31ef714843ae8f7b0312427c3a78eab1c6a57bc84f874f22bd427e2c48bad19162ce41a98193213d449629287f70c493dee2c485210eba3dec3a78eab2bb207946bb8d0902e244942d095f11a6234bc0d083b30eea0764949858120961a3438a8432abe3123464683f903423a848fe81d8abb31d747bd874f1d5614845d18bab07f2576447390132b5238b27bdc521175a329c64583f90b4207942c481a11ef60d3c1a881df03b6311c050817115c203846da4f7b83ca3dec0068cab07261d9c3a8874b147a29042ef85892b223e441e3819703321e5445b88b91176404c44389130fba07fc10087850cf605ec06e91c09ef7322c1fc85a10eba12347558ea12bb21fdc20a88e71956012c02a8fab072607640c7820c8a433dec2908ca319422cd451680332bd914867bd81890a421d3c3ae8eab1c6a457caf7c1791aee2cdc3fb8b3aa2bf3aac57e8bab243a38b63fb8bae8a43177c1e08bad194e2ce40bc81e506a6064ca3b8e2d109e21441b08fab110e082c86c81fd01fa2b8406b8521014a056a7bdd15f1ef6328488c95dd2bc257b60068ca4abc31d9c1c9878b1f21457e6518f7b9ef61d743a78eab224a06843a78eab0b12168c28f87f70c3e3a8c2de95e107262ebc0f294b31a12327c0b884ef22bd57863a795eca2bf457c5715125878257827bdc75d2bde574c88c8c4706a24dac3fb8cab07264494a6a8f7aa24b168c28f861f0b7a03f47b88c9d0202449457055ef9d56329caf787f7195557be1c995ed875e3a6aaf5cb39205e31d2af4c5d90b1e183c48290132b521d74af490d52ac53aa6304874f1d56573c75455e987821824af08eaaabcf0e3c1e355e586a20c4c1e551c989da4722754c6090e9e47b47518eab092e2014754877507661c6494955e386a2311aaf0d0d51009577e1c6950caa7f1dd41d9953eabbb0d4462155db87f2576240ec3931039568623b95a0abb316242ef853aabaf46d46224e1d9bee36cc0948e1cabab0ebc8db5333814e4cca40ec76729b2155440e55d3a6ba329a8cbc777232d56c608084772b613ffe3578ffeaba341440ee55cf900a1c84ae6c77507664a4aae5c66d082557260d095c786ba07720acc0fd02b1444688884deab8b0d747ff55c386ba49c2ae0c565042156fe2c985df07f214ec3be8444ab7b03f4a6a55bb88ee0404ad055b98ece496aadbc7fd2b6b143481352b58b124ad2411c5ff03da208aad9c59f0a121872955c10125564ada94ac767294a439c4b285552529565e7e29597082d56c6108922f2b4156be3ba83bb2b11207640e8782ab5b040423b83932b52259c4b488e110de56842b182108d8b1b142454f7989de3de2ad5cf970ba556a61c991d8ab4f040423b85e50bfe07b41c78791041e5604434855b11e956964899228ab471d3ca4855a189de1342252d57d09494ade27c8477256d567e07e80d700ea0562464c599119156762cf84270a1211aa1b7c3f306dd566e3fe9386ab3310ec2b355978cda0baaacac17128e5564e2cc8f932a9956463b394e2ab1f20bc4125221922623443c3922108891f463e88444ab1b1dd41dd87eea49b01f4080841f249a098aac5c77507764b9a16dc78705b6098a90ec3530b2e1d9c1c9921c9eef109c7bb55898fee4b9aac3c3131dc5561628687110e5d185e3fb870d0a1a4d0c30b861cab0317fcac055838eea1f9aac0c477020213bca73820b0aae23d4434557f8fee4242abec3f72af71d1ca4755798d5e1cbaabbcc69234a3212abac525064555ce3c58791196d55c623b94b4aadf0e349c2543d8e1e1fba0dcc757208900ce1a981930b2e17fc3b383930f161f64773896512d22504427886f0f06098c0dc874f00653b9e7d590131dcd1b7e3ab86df0f9d114e22986b0a3b709a418448238f2e476ca524087810e017ca1e8822a34f11dc0df88f70aae469a65ad56f196a0e4c665556f871e0e5467655198e1a5462ab6c6392ad719243ad55698dc619cc1765567809e5472951c631254555961a9880ca15318dc323875a8c8b191c32283f52151558e3a78ca4a4b3162492c556189ce1c84270555fa6ba3aaaaaec34b06861dc4199539581464e5254ecb2700fe2a721f3c35907cd499e02b9266857710542098fc50096199c15d555b80fa3642aacc0b11b21367e6cf8412aaaf1d9c3cb839522b55556029825ea43b1e0c4a08fab202648748b8555382d60ccaaa8c7770ee21b72aa7cfc5291d55362cc88c9239a51caaa5c45b20a2105aaa4c249049a0ba2aa3c26906160d0c15e832106d546f622c91bcaa8b162485e5543866e0c22aa0c66f04bd54fe38a9292aa7b1d9c0c9917caa77200c1f355398ada15bc1a350c583264312319c6330c861d6aa9bc10109a154d603280a8a9231e2ca4855338ff60e9c8df551baa362cdaa98c34306960694199552f83264b32a48d49123b154b639f94f6a56717fc959552b8b12164c6785529885611c2a93c07502c1549627693d8a99f533c3c148fb91d623eaa91c7f907c9)) (q (ReplayFast.packedGroup 6 0x32ac8a9915f18e93a662c783930ece064ca6b905b144724149ba8f5e88f311e40198c950bda288c7f88b38944700cc23c8c950a424afc6518cab06a6064ca6b884f210a2eb2019c52107823a64ad489692076288c402909f00661d74aaf4033ab5225a481d909f146a00cc59b8963110e57841a79089175605c47fd509f8b1e4d32511ce9908f2288c2d092b10b4256a44b188872bc20d3c0d081db02e23fec5d2508b8bc25512511c47914464afc845874f1aee487457e508b945a00cc59a4a23944600cc5984e998a4211e41e08c9721162b8c74c880519524abc2c7934d1212414c84f8b3b24920d3c8448a11175d49262908479192e422c57183c11d3220149578ca90b1e4d344849053213e2cec73f8ca90b1e4d3448888c106ba0f341898c48a13f0d4c0c98263279601f40b8826519193a66290908b15c611e464b8513257e32343ae95630a323a8c2798e99193d422e29083c121162014654858f0bb64d34482890712123eac4439053213e2cec9578baf24924bf41a7817121114abe3ae95631d554926290908b1952163c9a689111182579c63b83c1100a39fc23c8c970bb624147d58907110e2424829909f16762ebc0f2820106ba035c164851d0dd20bb47ee84bca13f064c1318075175e0794100820b01ae0562845c52108f2325ca0992bf167632941a9819321162eba811c40301464e7a7f8c5a1255d3a6638894a68c9f178480f45218782148486a8ff118e91486290864f0eba3a64ab2838f03da569c3a7935d166a176c7b491b52bba579a74cc64f0eba4354290877518e631c42c785db269a1d3c4838dd1204657b4ad3464f8c9e0e3c86a958c942305c497e464fa1aa14849e78c730b1e4d3448488d11422285423c92490eea1f4c1dd943d0e1e17343d08e990c9e427a9e7d0d50a4231cc2c7934d121223445088a1508f249243ba95ed0f12173484d8747213f410c635909f18de501428294070f45427e1e084f1279e1474569909f220e55f459553cf87163a12924cc9318da4f3c0f6838f2aca3da4af383512491569e1dd8e9aa1d71e4487587b2a94f17b428194a70ec1148686a8520ab1b0f041dd838b1d0155f68da8c38aa0b096c33b48c5987a2b5ca75859d2961193e3ae875b0a6e193c370840d0ce6199474b8e911ca23a5435980430cf61be420088c5126505fe014817ea96f1034a4753f982e23422924cc3f236a2cc2363d24912110b4e32686d709060b4c36353758b52183a94dc5cd0b7e410c201929b0cd612e29a6c5db0c1d493645a887ca453163c9a65131ab9e42e288ec70f2b19439e45d89130f011b062e986c10915427e0c9924c9cbf1fdc99c485d8eea5622290c7f71ce1123e2aa922888f744c443b447988f2217423d8c7519560e3c3b3879721ce481c2aa89692076123ca828ca6891f217423d8c75071e11e46558797240e258c44381ed091e55d4570936f175911ee23c885d078211ec4028e5e88f711e442e848f064616642f5957509d252dc2868521174e2a9cad38b9e88f32174247852f0bfe11ec23c8c7515c207b41c7911d194e163c2ec860f09f646bc9fc8905121232747d595eb1b9e16740c7855b0aca1dd48c391b51916311c34f92ac9fe30e2caec447b90ba123c88e847918ea329c1c7858f0bb2183c4828fab2bd61674a5895e888f344742f2909f1756163c3078905120e3eac4548dd126ea07b41c7879121e2373c80f836706d211e423d81970e920c9c7f882c4a6eb427c42e8b9ea13f21741e0838b223a576442e83c10716347c0f285e5091e17fc639858f0c1e4bf43ba8905120e24440b888871ba2230410090110f1257b489583c716560d3c84450118bca23dc24a87b49ef715949ba4e718782397e1c58e8e913f1524808904490bb427c2f283c121aa227c73888051cbe17940f28f7b0b1e183ca44890710ba2b8a738c89f21aa427c24783230b3217ac27494b70a1a14845d78aa72b5a2e9a290c5e50bfe0794290876707261e2cad48f5f12c6156c443957d11ea1254100452183ca2b8c6468521193d227e86a848f2aea427c2f2889f1cbf2eac2c7860f120a404cad48bae913f43541e0848f2aea201484f85e503ca57dc2c7860f25fa241c443820101ae03747378d35024e0d8c29783c1075e0b2474e8e5f07860b0473f888b1f7e227c4488919063239c413b833b06720cdc1b0830b061216749ca95eeabef32a451a80332bc22cdc1a8859d296231127bdcf7b1951447688e848eaafb235c6e891952afa1ec28cac5e5232943068608200ab2b0fdcaca559f84160804acf8262abeb1c4439655f38a461cd2af8c26906c14aa6080847725520802ad2c2c905d944c645d85552b49427e1e091310c12427aaf7c4dd0b0144c62478ca7175a0c8c2cc85eb03ca44c4aba8cab296e1434570839319164aac64e5131891e329c88ec7f70409208e89883cc8a43038488e92b6891f148441195ef0bca123c2c7860f120a24447d59013118256a46388ca5071e579ca3695dd236a2cd2247d5ef104614841e0838b194231c40f6838f1d023a3caf895dd06a62cd488c8c87091e0eec65255f198e242d43fb8ca4abdf208c65155ed871a50f2af4cbad188e0d449d348238a421d741e0838b10463a363a78e8c904714841e0838b0bbe14a43ae8c751d1e3a34aec8cab0ece42d441189450efa) (q (ReplayFast.packedGroup 6 0x2d544a189070efe4ffc5e28481022e1d9ca8c8bcc96ab1e449654701840614740ac94131a4e00cc4e389c50f0e16243a785e10a6e028c2d181a1214a07643ae834f02e2444c85e93510ec63e1c4758bcd128625643c0901f0d2e2ec423687a524da101438041598f0e16243a7820302b200cc2ff851d160207945aa85ed20b2144c72f8b4d16b21e2c3b393291a522cf41a78d2f12861dfc34f8f829a5f16243a785e10a52221c7c388f50a7611d41fb904109752d560f2851d0b121d3c2f08b55269a34768f6890707ee460a5a8c34f0f091e1e6978787006631fa3c3c203282600cc64080330406504c2ce94b12c0614740d093f71a3a3aa42c98b510bd24d3448389091ba2244c3c392050d3e1a4462d5205ac021dfa3c3c2030a3a06849fb8d1d1d52164cb01934d120e221c3c3834f24d12d463a39047190205c45a851b98dd20bca68ed04320463474332956a9d5300cc63c4d1d8b3a17c429782650806028c94d818108d615dc1b78f4d090a57ba5a8d34d120e221c4a44203806631ec5a88d2f0b4244942f28d1d00660684a588ea9040631e463f83f9190a1d9c8dc92b48407179405190a503b20d3c0b88c7f0b1242f499d88f10ece21945e681e5040644c606b9394a023107c27584469d53347401994c89a5f00cc0ac8b2c9a3b55d45a8cb51006632025a8cb511a3a00cc63d81a10bb6163c019875d29924d347558d2f2302241c4028f870eea3aa429180a30b463a8c0ec918709da05c485e8ce09d533aac402901122623aa4afe8ea2a02332cc9028cac96a334740ac80330bfe2d3c5808b5303ca1d3c9029181169a2d4459e466b8cda19ac81e4d1d8066320468e834f2c0605642c7934d120e221c8089269a112495e0b88948a02300cc5964d1d80663204b0180330b1e4d3448489131a3a1674a588787100a404434b8c3b0d3e31e429180a31b2211b414a8fdd1ca94046b0087848f0f1674a5881a10a5e00cc30287750b0210742ce858f269a24244688913120e221c4a481712022076463c80750f0e46e634f8c3a8f0f1e1cb0384489a3b347494990d5100a39fa087c511021d40464838887120a3eac2f481e50146583c0ec80fd24d134760ac8033169e2d5459e858f25264d3468e901091c7238c438820a82b3056465b515f8bce079442788511f56221c105915f03f943de7d7903322513e0ea778c3a9a531d3c2f0852921c2533c3c183f70d92250425c847511ed0566b0181e5032600cc0ac8525064631fc7c191b901ae01d40b14159806605646404d2780662f220acc159196f00cc64144cd8a0e43da0acd60303ca177442a8907110e05648208193120a3eac10580fd0a3a057a0acc0330c1206b463d9603099a07942c7934d120a3eac0c9820b01fa241c443890920a6176c01981592c1e0d540528c3a899b32dcb01929303ca163c9a689051f56064c10580fd1212414c80980330bfe349c1aa8c79187613dc6948d3321723a9464285110ece1e2c3eb8c7d099a159a694c0fd29962012693ce7f037a573ca934cb7806631ec019960303ca163c9a689051f56064c105912b120e17fcb048355196e1e448c090111a4e1df469987291a5132de07e838d0b1e4d344829013189609a4a6583112ae6495c65b5293ac064a4c019960b2c222d3c0f280330bfe2d4629190d50b1e4d3448290130bb620145ac8d331d4a1d9c3c587d709da23dc3798b5108ea4a32b08c58f2c064d344849053120e221c4828fab03ca4a4c1a785db032606f4105807501fa583e291904102b5582e2c79603269a241c0f29293006617fcb058b4f167a1e442918d26ac17582cb01560d8b7e4472b05c34f2c13163c9a6890920a6241c44389051f56176c0ac560787ee58163a3854ca023241c44381e50bfe1e448088e0682b307948208158ac0700cc5d047018eea0ecc38055ff969a4e6c6685293869e176c01985ff17422cb463d8c7903ca064c42a84f7120a182c7d58075041603f4aff9292ac031d9c64255ff82c2573c28891311a6631f464284770f1623da949c907110e2e840f285ff071631a43c88e071a3e4042380c701252505660f28193037a082c03a8158a6034c0470351138b46176c2c7933b21c248a40b883f709d2444aa91c3a72a4557f627b8cd091d34764474908aabf71bcc90c55f99fba13027b2c1931eca082aafbc74f230157be28b8403097541562ed9054a633162498c54ab8b2652aa7fdcffb040157b61c995eba15e5292af4cbed17ae0fe45ef55e7a16a2d229abd357240d578634586b0a5034a0425d55d98d2e1e02ad6c51b0645569e2de8f70ab1b0e3c9d354cb84d2532aaafc5d1223921260be884901c955160f688aca87b1784a0cc74f203d4f3e28e84bc88f711ec1e3539f92261d1c2474919923221360b3884ca6eb082c0de80fd2a4d349e2f488871ba208043da84950936349c47a535d89265062808c905120e374480852bf859e0dfa426c84d11454a160f69284a55f1d3ca5742db86a6020434f82daa307221c6e882010f62035c8c152838422492607e8160a1d70e3c87550299f2603ea02cc40b20a23e4c0f480588fcf40a410646178c2e1c3428685bd0b7e137c2bd87e6a47308048afc0fd1ff7035c0af4ff789d64a0a7f8c17d1fee0c9a290c2690eea0eec1a5447988ee48e425140338066148423c8bad194e) (ReplayFast.packedGroup 6 0x24dc48888c1224d39560ac86d31a0e433c6244d1d8a9247348224d0782b2236c3698c45196a1b4c4108d0722a63122683c6d3187132fe27b95be996b1b4c5c6489d883e4ff448281bf24c11b4e04385930d3e1b4c0f28351113a2c82504c0fd0de624ce1d79516913b22740ac8351010e1a7c499838d070e0b247478d071ce5227636981e506a2021c34f8593113a0e4c590489d8da6079444e8351010e1a7c2c98a09164214740ac88db0da6079444e8351010e1a7c2c98cb50bba24dc482890712123eac44389130f0a159491c820a94130794043859314122c8659083c69413056446d81e5010e164c1c78cb5197e177449b84f7120a241c4848fab110e244c46887850aca1584105844b01fa01d481f46d382b222740438a0911b60d4434f85931a3a1b4c5f987670f0a250480983af070e0b243ee8e750de653d2369cd1d06a21a7c3d686d3070e0b241d794f51d3a1c7474a4d1d91b60e4c5f983510d3e1eb4369838d070e0b247478e871a0f1c74a7a4a0982b2236c44e8351010e1a7c2c98a091a0e2fccaab8bba9a0f164c34f835118cb2a345d74b2190ee3dec45d4a8d8ece28443c285a7253928463b3915a941322744edc38f07262efa499c3871d0d22760ac8351010e1a7c21a889c84af3f5412b489d8f321fc47538e7f1a0e1ac43348e550eea39bc3f48279067a396a16dc15911b60b6c59082db10420d4444e8b73072642d45a383af06c239d244ec351010e1a7c16d889d1042164c49b890912261e143b38b3a85b7021c44e81e5109e208449982db18c9213e1a981930b2617fc3b394d707263d7c4a0884f22e216b43c282632b3221aa16dc159010e0d4c3d6836105b524ce2ee8e9910a6312244ec89d010e05643d6893306c22bec58586d39cfe1a7c73c87290e3a1c8c73b8e7d1cf613c427b86b30da6249c48086fd13730e4c82c83c69267208404381590f5a0d8416d94df17390b6e73f81930b261a7c433917d05b639e43b4871d0e4639f473d86b30cb21be436789151265249649b890920a6241c44389051f5617740f281932b3d23161a88353164122761a8835315f5022e0408f62810f021c46d8158810f021c462808b1372347488c8159113a028c2d19115075e4e54026818b02d23dd244ec15921fe17cc50f825f0146466ca45889d075e448c086802d049609345468925141126e604588c5010e34744dc85a30146068450881d89373028c0d09119214a0d3c4dc8baf0726276a82cc58f20b1276e3b3858f075e360c89180fd1cca53544a089050f0a3d4c14d8b969373068488c948b0146056487f919b27ee097c44e83af22460434016824b049a276c4dc8925924a0c2c1c9871d1d3930f61648308943f168c0c180588117022c6444097a1564112045c087187a022c04b88c502b2288450f8fdf29b5416645b88bf1f07404c81d9356987b3474462808703423e0c1a7835103be53bc61e4f839f063ffea58835d29dd3e0e5d189371222230448489130b1e323461e876707261e141e5829b075e360a68ecd1d118933d6195818a997b093c125834c918b021c4628cf518e60e3c0f685a3014606840ec8cbd02e22eac1e388b711723eac443820f03f603f406b852302b53d1645c8887221933d604388c5104233d42c781a1214a0d3cac68ea90bae17645d78ba9174a4f4c94a4ea992ae2eba67ac0a30b4606840ec817125fa2e7a65ec34f03424292462c087024e32f41a88c8918d630f446291b519e932f64108c6b197a163cac690b517b133d66469455190d32f685a8cf4965f0e3c1c98cbc91b717bc3fe88da810f021c0ac85ef1f422cbc04381590bde3e848a594df19191c063a388c8810f021c3808b369a5f1d549364701810e1c04a6f8ca88e0334743804cbb875e3a0259fc28128a11c06043870102b22cfc5a390d116e61d9c85a894506a203f49d58b28967f064c1a988212aca56446654821a1a20562043cb3f10421c0468e8d27075e021c65d8351164202947ff4d2787262cea65dce75010f049c1b08277014a09a46c180871cb132de7d594d5041e07945874b5d8786398a59fc8210e022cac59f8b5d126e2bf259fcb3f069e0d4457e8b21126e1484482818f1f56373a5aec9052026529459d494d811e22760d594bc90431c045ae858f06a63a6465b84a129e224dc3098d270baa16a45f084e90b36410c13284030e8e05c48629129109e20847d5894d0f021a5c2368469014a41442be8361030a05ac44e4cb78b1e0d4c0ac8cbb1212414c0c981bd00ea24147d58523250632dc1c681e31ee934a6127824d06ed349e49b8f5317dd3476867815899770d4c4068e9918ee2d761a98b3f82b2148c3f88e7f06c21abc9c9478781fa476a380cb3f02b253ac3808b5d101a537c65d90cf19e91c060ac870129d656343c38b2f1d32433c64647018e022c0ca6f90cf17b132de0c993748e031c041a98b02967f163c2cb8b5c8f0f2cfc74c912b220632f2380cb03101a2eca1d9c11724e905660ac8cb6840717740f280a32235056601982030f0e0ecc380815928263202380c51d03ca1d3c2f08d1d1ea50ece10181592826349c3c38537006614743808bc10eba0ecc34f8b91014203dc0b143b38a3a16243a78d29176234bc3b18767179a1e941d990b90fde1c3438e8bc509e23d12697d2e50efd34a62c4874f0bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x314c2ee86c789e21b1c9ff44498b261e047d284489097120c24085c307e214bc20e841f14c22d420adc0870132043ca098c8102b2043c372851d0406164c2fa8087109617743078905037e29a40ad84bf01fa11d4240941118f929a642585dd0406164c5344b518342167420685810ee23d72534c60f120e221c0f29040933f267c4b14a058bba4a7ca1a407384e201ca492d0a10a7d080e10189250132168c0d080a303b205c40879413010e320463f85d7262e2e82101c099010e0684101834f214a31e2101c0870132043c0ac85f50a3a1b940d093f721a22d8c3b3859d2826080c34b902319a6163c5e085dd0c1e241c48488871226424c5a84203810e026408781590bea147437281a127ee1674a098a050146410c201919b0e8e11ac25c8781090a250c1b7888714d2080c4e24a05810e026408781590bea147437281a127ee43445b187672826334c2c78a0517812d8e2ce8a6f19ae028c201919b08d612e4242836e8d5b15d40cf9070889b10b42c0410f82b2021c08788db1901043e087860916c60264043858f18f631fc27b85d923be0fe430681711212570c48988d118761a7c22286ad0899043e043810f18f528162ee9156821f021c04c860916c605640d0859d296228142c785d909ee1834484891302b217cc04c8087190a286450e8c3b0ece1a7c3c28b73069e107420f8fef021e31f2502c5f30b3a068429786050eea51fc2c0841d140a31ec5b9c58f09ee17643068b73121128163cc859d0be610d434f8a050fe2462c9614b7391a21674910929108952d8e0438c8116c624925a8c5f316a12d8e04c85a30b1e021c0d08b63178617743078907110e080a5b1c5d90132028c2d181a103b205c42c7884b0c1e241c443913128692d4692b9044924b021c63c48218ada4992356c0750ac22d440eb4099810e026459644cd875e3f4a04cc15911b6212c0c986ad010e208404c8c7f19022154266931b0a3a31e416d80a512491a9e0bc853e8133208442581590d5a021c04c84cd190116b606b81fa899b165c0c981e50bfe177442a8853120a55dc6428c3b1f5606fc8098767041603f4aea86f30fae16b42d888f3099e10742668c7c8133064c6408c791432287413286a702e202647ca492582f2178c0c981e5120a241c7d588870416472c0fe46db802e00a40c246ad82b2236c0438b2d10961b6c35680871902064c0f2808710aa44ac482838d1f56082c07e95770592476a36dc1931096021c35686db086a24942f38b6318ae54246764b6390a6021c61d46db810e212c2cb8b630db6315c66d8cd319ce148c1aa817916e51b6e2cb884b010e1b6c04c81e5032621544828fab041603f44849053037a01d48914b63810e212c356809916c632025b9c19322be44a25b1c8551212244c0ac85f30b2e064c0438f9502e231e42cd9045190a2d3e3a392d88d5b056442580870d591b6eaff8355189d1ab63f887990eea1fa41c6912b19011a9e2fa8517014a410c201875508da1a9c36d86ac968f41142a7859b1f89268607e91b6933f22ac1b4494b8cda3fb2492ccdf199e3144a9e8b4e9097021c5d042db965a02661aa8c3a810f0b6c04380a12962570c2ce82690131204e7c88f45078d02661ae9499056605ac029818a810f056446d892506a62cdc16d8821124a0d4c693809903ca021c49b89051f56404c65b820d01fa15944098b3b0fba1bccaea42538cba094a409c94b03ca24dc4828fab041a065c0cc856306a632dc07e890911a2241c7c388870bba454c81c89b1136608047fd8039016e1474409884b16c5252e1a98937120a32dc1a989a1133e079449b89051f5608340cb81990ac603f448488d1120e3e1c44385dd25fa08047fd8039016e14744098b411097212c65f817c924b208404c892512962cdc0f290f492970e4c6544925926e244446083c70726249459d4847870e4e1204cc2db01320d3c423927102e202840ac88db010e46d45d58baf29620e4c2ce8ba91ea6477c4828ba529aa147492448478132098e1a98afc8133098c04c8fff05b510ee4a08f831295098e0ac88db04c610ec5dd90b517e510ee0ac82db01321fc41ae8e7e84c7026416d88210142021c2c9835d175e0e4c4238a8c8133208416d815911b6021c5a3809917e6537c585409996e6098c21d869d075e09a474e8e7501323a4c9fe8721120a56f4188443b96e6098c2c98b0f03263e12131c393071a164c587819318ca24144848fab037e414c13180750876110c8f98be905921e1c8054c658c2653c427484f117c22fa424091f496e7164c6328393175d2d1e410815911b6341c5b994df216a2d1a5b9cccb101a2dca683c8211a0e3a6485a8afe8133399413b84350f5a049c21e844309ee3a446c18099054a0aac94b8e591ca23a5c36a94171256382c7da8145284637aa683cbbf101a2c3a65acfd704c1313645a888493fb0e3c62646d382e240e216dc6d305b6056446d8c4485b705643698cb503ca341c49b8905120e433c44385dd05b6147462483932472535216dc2db0342056404386d3196a07946838937120a3eac4838f871212234472a90cf069e17742c985ff18921d9c1c99017041a16b43ca87930ac606640cb89fd13f627fc5008c3f09ee56fcaee859d21123fbc0ef92ad02e202d403a869d0d32366c8e0803d088d395665a8e551cdf) (ReplayFast.packedGroup 6 0xd4c85a53ab8f3e0e1c3e64815902a2232370c6e10c991b1e2c6841f0d8d4e868288d1ca73317ac828954ca72b03c407c802ca5a706a4803505d89da4f649028904a00f086c82e822096bb0fac9694af19d022d747394acf862e225440894449253401c4944a9d953a2b3c040807b15e12a7654e8b5a8833199c20c53938d6e513a9c4c497087e0ff272ec5a10c490d9674083651cb94dee37484bc88bf117c9a853758d0209e423953638036004c0564e4f9c9e398c13c8e5683ab075423380b08e731ce4193403f8cbe00fc7a552ad806e4ab40424885910a223c9abc267000e0b1296dc1a9239a42562e882208e1b1c3484a92daa6a3199c358533b846250a2843c595210d0dbe2d1836f005a024c235531b824e01f4aac53178a4a200c31252ef824608fca545131846650a2530c1bf1f56079453044798bce2324a47817107ee11e40fd450f8a1e44c2901c0a30b4617c420182650a2e287c235818106de03bc9014ecd84f60a3476652ed9b92110479352e58cca1d6a243c48709cd4b0e00992c2a5bf3f74174416982d207e2965c39d244142960d0822f21494b0e066905aa56b3f7417552ada8ce090243cc58f10f14a9e44389070c214a7e7ee825f0cd211ba939c1e50b1e1774939501d8b1e47a27d0c1e5203939361158fa0827f487c9f7813e9143228446442938526393294ecf7d1f5d032e0ef81db00ca011c065529b80924a5e334825ea52b0ea41f2529389761c9c26052918c8e0064199818b250e0d1a941c19d044a4dea93ac59d030653b2936c19d249547762f280e123ba381a863c5f327be431c3e3444b83a202a20d8c5950ac606c422540598b3601627d2d431202a52924afc905122222a44608367078e0c847d247e78f160e4c0f287e7079215944af44d3837e404c26952658b2e0d4c3c152618bd2221c6e88faf0e02407a92fc85b12a63ebc8dd870182e21c0273cc59d0be24f048234e61851e508a729c0b701c939367258e4d0532394a149c293051e0a2c73c42939cd60a4c730525d83864aea924d4710e5948e61c39390a4430e0c1ef49c5837e3eac4e2521f8bb213ec30852058bf6176494551f582d206128f9c3c1010d13262ab84c911e947363ba87ee89a713542698561243d44c608a9131045616f42e084e10afa0862283c7110a0d42ae4019370a14b0d6c85250a189ea154448290ab2141472e0ce8227043d471e22083fca37f05e481851ad845e52c27c1c38f03da163c7b191711f063eac09d91ac9f1708940d0835b1f16027c7e4518b8bba183a8c1c1790c59457e0f6838f041d453e0f68797229e184a2a8c1bf1f5632da224c86d089223842a884d4a143184430985a52141456e2ed861098cb04047d581bf04220e343f686f318c9455e1c985a989ea084448285a8a26308aca1342d1870a0b42811c3ab204539ee0fa8e7a9ccb1614732511b8ee249b2889c58f2a55440e0a294ba903317f440c4f818bc63e02836c59320d943d62ed94888b5713cc2d548cf89d6233a163c245058d0de601b8378a1a749743f650c58e6612c439650bd8bb6540c9a650b383da404c7d58797290d16a608084f520ea184c2d485a50aa2083c9179536a143155485050ab8b521842850c10111c6134a62bc10109ea41d4308838d120a1fbc7d581bf0de6315a849c6e90981423627a8210a0ef13f49fe507589ea1844108890492bf257c45b50719f56404c3ed87dd0b6a521282dc2ef2a820ba262ec9050c212b3e567807d18b93ace75983dd1d7141561fa83f1098140fe3c587b49c37378409a8e1a85a31e7c9cc40d585a20352811c7f9237d405e2c89054a0174d640ae4fff8ce212e2108c1bf1f560404108820f0ac6471a7e9c0a71fa510ee2c7843a9ff70d4c5984fd7875e332c83a4ee786a62cea511d05b0326163c3b38ee714453f5608186f723811a8e35486a29fa7168c9d081dc84eb0ebc134935905660d0c15c8309065a19a413a4fb38ade0d327d2c34f068d1a8e351864c9f2b03f4a084f858a624bb27c1c19306a642ca3d1c775208e10342b78cbd0f453dee37484be9ebb072415c4f4583420d7496e4ea7888204f274bc6370c8e1d7a048c0912b913a562ed86909d270d747bf4e7d8dca145425c4e7b865652fa283c1170a0e39de24084e29ceb1bc43e74ac195821ed2732c5d70a7539662408505097d395603a81dc9ca314543974e0b8d5e11a26f5c48125dd2d8e297860309021414a038b629b37180c8694d83881e1522693c4812965341e132900d208533b6132904302e24e2266dc053056512be25a84af09bd334e08e9506999709cc1884c5798ae13d492f4cb78202319692f8c578ac61352280c4810a024a32629c3a325d12dce27a85d90c1a24147d581bf14c12d8ea0295aa96a319347cb907694d31dd49b14a6188ee271608092a6889321b47d588e1120a4f7212ac48104a9056e28892de82b3055439a410f885a24ea04cc4270765021e0438099021e504c6408a69089202640ad8159021e028428e86e5097a50047ee815f1f660bb2224c09902b6080c2c98159021e021c0d0844902e207344e2851d109606342428a191fdd271606b80ef140a271c4e28fee889305640438099021e080c0ad80a10b3a01d42fa9089208e15241a78747089229a4425c5f5211911261fb85930902212c224869f1722)) (q (ReplayFast.packedGroup 6 0x1ed401c80b901ca3f1ca304d0f824e17ec24684770bce4dbc07080fb10b6343c47b56958f2e1e44548569390c22364905501189da4814482915a9f473e8c808528d8722157c94688f4ad1f40bc7d589052b865a3ab48d03b10c645bcb47cf5313a940d60f2903522515a363cf8f84ad171d3c3485689847600ca0c6c51903195a1e28c85ed0dd212e25aad3190e9e2d544a14f858c0e07cc7c254778b1e51da0c5c0190056062ca0756858bd6523294dc2af25355a0e11495cead03181c0d494c6aa83221caa0516d8b9617142c04eaf8b1a45b23e6c5c11d5d0dee3cf837a8dff203c45846fd8dfa18ac37f437b86f61f32b3fc5ed0c390b8637182e0acfb17bc30e567b916a223ab3cc2fb07c159de35b9414aceb11dc47b967390b64dba6b1c12b1ac5233620f83f908ee404446684d09b6b079c2ca83f901c205e46da521ba3b21d3c90d56718bba59be3cb9207202a4f822a9d34d0aa6475ab36c69f142159ae81d8854acd3259c4708ff6a1b3436483e56678bde1ff489c856d219159960919278a7a314649e848158ffa44da35dc6bb1029598e3fe8af2aa8b1e5caa24df79c020f0c6fb566186aa3702b2fc19329c5557e1de81a92abe401a30bc7f70c2d5976364923eacb758fc90f4f7d81c2487c7be81faa51f0d6c94756598b42089c95853178b424c5ab2bc5a104624492b2ac19d0446413ab29c60f0aaa373ab28c0fd21b920f6277883cac9f0674b26c113043157ae1c895eaa1330d4c84c51bf872646fab25c5c1203559264018204a1b315bc92545af8bc616546dd913c8b5716ac2b385af2599101e0f2840721b1591e07092a89bb703846ed51b1871a46c2b22c353237d590e0f287b68db7005c36d954cac8300ac00c81852a990d5e0f2894906ae0832b1fcf7d26dd07860f08380902b2054162563d87460f92b1dcffd061d58e631e877706660d1a91ac047246958de0618f48ac6b45bc842d0332109471e01b91c6ac67028411e54fd874e53f2b18c3a70695233e10589050aaa183220ac3f9119d015602a8414a37f07942c591be96c717c45b1562f870a4dfab16c027005607e47c2562b8cca1d64b14c63d0d61589e19f834124b93d9603d8f64ac4b08b47f24f6583da3d92b11c2311cb9460e2f19182ac43179c28b5137840a44dc813561f8a3e409ab0ec4b32379586e3339252a85b0d042c04fad8cfa1a84a168facac3306140e3c59d2079019e03381c70151585e02592c095df126409b8aeeac2b08c4043525d84e24972411c82303f5584e11595ceac2349f47b0560f844e42c284cc1792131582e1898e54ac13088cae756078362123ab01c22b1fc93a4e0d08e92ac03200ca5055ff872641c2946c55b0ab23d7a284c59f0a124bcc946455f92c621a43cb855f1b9d57f61ad823307c9257e0f3895ea58b4b1412055ef869e42d20f5c05703d54e1e3ff8389270d577649f85d12479573e08994a8a42f08fc11e819d242d570e2f18179071e18b2adec35b0eea0d2a26ac41f09e613522d2c58f09e21694a0881bf11c224144b3860d0b4e481a990c4f51f4916962c787670b62169499055ab8e8e3db2acfc58923271d3c3b39192ab330b249c88147061d55ae2fa95598de24eaa89ec1792279555e1c9912aa8ef1d3c8f25383832607941c98f5e894b218443288d912ba1ed43d885b109494b3e11483de8d4f178c35351cf86a6123ca3b50d391d616d48e74a61a706434a41ec0e114c220f4967554183ca4dbaa9bc045015654ae00d80faaa4f05c40fd55198bc605e40fe507d845a41f2a84c4f323fd482e2f380e11ef106c69058171036a06dc3be81b0aa0f079c9b755038be6174aa78c1e521e953b60ce83b5242d4d1e03a8f8c9d3f07941c9820110b63eac80992bd0aca475a6f6c43507f213e46f692891d3d4aa62c9874f268d45ae1c683e49cab45ac49b4141879a05041a78e54816703f409580b3044123e63c885290e9e23e44ad864e8a2f079407084ef2551101e530885a81eb173c2e08517080e03d425d54db89664f5a9ecc19d27b1535e3399554a99f093c1258342a38f19548e354bf83e61e941db837ca6af1a0435c93568fbb1d9c3ee47ef8be2100c25c44e7877e048c3f785cd0ba2139c2be8220a97b17843a7909ca15f1e2c85792069187230c3074da39b462152a5dc129036d52760b888c8818b031407d5499849e09341c0548998060fe460454878a660ccaa42d44d1819519e6f381291af951567dd80e8a22f181488b5435a86a2b72a28c45500d610caa27c24b049a0c32a26c74f18111ab60cd86aca86b1d3c5705431872607943c58f910aca21da82cd059079135a63a791bb1ad2422aa13cf390efa3cc283dc22320f5074e1138e5c838b074c0e285808a8700d4a2685431e95508e32e9422a1f70674113949c8ef7164c27988d120a643ec3bd9086a80f200c9b5540590064ce2a00c3a3044a0f7a456c79703da0e5445650d78712435a7adc7911eb54f760f993dca403163c90053ff8e8e24329fec9051f5607b41c78dcf031e257a03bc07723814fbe1d78f20a7bb0ed47ba4e778a0639da9ecc2270b424f648e5485d877a21729ecc0cb0435479e2c791e729494f4e3b383531f21453e8a790b31209488e2ba85350b92088425c84bf00a249f27ffc5190dca1ff42f787cd0f92488c2e68ffea783) (q (ReplayFast.packedGroup 6 0x79c50586050eea29ec9b08523135a167cabf87f7298e5a0423585bf0bd61fa40c78075071a348c4ca899306a221da691c3532c6a3d8c4f849ad94161dd40f389ac94f7281c505877503ce28344d6c9ad14f6166c54295c3216e5adc4f94a7b86a65a0440689f2941b0fc400c83f30042167c705851f2799282e1f8801907e60084506859f1c16147c50593cc941b2a3c9e089ac9417148c1f883f30b3e443c235928d00ea0d4c9e091671ec62a244fc85eb1c99281e1f8801907e600844ea89910b3e382c28f835308d602a440689b71c9a08ac2f691251a4627324bbc53107e6168c7aa8d93222e28344bb89d513be443cb5589d714f627324bbcf551b2628340f38e1d294a258c44381e7216a0d44505897726de5aac5034e1d9eaa364c50685fb151e443cb5596851522325c70e8a88941b43c42ee91e7131e582c50650f192e64c844ef501f8b46028cae4948a9aab0fc41f9835322de05e48b3885f269601d491347798a620fcc5488779135d27862f48faf10ca257480f453d8bd224dc8c089070e8e221c369854e831b0fc400c802b030a51ca004ca1d145600244f0853d031a355270ec5df08ee23e26aac41f0032009c01089732d5613cc07d89cd08ee35544ef94a514f6259c4eb88e10ffa4adc26889b701fa44ec05589911c3a01f40958d6a9aab5aac30083630fee35542f787992d5d35564e696ad0689193e03e8dc8868b275c1f886470c6e27443ac9366831b0d8c1f886470c6e14940c687f72c46409c4c889d106a635544eb87590e9e3d1c7a1864f087a0d126aac601235106360c68d238a4a277ca52896910de29ec4eb91650ffa26dcb119255132129eea5289631ba20fc400c802b004e00849af85e50d2255ec044418d824e18041b180190a6200ac01380212d2e26442ca89cd13be17b40c68353072219144eb919303f256b4044453d803200ac01380211a464e9c87887fd0a7a355494694132d0a2a045418a7b072252f2946c9af0bd24a326aac3f1035a4dec6aa453d9a464e9c29294790b2a14f49e09565064608ac4fc5479a74e43c43fe85250bce11dcb4a81e70bf64a3411885a12c2a5a1430f85c128f22a2447c8a90a8f311dc2fd94a512c652d4b2789f0a51b0fc44da89af07221d9c90d8daf2af626aa878d3a70a4a079c30083630bf6588c81390f10b2645942f7818d2c5a1e246aa84770bce14f44da928d132514f69e0853d151135566aa8a82a74f18041b187f721e246a68b285ef0f3258b2878c525204e588c87891a9274e29f42f6835320fe20344f853a783ce570c85b92db950227dc1159370a3530fc49bd89a8a1e3409c2c9962303ce17ec23b84eb0bce43c44d788f9135543c6813853d2aca3a9411589f08a7b179c1fc853c9a4756bcb558a270bce11dcb5581e70bf643c44c78797072252949e0928d12c625c44ba88f5044e0ee469150f18bce079c1f8936f0a2e216c430901311b2529490589f928f251cc2cc8171202226d4b079684a0230d4c03e917e9aab4f044d449e18012287451583f107ea27240f389e1130e355453c94a512c6221c9b7968714e535564e489e1130e079c2fd8019004e1fdcb558a7301f611dc2f3936f01c2145c42d89ed1aaa429c53b4d558f22344c47b49e183ce14944f08a790fee588c81389a714ea42dcae18a7722ca27b24f0c39113c208c49e089a693c3149446d832314ee486c53a4009944228745158a3b0b1a5af487881e72d7e292c2c69525120a06fca4d80fd1fee1bcc96d80090b1a549448388870bb2079c100903900724dbc48888c1121223447c389051f5613c420f838f2b1a40bc6e783c92b7e0d440cb8319235205f2004c58d2a4a13c42ec8905037e526c07e8ff70de6241c44381e7040224244688dd11f0e107c1f880190056009c31f863700421dd4b6093a7071a00248e694cb295a1e2435889e120221ed434f849f1aa95b06adf835313e25ae44c956bfaa4a2414809879707221f642ac905ca1e328ecb5e8a2b143a1634a928905037e3fdc379949b01fa404c2ec8477294a277cac59013294a277c3f889d721e24b6c4db56bd945628ec27896bd2d7e262483b890911a2441c5038a1d1f4a325c0138021077644748da94cb0ba24b4c09256bf9456287451d84f10b1a27040f385dd0c26241c4438dd10402035c7658fa52d7e2a44374911d0b7e4152b5fc5dd0f2257dc3da86c920aa16fc2f8911d15115af61f88a2726f7147407b937aad7717c4a4656b98a620fcc2ce9116ad6f429c54556b58b3a17cc2a453cd815211aa7b2c5150dd21fba3bcc5a3222d1a762cb83551ec901e627893cd120e242482988d7120a1e4434e86990b2e079c8c0905d0efa1de43a4855b00f156b611595acad6714941158322ad63182411d52db877a4b6ab57c00b2c5945ce3d98dd122e5235646a920a9c170fc41f9859f0a3e382ab56d6852c815aae1f883f52d0d5aa60f6819329cd5a9e1de800b03524252b52c7990c0a17d4b1651eb8b0a47aab51c9af00fa29da8d9c1ed2a5d376651d897f0b5227a26bac2252529342e2fd8d0b1aea46cc6ec56a183da079c4db4ddb8202376ab4fc3a927015a7623b81ed0bf6177ca5a958110d249544c7569b88ee07b42fd89ab12e226d4a5a8869250956060c99580ad33297c11a8988ad2f2734a09897281cb1e442f48e071f5e) (ReplayFast.packedGroup 6 0x272427885b713be1d9c3f493a524da26da3f4c5d90bb62734a4189d68c8b058c04480090b6e1914525915313d11916004926d011116de117834586b6548a0b1c16114750226044816102c629fc004836300560d140ce822507520d6c94a87ff2d764a421a2c16102c6262c0048a2b13e604049189433151d058e04480091456058c1a28645246216da322c4f50b1e177430689050fd21fe43fa86450eea31923f4c5dd0fd20e3424e88db12ae0d6c86b8a912d7657dc54448db8c8a0d6c86b47e989ea163c1b187e90bba1834482821113de1914b528eb713f11fa6b50858f235e26da322c9ef13ee5aecafb89f08b6f26dcadc89de893b2a0c4ab89ee868b00243f4938111f617043ff948d292e46045214163801202244c4834512ea08941ad83a51aea40643ff948d02c50d164b985dd06c6081c4ab898f2d4a5aec0b1c98d2bee2b72044c1611456058c2d1808903da0d142c785d912ae2dcca3f898e868b2754b10898a811305840048a2b011225cc4ba898b03ce08941a2858f203626342e08791291a41742948adc8113127400c8027091a03ec0b080090c8e18dc04489d513e6038480d85c1068a52343ac8a8b150a1d3c6f7434580121ffc47d4089893a058c2d18019004e28ac23b80090bf60fc401586370042163ca928907110e541c4db8607033a531c2db901b0b82078ca5a8089207a52347c783448b6f1e5c3c889df0fea275a24eca2b02c2002411296a1136e27cc2c7963f2a49058e2468161001228ac01380210a4e058c11296a1024a12744db897513da27cc07084ef0b2647746ca89f713e21ffc1a2449d8032009c24680fb08ee0fc42db84ef020227146f08e27120a127407089c9127227522dbc47712e6262c4c385dd0b1e255ca92898f120a1fe40df84cf0de629a20b1c48d02c2149c51583f1004e00840b185b7040e0494505898b130e13b483445b782c614dc24681610a4e002451585b70c8a236c4db89ed01c237b246dca2b001205840b185b711f519161f8898b130e13b4a7c45b78b1214a43ff87f92d2a16dc4b9898b03ce41722dbd6950a6e12342fb85df0b1214a423b83630bf614c427788db0c0e19140f185b720ba21944ea8a8b01c2381a0b1c48d02c2149c0048a2b0032009c5038a8d02c61ffc3fc948d2d2a170480d96a1136e343c4ba4a8d9456009c0108207024a282c4b9898b0bba255cb5c898e941713bc94c4163945605842468527140e00241a28162940f0064013848d01f62a144e88add09da45321a2c16114560fc42ce85f30a9205c447d897509de0d1247dc00906b635d21a2d6a1136e27cc070933082c7058ca46964b12ea27b44fb89f309de164c8ee89b682c7444c54289d115ba2a1c27691dc82c300245158019004e200c0b0823327d23974a509405280e149407d8163068a274456e8a8703ce1e446874345801244c42e082331cba52849f4940f145613a40048027004205c4b4f812511b623ec1a289c891f7376c6b4898c91b726dc4ba89ed2c8e27da0b1c00929424fa44e68a7314fa2a040f385930e9e4fe4a07800882c300244018a2b0032191c015863702c2058c11a937926e2428c29288db040a17543128759030e15bc46a88fb139a29f498892da91f723ec92589f091f711dc2fd8529132629dc4e487912176079c47d499387e213ac1fc8f3f1c861d3c0bc89d691ab0fc44d489a7135e26ac275874f07f23cfa0b1c1610012200c51585fb141a5aac0b18991132626a44d3897103ce179c824822d08ee26d41028797135614a41fc88d482c7283400c802101565aac01380fb02c200244018163140e08b44db897513da36d4b2089f0940f006401080ab07e200ac0138205030e281c4e4808912e60fe403e8d84940f281c56e8dcb14e9281e1f881791c6637941fc80e1130d058e4f78a73131208b4aad4161801218041b18a2b040e07b40b08235141a5aacb208a072c5a17542f78a8d1416064c0f68a7b1a46058c4e44d2383da42dc28b898c951b26444d4851712e1281e3c49231140d282e4e68a81216e29f2503ca0714165a7453dc9d115ba29d403e883c941727348748a8282c7543c4b9416182c200640158009100608140c39407280a081c51583f1004e00840b1812501564d244b989711312261c56e83f905cf05e4719416382c20024a038803003200842928163015e0d64b1e4161803200244018205280e5014013863f0c6e03ec292816105ce1cd4358835907ca0e344e0899d230628ca0b0c009003218fc31b802107ce0f8c35880af0e660c1c0b04a07ad3626a24d6c9ab0e9e26ba4caca890e9e2a424bbc74f14ed21de40194288fd30ea400442038b4652c4a454009801228741018a2a8ef31d3c8b946058bd655fa101c9770fd2080c2b6859b0c0a17748f38877136a26acafb90c90ef121de3028937120e221c2ee91e70c120d4c406916f13e2557c54446058c12006401580270042264404485d72d1e5a448f389b712b6277c853941913ad080e30484350c0a26441a988770eea5a0411d89b71f06080c4b948778b1e0fc41f989df21e20e44546852320d518161f881e7126e177448289071212479c7d58887122607fc0b8860506a6355440688772d021d8c3ba92652c0a2a2243bc3f113f227c4b0685488c0b26d43028775298e5a040c78dcf13251fa61f883f3140e)))) (q (q (ReplayFast.packedGroup 6 0x163c1c386e708ee13b4a928905037e262416493b9075e1e1c12f4989a4c649ca4c0c00903ca23ec020846b040e28ac1f883f5004e0084092898914d6261411e89810b1e177408084f51c1a383c2fa8ecb1cfa55ac306872901ae296c4888e11108a3a9a4c4c019004e11ac16880fb070a1b9c9c8498194d6297c4c2858f16e523ee46d846a808311ac02088db8bde1e7c1c3959a8c2717bc311967d0877168411b404188d6002451580411476292c3738387072610ec74c858f0f3e184c2ea860f120a57fc37983c1040e376404383af2b31184e1c98767040e1f3c3a387830efe0d3c1a886971bb22804a35899c82c3148c3584041a19e11aa004c009142a01044f481f302c2236c7f2822b0c2623562cc89948c2728acb558a0d119e006401080ab0056061c32386370eb2184c30d88d511f62b7453e8a7509de41ca47dc8fb139a264c4e448fb8e9e42640bc88fb1c8d233e4d7898d13ae2a1c5408a772d4613bc20f83f90b5d184e00c8021015600ac0c386470c6e1d643098971132226ac46a89a9134e13a4b2346138032009c07d861315ba274453e8a7501c201f46b546138e9e39240bc89c08407006401080ab004e03ec4d28a5f138e26146e58a5a82c327a40b0904d0083010451d416193d206740208607001229542d094c70eea00242d082271456296485892b114ae5a145288a5302c2187c27485250a3e260452788cf2551058680c838d297901064f4800914560fc41fa858f0082184c830819d044a058452785a3203617040f189c306b6080c0ed898102e213d498e933114a2035c28a84ba8d270d3c34941618c2641842c7800914564a0c1d480fd2702270c2e081e30bba183c4828907037e221ca4d941114a216c4100816101ae295c37890548c2728ac4f780090c26293c4d189c30bba214c50183591346293c27889c323422424468801900425a0c134898101560ae403e86971d5d184e9ee8989292e184a4c4c1f307e200640158989215206142a785bf268127c653e874f150127be4f8846b13de4f74a4b49f188d6184c4f7c9890b3626561f8801900560614854854c8c272674519858f138217de0bc91e4808327a4020846b80122852020ca1d008217dc2cd846b1fca088c7aa86131381263e18991088c2725fcb058a0088d70fc41f986131fca11ac86e46138c12263a2fbc60921aa01044c48805145645142fb8613131f08fc7f246138b1e28ac27a8613120a06fc4c486090032009cb5d80fb0a4e437470180fd131e0384513498f9392526c4e649898be65a322fbc1f30c120fd42988973130e24dc48281bf076a109407e949b1312527cb5d92d28083263c0208f850f125a344ca85f713ad26569758a32931f01047c287892d1a4354548896f932a426a2fbc937120e3744a4b890d14850106020860927ba17da020c5d521aa07cc51583f50a621234a4f804114861e2ca4b909a8083191c31b87590c122014538896f15122a444ca89df136a067475580410446263a4daca7115122a444ef9099136925de4bb8a7493db1d3c3d8446b829e052c235498b8f16426a4bac76721de24324b6c59f07e200641f98021280e382c28f846b046a08cc05448fb91f65a642798a7291f713bc275898691b718041fa85310bde51f2467c9c301c22942322c4d318b9154648888450279109690b93a281670e0c9c840418b0a13d430889111182241c6e88f87120a06fc29d91c50f661ec402085b50b621e3c3c6865b223e02cca0884d1084a2d72224c5dd03ca13d408084490aa2233a317c5dd21e51276aee8305043d058e0b8874713c105862f483f107ea221c6e882012cba1ed2004c00902c502261f883f511b500260448009145627040b0862f0fea292ca4185dd0c8a5a0c24e46458f2e1ffc8a981e70b1e4174699822913d118be32289af0bba079c2c783f12bee460484f89ab0e8e241c443862f03fe26a40b893c28c8b191442a48db8be2524a322c9070bba236c3228a2691b7221c0f383f107ea147410080d7279e12ec36485f11ba2221c0f381ff02f24db45434645920e0fc42c78a430c5f374444385dd03ce1e44703905d0f6a127c6a28d5707b634920b0c97f138202240048a2b02c218bc32289b5135657dc46d46458bba163c27a860d120e3e1c44383f107ea191447d8a43217647747038a7d01ae424a322c5dd0b1e1834483888703ce19142fa87f515062a2407095188c8b16fc2ee858f0c1a241c7c3864520462652317c5dd0b1e13d43068907110e24147d583f10c5e46cc47d8a43230247747d7874702e215342a7856d0b7e17c454189ef12731fe49be48fb8fea292a317c9b50c5e236e3fa89ae8c5f17742c7860d120e374444383f107ea1e448ee8e0713521ed406b85f124dd0586044816113390fa6358872c82c328ac3b389c10bba163c27a860d120a404c3cb87d70dee1bd40b08a432302525c2ee858f0c1a241c6e8888707e20fa48c091dd1f5e1d343a487470f6a05c4368854f124e17c44b6862e8c8b163c3539181150d05864e085dd145613d43b3858f0c1a241480987970fae1bcc0b08089122221140f380090ffe191446d8e9707124dca46dc59b0fd1191600c8021015619123f4c5f307e2006401581850a911916322807d144119165158dd71a16149c07e90cb1d9502260048a2b0112364c0b1858f0c8a) (ReplayFast.packedGroup 6 0x50646978b1318120d4c6d19261181534be2f48dd128320f0401995650476498459a47a38f321e941e0838b0a7a34bc48389370eea0eec3d183c10066562411d4d2f920e24dc45c87750f421e643d285bf077646d43d180331a160f1c63283510eba310c3a78f1e8f47562460545418a7a1e943d087990f1216fc5cf8bff1a8a07942a08869117245c41e38b2b06a255f229ec775071a562429e45418bd2221c6e881ff0f6605c43a3874f119231c229ec7a5071a1dd43cc83c107161e843c485bf1a8a0e3c5bc8c0b13ca27a42f481e70bf257dc84d89371a5e30243a38905120e24243f1853d110e37445b9891320a6150470387b50ad616742cd823b1626300c68f916311ee2fdc24a8269299a301434a87a29a8b0f045cf8bff18e600cc97e909b047605c43a78c6518e134be1e0838f16f2302c0f395f7126e3a3c6048907047616745b94d258c9a09cca984d238b32227a687c31329c9342e0d0955303960d1a632c59d113d31760ce8227043531361828ed496e717a43c485bf110e37440ff91690f651f963f287e31e411bbe12d82e905d61bbc07d4aefabe20d32548c5d1127d2a3e0d4811304412a367688ee904f20a0c1408ebf1e3a370c0248a74951714d4a434a8987724f62543c3b524fd2a167f48318950704ac2394a818d66127c3684a7f850650da53ec62b058929ee35c944b0cf6223c45a86f894f30a6418b444b80920aac2254a77829654d253ac2ad252d252e025894a84fb195c13e867d0d4129ce02f826094e304d418c4a6980ba04bc0424a5b8d02511462686fa94b31d3c7a34a578b7a137a52ac43f15dd15c6301857109b6174a529ced71e263c5c1638df894a3244c8299162949f184c11e4a3399460fe46454a2b902224aa510c031026e02121b8c77106e128567348e671cd6392c6f38499141b10f420d46898bb6163c34492189417405490c4a078e9e576a2aec1c92a564852264c55d0991280e06192c2940313ec8ee49f9871e453a4c0c5e11301106e021841a93ef00c4a2e45f78b0a17da4f9c5e9207d27c610396b093df1ffcb1749d1834256f22c5c58b2279270e2cc9398936b196c9c449ad8bb247aa2b9c5350ae51006330840093570524a6d46a78b161a9a0eac2b103a925de39d92e48d8b1e9c4bb40338f5a00ca069c0d30d8926a6a3d8008934f1bd47ea47a387e21e8a4d1d44f1fad0b2ea2782ca93270fac98649258b1224924c6c5fb234d26261d794f4930f13bca7344a78bb2129a4c0c58921c115d630494c48ae715d42b942c78d6e0b1a4bfc0f7237125de3b88d2e899b1ddc26642db918a0b6a4b8c5ef2b3525be2f595928dbf17cc36f4401808610024b6c7d7211e135247dc6a30a2a1cbc25c840528e1235615a81d1056d04fe27d813e913b03842f288871ba24dbc0fd85b502e222823c3c27129851b7636e95510eb309cc1a54517967605e45d744e78f4e446a20dc661272e0902144c051083612dc9d692c0850f19747a542858be2360a13fc27f050a3d9c14c82971b490a1613f8da11d8e0a6c767427f84fe0a1414082831b790a1613f8dab05123b9213fc27f050e0a146d844cf8ada3eca235c65d284911260d4955c839f073ca1142e78c8e0cca0fec5dd1f41061e38a84e681bf1c540ce83bf0246139c110857b23a9022605b810520cd01062f180df02f607f2004c041148602242ad8a2b001201044e081e5030e0b9c49b89051f56112423590d5099e53c452544cfa1aa24dc4838dd10b1e29c43c5905d14be5aec533874f1d2902264e082e7001228ac2358041030e287497e81710c12081c0f28937120a3eac9668517047a112480f8907110e177410080d729e2407407e81bf21aa29e427889330de622742678c970b6202244b74517810e00cc4c24449840e5ac40438033134a54bc4c242e7801201044e0818703ca0b9c224851714da26bc0c9835311aa40dc5434517830e287400480411382061c173844908d6145c00689b5286235dc1a989ac8a2f0024020818705ce2354224c2072d1229aa173ca3b1456002402089c1030e081c32380270c6e0084b4287592c2a04941738a6d14ce26143a781011c2638ac30d8e2909de5aac52f42e7ac2a25fcb0a96850b420b9c2f485172d5629f43a7947f1aee325a173d6ab0202006401380fb05ce2a0427780e11bc6186c6f042e78032009c07d898d1bb62a020c3c04108d6061c17387870892290c1178a3b149648041c6835b244111260c389c108d600241038a2b004e00840928a3b12fe177422490750de60e34a8b42e788d601044e0818705ce0fc400c802b215206142a788cf8b7e17049a04787a1be11aa173c461292e267451985f71475062e0b9880e830f191c02086370eb625b41f8948f001227040208a2b03160fc4a4780190056061c17389a712ee29d40bc8d871c6a08d44c342e787e2523c17387872d5627c23c3c3c10f0e5aac00c83f1291e00ac0c389a902f2361cb4c8e348f0f0fc4a4796ab14f90b9e1f8948f22860b9c51984eb00320fc4a47802b030e0fe48f18ea11c8a038411a817912e10b9e24680190056061c1f887870e9e0fe446789af046a0b9a3c3c4eb135629ec11a88030a4a3a92020c46b00821e1c1c289c68f0f11ac5158009008223ec4c08787070b1ffc1c2879f0dce1f349a04787a906006431b8a6b14be)) (q (ReplayFast.packedGroup 6 0x1474785487f8fa603f40c98a2d146216441a7887f225206f43a4874d02ee05cc02e9279134e3262168c2d1192138ce71981fe85a30b446384f639f4e0baa7aac3db128d3cfe07b93909e3f1bcca3a87849e3b03bc89f4f1789660bca789c22b20fe14942e086250ade5932786c803074657f23bdc7110a1116ae08081930bfe165403e84f3083e48343bd85aa808f089c2d0928f1f92011ca07484d9eb646ec4268fae9e0b059c7f84ee9a4320d4c882896a9dcb39742928add2c425a7c6194ed78bd6428a6cdc69f22e518e631c956d1b7907662d08227033a0762200c5ed1b3506169628400805300a400b81cb0309093e126824f1fb51c2678693ed1d75043e384810e9da3013c94b4d939b264d12767c1150a223b2e1dc871127613b1e2c888c29d7f16740e693a09c8f1ffc0ac822f1c8d3af631a96289d6f08bc1af92709d570a24236492380be19f4491437b86fe173c1bd8fde9d2f3a94185429185223af475c82971b390a461488dc1051636ca148c291258d39ae1f983f509be0022724c3f307ea0024288924e87d33a9439841598712056497843d18e621a1439a41598dce05621bdc3f31c9200220acc3591cd60f440ac837b07121ffc3e487570eaa0bac1268ea50e62053c291831104e60fa20acc37b02b239aa71ace3518e121fe43f8ca5217e2cea43fc87f231505661c483a30ffe1b9c9ad82eb01da03cc3e4815902aa09341668e97260e0dc439890210ebe0be4753c73f06993a96388800928e13a8637393b89cfb07940c990852a3136662fd957086f70e243ff86e70f9219cc1bd80f318a6097a1bdc7ff1cd61b9c75083890f9219cc3a38249045208d43fa82ef1cfa547400a80191d4a053c2918ea706f63aac39682f924924bc41d1879b0ee21d541a79387069a17540c78d9916262cac8d28b3a9b3336645cf913518e1366671a8d99226a145ca898b789d571c7c1d186b10d160c421bdc39b06f53a9e7db93ab0be63e9a752c7ff1ce93a860ab929b0e6939f63ff838918a539d60ae82ff0e6139ae1d18e669cd314bca814e678ffe0e241f14e4d865e0d32725c63d0eee5382724c51109c1391e1ad963c834f49f40d34e4584d21122721c1a1210609a4aae834b02d64a1a71acc09194a255c6504e3383c6406a715c5f30a9d38a618487110249389e81993ca9c3b1a1c3584e13a166216a708c1c9008e061220cc0510831383e09d812f1c35383600991f526c9382e29c8ba893a30e9c4e8414380ea050a6f6c07b160512763ba81a9093a0d2a6f3c79f0bea39d26f2d3810b821502441c659110536962e085bf067a36926f1c35f27ce075a3c7c9091226241c7c3858d1cca11043bf46b58f1e1ad43da45518aa24b826f0d219032607944b4886f0415376e2f0878b06a61d9c8bc41b98be606e22b0c7630ac247426ecc1a9077249fa6e5c5e923a536f6a479149119136d62ca88d120a649142234db18cb600f41fe4da5866e0e026d1c657052a3d2a6d0c5f5097d365609793931b273f2c18c4d878bba4a9c0fd4d85a81237226c1c5cd0b7e500a6bac1e70f6e46ec650966b12b535a659b9311194135560f385e9218246ea494c67d125135162cc93bc9a5f3c849f88f049a1f092c126830a9523010c7f14a61802248ca3f1cb372bee2cd203cd23100f109be137834a8027004c90947a3a9ee553a29ed25d069901e654887a31a1e079c29e958b00f21f8c2ce8b73120e1fdc69747e38f321fdc6a24079ab161fdc03c415b83860d3203cc53d15221e8c68781e7165a42dc63f8a19143a562c3f187990f4a0e2c2f485cd0f1216fc6408d2f2136241c4848747110e37445b9891311a2414c7d787b50ad6166c0b886c918f2153c42983f71876533403c823f15aa3a1c3be8a6080f3165c50b8a1b02b631f439784f1083e1474222807918f53516a649181190134be84f8c809a1f14f43d2923118d1342e1ac8afa952348c429e8ba094c3164499a807d09fa581a49fc3590a4122fe33586670e59217638a90a117cd199e333866520791f8600a80ac8f471e6429e9231190514066458501192914f61dd87990f4a14f41e0838b175a1e8c570885d117e30343cc87a518ea0e3c65387891e421f849fe8936917f17441df8a8e90bb14f43cc87a315c221741158a9090bb14f43cc87a315c21e9463a83c1181a0e3c6068bad2cae1fdc59c91372306328a3d1c3bb0f3214f409387a518ea0f041c587a3181a0e3c74090ed04791f9664a962119391e8eac587990a7a1e8c3fb8ca68f471e6429e85d1175a1e9463a81e707820e2c2e685bf0c12177449b8907110e4dbc1008c9501ae1ba417992d3236a57e23d0c3531671150611394288a7b15042f485d10a7a24fc1de87750f4a1e643d087890b7e1e8c11182271a1631948da87e521361d3ca1a960b18851f966398ca115be575ca0c83511a1d1e8e29e83c12abe217429e45418a7a1dd41de95890b7e1e243d287990f421dd429e85d1127e0ef42a083c12abd15061138d0b1756319484d874f175114f63d2879907820e2c2e6853d0a821e8c5bc80332aca1f9457e8d2f116e22fc7d5903b22be427c07e8bab2c2a2a9c0808ba70776138c30d8a609a5f0f1c1a891b517191e8e2a085e90a7a1e243d18887115637447ad94190f6634bc0d69039109b381c0b38039109a1ce2697c5e91ba2) (q (ReplayFast.packedGroup 6 0x324467d8cf3164f143427c807d128f380ca9b8dd6897f056456e83a11922062c88788012c420e240ac8add184a01f40ac84be88c313e400242918522062c10ec46115ba062c116940710060e846488947045a501c5ad84f910060e9480c821d268603f45b2847723fe237c94a88d106b2441c59349478742321c6488add01c201f46f895371b21118611688032c9641fa148c29116322d145b6818b10064bdc7eb8b6e8523251c230829093df07940f38c14928f0e84648818b128e2b744f78d011862185cb108cf893df062c40192f7198e38d46194947a14616fca998ca488c330244b08c7085233314a898c3083172ea4148818b27ba062c0ac8461052104fe070813e88c308e44f7418b966a0a442308ca119463f941148add21ba03f4a0681f3040e0d8c1c1894703163292230cb3519460a442308ca1194a302442a8905202616440c991e914cb03f4afd893288c3437c148cc710742324465082911752079c65181590577596c56e429197520a446508461074232446388a010ff2405456e42919752328423083a1192231c45008add166a1e440f385f91922179442a8907110e374470387b50936127c24a88f51a9635646998d570a46055c1eb82bb24ce0a4462143a19f9e50147e7822d18123f3c4018a650a3259fc7b7823504662cd41d08c869e3f17342e7934087432b7403e839b07424ba40588dc88743064c2b683a107ae32943b3917d29de310a6f0c0fd0de63782532cc711f9e29942d08233256129967e794051f9e08b48198a651f9e08b411a8add2066200c7b785190bda3c7c7ff86e908321cc424086f31faa309461584f31e5d3f563cb839521661f6c42d895312c625a4455886f24aa3f52819cfcf046a2b749188519100659fc7b7856b19e63c7c79784f324a233ea78fd2311e3e3f3a817d5d326513f5e1ca94fb2166258c42d8953115621327e7c48d14c632827b4c07d097f372462980b088331cd425c8419097d3c7e1c4822d18122cd46518e3592c23292023c35b074a533c0234d75857a5482532ca65161133a61ca951494cb544c5c24a6380da2ea2081c3a3281501b63ec810300da17748f38ca480db01b463f495f834649f410f41fd83ce17741c78f690792257c1008139025607f24afc85b110e3eac4839652877734048a98c3080db48c464881030776257c1b182252036173c1ad83a5299e40640ce821f0346079c2ee955d252201b40658fcf0b06183c483888703fe08040b880d703ae012c949929492bf257c4258fd71a02558c84d495f8f2e454c4258c31289a426a425c35b0f510eee1dd87d980f244721ddc1031aea32441dd8855122223044838dd1110e24240f385dd0c1238d478f83b92cca06a496985c10b9e212c7eb820101ae257c3ec8d010f6a0d4c36483cd097e1304274851d0a2a0fdc56e8cf3026a36d24afc855120e17747eb8dd1120a404c5318a6519d6338467490332301212e3048e351e3e0ee496985cf0b8206a4b328855120e221c0f385dd0dca31fc10080d7109612fc2608add0a2a0fdc3ec8cfb19e61b1e03e86c68fb32414809879707221f643b1895e9e3f30cc9e08c1e9c6b21544828fab22a640bc67543bb820635d45a986091f661dd4868911d07762db4230955f0f124d349fe8b18927f06a449f4d75a462040c1b18c911e3e2cd471a966510aa241c6e8890520263f5c2ee8609194a328c5188a2d1aea3264819c7b524321d2480fc6f70d66220a71ac5dd0c1238d280ac6090bba0d8cb418e349fe31ce41b54f1f8bba182437287ff08c2183c48289092026244c3d4834f194a1e5c3b38f1f0fad3fa648289071152221c7edcdd110993f5e3cb87911a013f564268b6c9f6717745a991e716dd3e0e1ee8e8082072ea40818c709bcf1bdc44147a987124bc2081c1031f06379c86a8c91181218249ee88050eba139c51782c9075e1ea466dc35d04d23a5c47dc25b0d564b5a3d4c6e9059250340048fe521ba07cc1d781a119b649f41958e7b099a0e041bb8171095a16fc2e687a9068623ec18287310e5a13a49a8923f1b0d336e37480f905da3f7412e84bd1d2e492428a95e084eb09a4a77908301420cac13a8cdb2b910356077848503ee043406a46e18dae1b827d0c09d0565135e2d884d69bcf3e0c6488c7f1bce43547d04de7875e379a7d0cca529e2328a6f3c3871bce211c7d38ea09f1f4dec7ee897e9f0b08f47474f83820632447c1906118113e0e1c18937120e221c0f285dd05921ba482082ee99eb014c67a4f67845e269e1ad92ca9187221c6e882010f6a22c606b952090ff1454abc4103975231c4081860910fe3d5c304823b194631fc0198c0890ff040c3048f5702062cd48678c7f194a555c6044103820631c2168c9072315040e1688b3502063f940d4887f194a1dd4ae690b907b60f74a5f82f92c6121fe7f2822915ba437407e8207281a328c0c5c855120a404c1cd83c1146228b464c9201243213d41cb86f31162062ca868c428317215448888451212414c2c885dd00f644841aa813d032a230c06c818a82072cd464882d110aa241c44389051f560f045188a2d181244ac8f8887f194a0e64ae688b10e2a326408281031292062e0bb818a90ff21544828fab181247c4651890920a6404c304921910fe0e0c37980fd073649e4aea83df1932310c11c84c706aa) (ReplayFast.packedGroup 6 0x60c0d083b9200e257a82ec3b91e414126b49936ea00f06740c1818103965844138955c9fab1b9428a87ef86de1fba7dec51d1f7911363018777089933de65c800921ba07cc2ce8f3f1cf60a146ec47eb9f2607a4176436f890a0994201851503020dba323c4771fa905869ef85f30dce1f1c3aa947124921cc48db83110d1605822bfc6370c8e33da1dfc3bf0e1e044c3f540978ada15fc04b9006a0831e744b8503d89ce0ebc26681e08b5b221c2d641e19f2e0784326503ba54a3f7c2005037870e0b245a25033870e32ea47fcc5711fd40be3a39062a03f00242888e6aa02b3a94b1d4fdb82964d640c181dc9faf09cc1704fd589d647fa7e7c18305090d5eaab8caa85a325241ab88870aaa0b427d9c74708f13dee97991ee914f221c6e888a726dd318e1898c629ea3487c7a88f7d120e0fdc0b88dd127fe15327a7c1f3076a3d3a7b8d21f1efa596c7a8890702e216d41fb8dd12c0a1eca7a8c0e11ea2487a7b1c747208d3d3ea4c927e9e7f06040c1927c8817102c2a640978b82078c04b4ee991720f1a270c4e100113b96204854c82c709940b190429cbb31dc8dd8caa99fb01b467e4e358dca3dbc28c85ed1c27120420c4de78a4a588a466c58709d62332165c5ed05953796004935899d7367c6754d598e2233122fdc5fb2515355e2e085d128c5168e2d1933299ff1b9c91c4cfbac66572267cc6e91e7d33de75283f52606002223ec4f3083e47fc26a95a108fa379a67ac2c9070133ce3a3939c92371bd437b891a99e30f047ab4ceb87f23c9a673d48918093346ad395b2998b140c3b04cc38bc61edc86986a6998307cc1da933e9973048ca764cb3ac2630da643c3b925a506ae0d590211fbe4afa29fd34f0a7d30c60f983b5200d30be35795f29857088c7384c258fee2bca60acfab22bd2dbe2fd967496db13ec070911e96d701d42a84b659e420f0c78847ed80fa13cc6eb47eb8fda1fac2bf909496b701149b180fa96a70bac76882ee968b0bacab382ee966b03941b54a638a3659fa518c5410b823172403c6e30d561cd2165c5191ef501de34d807685770b2cad78b35194a201c15d83530ece597c6044a2d891a50224a3c64d059a3a5a15dcb3505764f7453142bb966a201c16582bb02b2328cb018add076a503486e80fd194a165c1a989750e8e139c1648c99128e13bc51686f3061609a462183612b0d28be397861b0e5928b69c59218928f28c451683530b2e25d43a4878b0ece17a46488519128e1ba451783530b2e25d43a3878b0ece1cbc3798ea51dd225b41898c8718861014a8242bb900e298c5b782bb16d9298e5318806928f1a5ca6989411286404c6e887d7203e40fa403c15918fd0b2e1658b5b128e05644038b531f663d5c5a24b53928e05647ab82cb16b6298e5318c7094cf486499289f294c74f04652480782b22dac7ab880685972d6c4a3815919d6056467385dd27c2241c4829013037e1d9c53181a90772401c0f181f319661e5c3eb86f30596087cae780fd02462b7467084c92b410b2e0ac83b90352401c0f78ce714ce2d4c11f8213236e0b2c62a80f310a63344291809b02b92d6e4a381592abd251e0ac894718fe302459a8b5b1d3232925add4df19fd251e4a38b5b0e1e57348688c0902b2062c5b695651989251e5ad8add02b22d4c6738c1f14c6251c7a74b5b82b208ec0438c08964f0ebc0508e9306ba09a42b69083056633d4ae44b19876e1092547c123275e3dc2403ccc3278233fa07ac1a9151e044c4a680f51ec10e860918f9c85772d141c894a512c6221c4558fda8317081c11b803282b32ea40ac818b20c230241d08c9102b2062c40381e51ece0aea4f7d21f128f5504483480782b2328411988770b7e17049a0818a8dbb3dd442382c90b820cb436e8f631ed90eee40382ea8317062c0ac83bb128e330c112901b03c627ba4a3c803128d062e0ac83bb03ce0e84648818b13df0e8464881590776179c93689ef15b9062e0ce8225074a087c07e835b299e406c936929502462b74401800919ee13bc0658f8b08ee15b4678834b23fe09a446f818b18c127be27d963f0c210eee0ac884b077631c22dbd2b7245e4a121ddc1591e1a16dc3e989ef077633f24f7c9ef22a630224f7cc2f0ece40ba2dbc159074232442db85a10466200c3108e5d0b7e170428690231dca33ea2dbc5b715ba0e8464892311a0233fc2c78a008b6f056411793170b6e340467f9563230116de2db8158928f0ea46f248cf9c26381a10ec35b2591062e468910682b32ea40c5821d02b112fe37186a90e690a467d591f082b3062c40182910e2214240ac850d0e624bec331839d0706542c97495e085230564467818b100642441d08c9102b20a4456e80e1073a0e0c16492e925c60ddc54e80b11ad6550c1f3c0c3276a0492148c1590316200c11a838326fd05661488159031620042f7822d266e0e8464890d915ba03846f89537071236441f38a9c82b3062c1488801074232444f784bf168a3054887815919722b7427c807d164e03844a38cc0897f062c40083a11922443c0ac8add097e2c645ad84f9164e2d943fa850d16de0e541d18f3a964f588456e44bf874232440ac8add01c2062c8878801097e30c46128b271855251e2868946986312fc0ac8add07423244070818b221e20043fa8c31198f42ccb394c3195ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd74389908316ca37e41b986c28e131c0418980710fb217ac2cc8af30e263122383c3af0a5e51cc46481e1081a4a8c9db903a8e0301c46c187d9079a22e43808c97113a2b8a380c8b9110e0ebc2f48071044e5a143ec85990a5e3f3c60781e516e607fc0b888c904ca55b481d81e08d873d3481446c18b2e244c82992d90e024c7a319c3930ece538c40983c702e222ec9cf88c88b6b038470245ad9d4a332c80a453d9d4a407a169cf9728e20b4a0d2c1e905d102be63a93c1195501c63ec80af00e206943d0848b0a7a15169e08c748a7b1f6403880af034a32aa245d5e716e906960d28545090610243b3878b292a3e42204cc772aca303a0facb4b071e2c7a0d2c22b034a0d4c2cb81f50ece1e2c9e089751f2231b45698747071a0384833906918dd07d663b8c9715c6498407080d51aaa0e34833874720d2327a0d2cb3b034a0e4459541a581aa498459540af8fb202bc3d081a503ea32ac606859703ca48741c98747293a40c20fac0af167106961da906703e608ac03885eb0b3205fc0d490dd0232056e814848a815f01c42f5859902fe26543ec86010a5e0f0405791370a8a186c29e8747291e23249df8d4509ce05c40fa81a50e0e0e340ad86670cd6102467a872f0de61c442d68329243230146019669180d16b664b8c8d193e303c7fb81e516e6237229ec0af0fb214f40b88dcb128621448e7848389062cea29ec7d9015e1514319838d078244dc30d823700e217ac2cc817f132a232469187a70e7e14f42cb8975181e325c67a85cf2a22327c2d68059129a3f7a2d6c4770bd616649d0896f191a057420f84eb01fa134491791f08a7b23242f58d230e7e1e9c3ec80af0a8a18cc1c683c1046e16640bf89950a7a01644a68fdf19e914f646485eb1a461cec39f87a725461f6405785450c660e341e091370c3608dc03885990c0214bc9d08d1d12de004467a815d03c603f408b84330b02063c29e832912ea164c58b453d992e2da458f8b6111c6191a283c1c31d2d02be0d480af0b3217ac038822b002640a40f9817f281a122a06ac96311721b02057c1f3045601c42f587d91192348c3a387a70e7e1cec06a80af071a33d2057c0af078d03561a79184815f17a445b88b92026221c6e891d90f66325c2da936f15c501c63ec80d500e2141c3d080af02e232ac3b390b510260e4c60b40af8a0e1e843ec83c100e208dc2cc85eb02fe232413280af0e8e14f2057c2650b320a1428c8af3132a17ac057453d8e1222dc45d8fab1226123c3f492bd0ece30da283c07101aa1f642a2850702e21c1ca4a8b3b18ee303c2cb90f68a0f1f642cc8af300e215141e082370a3217ac0bf899511920a1413287470c6602be1c685070a7a006c01180ef021a3ef48058719015d15161a98ee709070ca45894071878203541c585990bd605fc4ca86010a5e08ac038817103520ee42a2948f277e351482194b703de48d424145458b32035403881710d860ee40d48a610a32180429783c10a8a4034b3288230b5a0d3c84182da9047208c1b093e304d22bba411d0db068e25dc23445ada5461d1c21985810ec61dc43f493c7128616b425e47098f420f1a361c07102e208ac1e080d5071616642f5817f132a1b0c0b190430e8e208a361c59902e20ee40d485eb0c0214bc1e0923513c21d1ca4793bf1a8a52dc0f7848389060b6c1b08708890709a41a687770ee2193474b84830d851c26a688db9068e420c08d91891fba1c2456349e193c2208e6e5894310a2473c59547038af61dc4381411b827604dc41140718bd616640bf89950c0214bc4648d23050a099439f873b238606a47cf83b903520d34038925d005a046c7b04a8f8bd61664300852f277e351427394b703ea06940ad47e9a4ca1e0c2c98b5e81ab0f0406a84030fd24dec11b47e98b3217ac0bf81f68e0f17a41e388b71172404c44391d903fe07946074633878e22dc45d8fab2026244c8ec848f257a303a06ac5eb0b3205fc06a81f78a3217ac2cc87e883c317ac3009473119214f420692a30c6607da06ac3c101aa08da0adc1e10eee056a360c3c723b23b9a0fbc1f7090a2d4206ac5990bd605fc4ca850701aa0ebc29e86050a8a4dea302c5eb1a8a07d40d28a8e8a7b17ac2cc86010a5e232469182850ee21cfc810853c82d3181430b8599184a1fdc2f586010a5e003488b95830e0e10cc008801b2a9a05a43604e0d9f6652923f5d261071e3ba2321c5eb0b32180429782c92b4a1fac3d18d1d0c861e9c706506989de11e27d9d01324bd360e118957495df15ec1a64a8f8bd616642978601296e4efc81e47e9a81a002486e81f3077206a437482c90fd649f419584cd0702360c7cb4713875e3a4c1ae82690ee231940e482b90e3a542a057d1b7015d121e2f585410b321fa41dc81a902462a3ca6e86eb0db635147db87570eaa193438984870af62bbc86d4e059aaa13bc7d941878eea061a245c0090bd6166429786010592122ca4793bf207a19ac700c6752b49122e95180092ad218cc2458b5090c30ee48338009035217ac2cc822723960c8c0d192752162147c31c927c8fab11dc07085e70bfa4dbc42d886111b2482c1fb8549002640a46898e011c0a1f5447b506782461c4428693b09aef1fac66943298bd207941c98d770f161d1c46481710651418e0c08e7a880310042178fdea00f) (ReplayFast.packedGroup 6 0x178c29483cd136a22dc45c87690eca3e1c6e8853b13da1ad432d8b5c93c30d4434f90e70799270e3a785e3287a43ac6aa8953025630520cad5af0329264e37084b8832b32ac0ca818d0e9e264c60749b5a1fa1e0a4c9c5a1044e4ac464b80e11aaa413463b4195831a1e64655419186a605e42f1858922160f342b28191032a22e445d9259110e3e1c82991330ea207ec2c581b50882264a3ccd099167518ce58f9099186d0636ad78071194905a628c861280e30f04038818d138605a43b38799136a0794b0a839315a618cc3cb94a50abe25141a88967115603f456388e106d209a415e830d0de616642f5966315b21ff484895b715ae3fdc56d49b580e206343cc87fd1b0644ec55d479982d21e641c981e50ece270c03889b513c2157c92d888726de56dc64749e18bd631b43fe90912b6e31ac9558c6e8f3305a44e18071031a17ac3cc81e7294a42d44b1834f110e4dbc4c38c05144a289c544416980e206341e089e12c2a081c577816915c52bbe2cc8071031a2784b3182072b6e05a43804a2f98de588463649e180e206343fe913b02d2303a3ccc9e117fd05a63cc816893c31ff42a049c391b601c24dac071130f1664b31497580fa13e48a381b4902b52941c894b88df70e4c508437d9ffa0df236dcc6b216a32320c6c18d06a60f0403888152d6616643fe8af30bd642440098ffb152e03841dc8df6831b0f0403888150fe65acc0c688db08f32b4c85a8ae2831b0f0403888150fe616642f587fd2d662bcc848801311b606344ba80e10bce120c36d81e7216a4cac42f847919191b6e0708d6b00fa31aa23cc5990bd601c43fe861d09d201f480895951b6906361e085eb0b3201c43fe909115e62054b5995b70c3a1fcc00986db11b6261c1b084e90df603842f383b904d2063485a932b16c22da442d841f08f206fc3aa87572b423a944d0418d80e21ff42f590910b322bcc1e088152d66004c36d81a90c3a13a4adb818d0a5e18045a184791bfe1d543ab87bd0f8a492474b8687059a431a4c3d32f12eb325c85a8c6c8df7325c85a8b40890748d44e140138b3217ac7c980fb002625ba06ac07d00fe2c8a038c07109060c8c06a852515c1120e241807100660c8c06a85251575120e03884830b324ac4430448380e20c8c292848301aa56bc5698a9727822b8a203c4ef080d1576022855c8d0307944c345438d021bea13dc27b0a85253673593b292631944a2f449d877a12722bfc3f30afd21de119887691c700d46d1489d893e36c22c5c5e30b15214601b89b4909308d485548218cae39823f3c159178d1ab62ce8fce841f0144b0e41658f1617a41c991d912c637443da86ad0bfe07943b38f5f0ab623d424a87e712d221bc107812b110e07fc01c80b727060594a5e88488363164c0d847eb80564a423f2c5bb244512962f284a48f0310d498d46ad8bd23a7a2bcc5790d591c0e1ad94008cd739ac7bb464389de5aa231cc7f929f9157e1ca855e8907120c03895748907035457080711fca03540198aba86e735b4a33812f1ac50ca6666880d186d08662f5859905e60bac063902881ab01c419182050e4e1ca439080d507820ca41c58e891d0e3a2c49886b30cf6249c48086f90df61d9c10c8c0d24b631d210cc0d5065201c4191820507820e2c73187291d0e1c8474587271d1216649588931124e0c4c7f0886107820e2c3d08e7306c240141348e5681ab0ca4038820506461664958850d0fee035403880330bd20f041c58d1f1a422ffc0f3879124be383447b8c2d08ee30a206ac0710646147c2cc92b101aa5a1419481270bd60f040ce92752a9a060431c838b1cc649f410c8e09018a04ac6f440d5865201c41b980d487cf0d4c58940d5806608142cc92b10fee3014241889d01aa5254204437380e20ca41e0838b0bd616640bf899503520ee44af90511f2636046f481351cc50ca6194807106460814390850d0a3e166409385eb0c0214bc0d083af24ea542c0d0826904e24974056834110410ca60388323040a1c9c390850d0a3e166495881271fca190c1f3893282371ddc3814071823601c46c18ae102360dcc3b38071044e0ca460681e5072631d42af925b128a221c64e80fd26de1c446f58c9486530dcc194811b00e217ac2cc86332bc61c4c8138af30a1a1f92194c11b00e2089c606411b86e63834194811b00e2089c5ff411b86e60ca403882271b062aec1b9832900e2089c2f5859902360d3c1a88bf70e263a4c1348af321221dc43d1889f03920aca08dc373065201c411385eb0b3219aca4788c902e2060c0e481cb02360c4c5fb871304d21faa08dcee3023636aa335c59900e25a14113837306521e2c3b38f91071a17ac3a3956d254624344a9895b12b2257480988631226230490c8781079a1bcc34b8313145e19ac9e393b70e7e1cec67a81e326de3a4c3748bfa86e71f641b98caa8fd7409c57991bd05711fa63748a2e86e70dcc03882271b061f643f48351181e2b8c63b8c4903ca1e4492f838f04d23eac454915f06d203f408082bd061a1c4464f47e986e61f643f487eb18ed208e39f8c648fd301c411387098fb2303a1b9c071044e360c3ec85eb0b320dcc1a88c0f15c63124389902715e61434380cc972c42327a1b9c7d900e2360c5718701075e01c46c187d90bd61664300852f06261c2464b80e11892)) (q (ReplayFast.packedGroup 6 0x32e400481f3033a39ec0ee809d1bb110163368e0087971f641e543e78dd239421e5c071195106ee03883c1100a30ac571418d83963d72044c18d037602242ee91e7165506ee0388b36831b06ec49b89091226163c164818d01121d9c1d783cb070e4eec202839307ce1b9cad58782880b02240c681bb075e0f2c1c38937120a404c1648071078208ec3ee86f313122bc21e5c071078208ec3e988051d3a0e4c58941bb80e20f040c6823b01122c6c0b2839320662dc20c6c07119e103fe02c9610817f1a7c222408da36e0234390815c8123103c26040898fb22cea038c071078203fc04480bf2c2a0aec04883932c8a16243b383c10bde58543fe85250dce1cc439a86f30d2e57fc4a087850efe1d1c3e38999133a0b6c3cd88070d7d02460488071078203fc04480bf2c2a0aec103818d2c8a46c4204418d840e0f04b338b3a817f01c40c68add0bc614a407f81bb07261d9c0f285ff12fa25e404880bf15a506361e581bb01fe081c04483c1012206341b3c7fd0a1a184a0c6c0ff00e228bc1b385e303190f2e07f820701120f040b4418d831a57aa0b4c7fd02d106ee044914b15c602248a581ba86cf3264b108c90837703fc103808907821ff4309850d0a321c020cad0b517fd03fe04883670b420224b3187fd1bce59f4286910f01fe06ec0388bff1576079c0ca4367812203fc0dd80890bde0f043fe91390ada15bc1e581e727821e5ca528391216a258c1a7835111562c441b3832125b90f2e07f8bff037702248ac81bb0112443c3e994eb11b61b6a194cf412512380a0ddc08922ca01c415d85e30a5217f40dd81e727821e5ca528a9712c6221c47a936f265611d459880d7059506ee044916500e20aec0dd83cb07f2236c5698b2b02f20d4c4ba41bb81121ff48b2807105761d9c71a832901222b4c5958c6f00fa05e41a994d309e606ea1e5c08911b631b2194c69701121ff49e841d98a321cd202ad1fd00aa076207fc0ff01121ff4292967d0ada432407f808922ca303a07fc089229603fa0cacc0719ce412460240ff95c606540488071011203fc2f185a10ffa443cb31913b2cfa325c60c8c270a1a03841fc8c2d2d264caa0cacae3012201c415d85e30112443c6468c771676145c0f3901081ff4564619409191b60226044809102ca0f0407f9615072601c415d9645167102fe3cb855f234a251447a88871156065c0cc80bf20720da40bd86ba81ff0224048816515c2022404881950bc6059407f832918ea06363b3818c865303fc044809102ca57ac63a40ff811202441c9819502ca591403883af05921d7451e8a41147e2ce427380ff0626336c62340ff875e0e4c0b280ff2bc609a4a858ef91dee1df438e8ef4831b06342af4195811202440b28071194506364a2888702564caa07fc39303ca536440e881f0796065c0cc874b0ea222dc45c901320e2535444392070cf603fc020879523810246048818d181906463f492b0831b06342d080910112089c82683b92952406409185410c3e00243908d0f27b257bc63a418d81223034b0980910f420244044818d0fa61514245418d8772437403882bb01222b843ae8a3d147e2ce427381910626311c16482691d2e1b8c12d86ab2b4a0adc33b9409008a101491b40cf85c21b8c05dc26d1d2d024605d8089031a024406794952979033e0388c088123022405d818d032a0d441a781a10b4217a403883af299e30242c4874f028624340b8895312b6077480988ef243214ec37983f71cf616843ae89e917ee139c749905f012202743bb8ce7005a17b428c95d5019e264a0cac07122f630220c6c5a1011201c4113904d07724064a5485410c3e048c39080091a1e2a241a7917b216a31c20a1c5890e9e14fa05dc0710576426458996130352022403882bb0e9e24344a9901324321bcc4ad884322f60d3c84c94bd071a533c3b3878b0b1217a48b9869707860e441e0875d152e2cac4ce82db09ce4374a068f7f01fa2ccc3bb910916621464370872e8113050c04480bb032a56bc0c640bb832a081c05d808909260d4cad7832889270224ad78b74832b56bc044814319662bda0c6caf7046247ca05dc00d195602260a1818d0782065431980892c2a16240f2874f1a1205ec2ff85e32b5e2b9c1c7943d21d623e46aa847b12b602ec1a888ef26ba14ea044c633032a06340a195af0782062c2c481e50e9e34240ba817b0bfe42642f189b113662d2ca1e88f91aaa254c4ad84751f5623bca88915f0a762da424980888c6706540a183c10c6658540068ae28c6706340068798832b56bc0a18633032a2b8c3b48c0e8c67063484c81431542584c3194769a826325c0c6876912b623bc8458a0702e2458464647698e9e39720cac18d213206548268c0e832b050c0c68aa12c0618ca0a1d5af195656bc0c68195138631dc0c681950e9e0f04093818b00e2050c18983af0eba31241ae87691e7a0f0c78c4769875e1d745238c4909ce09a41ae82c90d6b542c74b871d04b60ad20a1c18d032a07941e08127031616840d081430d6a325a0a1c5890e9e34240b885e3114e4dbc45c883f10be21941e688eb12ba0d3c29d89ed03ba125c0a146b5891a06340ca858903ca1d3c68481710782049c0c585ff00e21d7452286b518923a4c82f8efd0af632342798d59193d1ad63a7835113c216243a78d0902f6) (q (ReplayFast.packedGroup 6 0xa40d6807107823d5c057414180e200a404485dd126e241c1e0880506a605040b288871c0e37448dd87910f6a1b243a380d71f5e05c41b181ad21320aec204838b1ce2321c78882f3047e1704109836105564c4c5a34165828200a40d68071078231dc7ab823b0066303a0a0c029126e242448989071ba22414809876714ce1a5ca694089805201c43ec8089278232a2044c3c100e200a40d680891992340ca6f8f571869022601481ad00e20f046398ca902ca3d5c6054029828224dc48488d1120e221c4828fab0bba163c04482c70052454c0fe958d265640e46e7915f06a200e40b8819703321f6405b8a49148a3124571880f1016417c0dd8839104a323434b810913ee3aba014c49302820a7c16383cb03ca24dc4828fab011246d463b8393041a158ca6a80fd121223444838f87110e1774014807107824bf4100905902e2035c095853d20be2b4c6388c6b014232fc9898c6c8927050414f82c7079602248da8e6f18ed0f2e61c8351126e244446087d9224e31da163c29f028224dc482901300522ffca528708853f0a7c04483af058e0d7474982692106533c24942c7875e0a7c1c382c90dce2d141e5429fa1aa0224163835d053e00a403883c1100a0ebca6784d502ca0e4c52184cd1d3913561ae83af299e0f046558a4b0066133613a823c858f0a7c0a084cd21aa0b1a266c937120a122e1c995ff14125352163c141053e01c41e0880503ca0d8c49b89091226241c6e888870bba00a40448cab18924bf472a820100660d4424582c9099a32943ae956313da0b1c8f644cd82e239ec01c80d71892291c52583af06c614dc48c84d503a2133419684e71b6e1d1ca8044d58b3a0ebc0d084d51fb63c0c371832d0b5914f61ae859d19f64222266c4cd0c6e14f2266ce7b01ae151419b83410999151616483091d2e4d64371825d2b49133616480d706c606841a684cd1b4a0b8463295a51a02558c3ae8fdd0f623d0c163c2c71dbd135616483632b4a3f74529448b878208f40198c6706262bda14fc29f219e00a44f2829f01120ebc245835d1d2609a484184938ee2124a13ac35d075e09d2249c38705920f2c7508e970eae3e9a245c3af0052303c14f8141126e2424489858f17ee0d4496c847b8e8e0f2e1c38d571ee90a7e86a8029181a050449b8905202601c41e08c0f100a480490c838d0de60a7c1a8950d17ed0a7e0a08937120a404c4838dd10ece2424489858f0a8a1e120ddc0a12b89050614f83cb03760e4c0f28767011201c423d834f146e05046398797128a157caa280fd11560c8413483691e8a0af43b8830d0916028415c82b30cd23a92245c29f0796022401483c1028201c423d81bb072631ccaa283211e8a42cc42d95ed0ece25141a7823d15be4a1c0959526828302241e581bb053e124c038848b164e28dc51d8140892701c41e581bb0726122c01483c1047a40ca23dc3cb08f606ea14fc1bb079601c414f847b872607943b380711f220f1ca71881308f6169c3ca8793116e22e42aa8197033257fca6a8887164219ec1008653007202dc51c8a352381122e0b28071194d077e03883930fa60f0411e81df00e20a7c1c9903309150a7e1a88c4483bf01c41e0823d100a259473841bb805201c4605414181421e7c2f9859d070e0b242498ea10dce1b7c3aa825924723a942bc81412336077c9ac829f061905060a38155061a0a8c397409d8dce40dc2494029811206ec01485dd23ce02740a0960915a50506b0589371222230404e88451212244c2ee91e7033a30e41dc835d04d2420c1a584490ada1dc43bb802b02d61bac82f80fd024613546358c6f09fa16941e1814089ab533c134858f0ece1e1434b92d704b6251a04ed3dd09aa32e400483b529da595449b89091226241c6e889052026163c3198649069e533c570809d1d2a3cfca1a4649833a413c3b387850d2e09a40c6809c8c6759543198351158d18ce03887d307822014b2a87670f0a2b842a2c69714cd13569ee8cb900120ed40ce904f03e613541ae94cf04d2027484181c902d60acc0298a8689ab582c65c8c47126e241c6e88905202617743c58e9524324c544f9874913f627fc62086f518861bdc2ce8f511105124e1c386e71ed900a60dd8089077201c4014834f06a2533c62290830642124c63981e70f2e2052249c071147653b49ee809d194e05c479f85e902863282014c071216a31cc1dc819d03e632e4004802906ba09a404e9083299e0cac54380531f4100a69ee94ed01fa32e4b0480710052124c1e684d522f62b741898c60892701c4ae988b91176124c6e88913091a243496c858919f900a60ce904f03e60ee42a28649299e526401485bf18c91516a7680fd197258240388cf709260f3456f80710626311226acc6315e9124e03888bd10822b7c0388c9b188a263c649448b80e242d463941bb81120f2c0dd90a72c122b8c24583b9126e24244688907110e24140df88a90bba0674249835d04d2420caae834b06421bac0b5856d01fa048c82f95c900ea31dc0f3932b01b2327c6468eaf2822135453d85b106d5124eb058c4883771f6403883c1100a122c1dc838b0376582c624835d16ca3bca245d3dd21aa582457190d529da32e400483b9126e241c443960b18920d74a67809d02e23cfc7be910d00da3734655409d87720d74a678e930ada) (ReplayFast.packedGroup 6 0x32140f2961515aa168450c8a1d0bd6016463490630592024463d962101c24dbc2528c7d0d921c446bb89328123585456a86ad0bd6168450c8a1d15e6146437492b10fde1c4c63c8707187601fc0e4800509e631f4388809082cb10042c04059a166497a023c047035a01640b2829f181628ec51b8607071206a41a38359188a1ffc6a681df0be65a0c56f807b1b9202c49c3859b21fe465c3ce4347874a435a14fc6010bde20041c481df0b323b5c83e8abb181e0a7c5ff81e72592314c1a78bf72cc61b04602885f26dd0a7e55d8d4d0f3e55ac60280e10d8637fa0efc1ad053d059602c8047005232046009613005232140b28c7f02f2178c2948ad50bfa17bc3b393dd18d2079c3cb81ff10b6217c80988f720a623ac90487d708ea4c7c2c5838d0de630ec1fb91b7024631f423b8c7b0de245d20b2c02915aa06b43b393dd18d2079c3cb81a9130e31ec9b7885b202648243eb838d0de6059463e8123090e087c30d93b082cb1e5c3b381e700522b5463d936f10b6404c3eb86f324120e342cc85ef0ffa1f520adc15b15960204574415b80fa01ec6274059808e056c0b28ca7181632a40ef96830bd21d9c1a790e302b201641ab8c7303ce0e940d48359188a1e2c51b8a3b035a2b7c03d917f02e20f2c1ee90191b020d1c4af43cb988a2b7c03d81ad03ce17a46a583cd1b910df67c18f2086af0d6462281ad1fca437411483dd15be01ec6e4806501520124164804505d101661ac834f07060f641eb8c7303ce5a0c1d29019188a28dc51d81ad15be01ec3c0917f1b2232240b880591f91077e0ef83a5259e2b7c0d48ca719521e2c2fe85e9035a0d5c63981e71ad20df40b082692106008c00a832f0dd60d2c0b581230ada326c44f85f1192603ec070936f08ee3444987437d95be06b4622951b00f634fc8bf8db902e202c413283ca86af0e9496781a90c0e28dc51d81f31fca43740fe835700e223ec7cb837c86af32a43b38adf146e28ec65381ad188a546c03d8d4121c636e40ac80b114ee166c8cb804500920b8417941df99520d5c1c18ca92d0631cc0d68ca71ad2079c1d281a90f1617f42f48adf02c209a48418023002a05ac19781a30dd60d2c1ed81230ada326c44f85f1192603ec070936f08ee077a1abc38318e6329cb4181ad2a3635a462281e7074a1e2c2f48a3714762b7c03d917f02e20d5c1ed8d431b820f36058816307973dcc6498b6f19350d5e0d4901912be35fc1a3c05901610b1e06b8d74853f05640c481791c8109be24180131ad508361c192e282cb05946068c0f0bd208349918158841b17ac0fb8ed7157606b4601807d1dae2aec2cc880315e63014241801322a907de401909082cb05940ac8179035a062411688031c6d056e023802903ee056c64041f7805230020adc029035a056c15d94c91986320a0adc1f10052320c2cc85eb0a5e06a430081ad2d662b541dc815b20ce31a463e925f0b6a404c63d92190a32058c3798c79032201f427986670d0e1ac400291fb236d056e1dc90672d6617ac2cc817f035207cc86e811903ee056a0fec771065a46120f8c0291909011e02381fd1096011c0f8805483fb011c59b81f1805207c49f49159180107c60a08801071202bc58941df9a264c3a057c22d1d1d011e02380af00aa077c60541ef8b3a068463290450ee21cfc1a341df875206a459b835b2d3e4a0c11294cf0b82048c7218097001205640658f8b0b06329c2f18ca90f16311464487670e9e366a0cac3592a8d05861d483591c8902be0238c0b008e01548308b3680ab00a46404047815e01540238f0d1625011e11680472952491c09181e302c205940ac8b390a5217a43c58b33262a254c2fd940516610596116964882c3011c59d4055805230040148c8307720e2c01485e92ae605042d082272cb2317480c86210c3e078c393851f10c20154a64875d1e4a1ecc6a38d491e66254c47b849118f505060148b2c815f02bcb128b1301ff08cc4d340af80523004014904d1659025e2ce948d0195011e119835b03420e9402396850fd5024629786ad16c633142e88400811b4a6c6e440898bd24272038c77704dd00a601490d1011100a6038808d011200a42cb81ad0122555c0c992ff225647a42048a4b148e0aec1c680fd0d8a1e7c1c386df0b59024603889371212244c04680890052165c1a98c0f032a4b641d7847a80e301c401481ad0782023411d808906a628dc6058ca903ca021c427880d03be46fc6448c7304d20aec87f82c9075e1b1474b408d878201c401481ad190e07bc0f185c107723d5c04481a90f5a165c1a980af0bba24dc48389091222221c48988d120a62304046876727824b64a6987470ca618bc10083cd05764ef404b859b18d6214c61c8269069a0ccc39b8753127a225c18c8139026a06c2046c0af126e241c44385dd078201c401481ad190e07bc0f885d10b9e078c2e083b90112429c37381a91496291c31782010576035c048811302c2023449b8907110e0f040388029035a321c0f185dd1eae07fc0b8862f0576291c52581ef0b820ee40d4835306c23124224885304e203fc36d4091805224dc48388870bba080406b81ad0c5e0aec5238a4b00e20f0411f8ae312be596c0488c96815f0f040388029035a3d5c05793c118e502be0388089214e32a2044c7d9028202240148357181a)))) (q (q (ReplayFast.packedGroup 6 0x147c5d384770202457c436887111c225ac8ff94a517b10df6277819f2bda2fa21abc50d0e223cbc30e85bd09c603f4779819f156e50cc554430d97622aac5e6876729f625a44379285128a2f1407e850d1ef506ee5bc821d17922eec1c781ed13a62754ab28e8f161608f40d0958b17e61e5c45687670abe42d4190894511560d3c1a880fd06d22e6415e81bb04d24b74355830d0e0a0dc21a3ca99169a01fc592421da462352c6a78e8f043a08cc11a83471de60d5c0cf8f2f0a3e14341be8ce915fe2ecc5db81930b2e483a1becb0f17c22efc5f48bd9083e190a1abcab71552544c5494347846a08cc57c8aa31de6067c797851f1ed22dfa0cfc139026604ec0cf421da4622fcc5dd8b87234a064c10e8b0a853f567c5cd4291ab3e2f7a135cf31051e3b12046c28304f20a04798808d1d8907d65c08b7f07f22e120f0d5131799077e4ed8bb1072a2f320d9cf352b963c9a0d2c2371d1d03560d281b301aa0e445fe8ac500f607d206acc1301aa2af20d9c15b162906960d289fd165e0e4c04081f4834b056c5ac83951679067e7128d851bfd066e7e3944a82d31d9c3c58778820700a42f385e919b903fe292902681df068c0b040cb85023ac2048c7770eb1016663d83f918f101560778fef0336067c78e40478196087a009c0470122015400980592a2631cc1c180ff194e1e7c1ce82c927764e1a07fc055008e024400980592a2631cc1c181e50bd21e2c16488c310d2258c53291f080b301640d680ff020620041c4816903be3a3c7208ed714c24b24629829f27e60e546e48ad300f630e20b4c05901fe040c1c488010c0206b40b8817902b217ac2cc8ed7119251ccb3e8ef3034a0d6414f8fdd072a05a47628c39051a37220d2c80107123bcc0bc81590b3259f40b888c928e619c476b85eb035a00a41f08f11071a06cc9bb8dc910e2414422d954b12d602ac0589237201209ac13b8e250f123b5456787da82d319c41f8852f20a2116caa580ab2012007c8258777276d040ea898c7481ff06b40f28383020603fc0ac818903be178c717880103fe08d430d8ae11c72216c71f8133052103fe0818383035a17ac2cc8ed701fd040e1c1860102e205e40ac85eb0b323b5c4649473073a0b241bb873f1a4620043cf956b07c205941ac92de80b307942f4810300b235cc0ff862d10b6217c1c685971f56404c829912923e248641aa80fd0de646dc61c4059832607940b8817902b23b5c02c88c915a61d1c486895312b63eac809886323e24b3490c936f01fa31bc3798e7718d9040e0f285e9020607fc316885b071a3eac80991f101fa0b24afd830e82070e0c3d6817102f205642f588c91a461d1c39f890d12a63eacab7937681ff0e74164816910021e7c7ba8c531c8255ac7d4919d01fd004e02a8047012232a40098cab10020e240ef8599100217bc6298c490a8e443c6464013832606b40f290b702b2166476b8ae3020606ac009416987360782081ced715c607941c18c7724be3eac9668c9f100656d207fd55505d10156023809103e201540c9802901fe320c46d957681ff064c0f28029216e55dc63f81e503261e2c3b38f5f071a165c2f481ad01fe0b6c08181711c4e07fa081c78b119222843a394ff12b103fe164826923b63784a8540ed853e0692048c0ff0122011c076815902d22cdc6548c7306b61d9c1ca921b29f6329c4b18389110e0d5c0818ade82d303fc048816906b62cda0b4c0ff0706011c04880ed073634a459b8ca91476068436e876702b216241c183630bc607940148ca70eba574c3c587b31e1e45cc4ad886305923bc41008edb121e3f2c53c40ed81fe02440238169166e0d6c59b859d03ca06846548a3b146e31cc3b38797072a53ec4b1888711560da415e834707120d5c56f822f235a4fdc7f780ed20b50d5e0f2925b26de251464d927b19250d1e654839529f6258c4558dd1110e14dc4268ca682d303fc048816907360d6c86b839b06b632a41c182c925ea4b249dd81ef0e2605c40c1905b01ae07ec432895d194e17a43c5890d0f6a1d1c36492b5038d0a7e1e9837c850b16744119044834b39cc78883d51e0d05a60488b3681ff0154048c047012203fc1c4880127d205a40d28ce9165506969f48b3a82d320042f7839b27561f2c37681690ebe1cfc423416990020e24ab5879f0bde18042cc8ed702ca0b2462981a520b503fe0f880290282236c07f961515a903fe093820701fe0d9c142876702d10a160f280291962331c66c41698052588492d8cae81ff049c07f41658a5e1b0a07fc20702d102460238091053e05940239601281e05c40ac85e303ca07fc42d90b3050a03fc63a4285a81e05c4142416581222ce42f4878b0ece05940ac875d262a16243a7895922e64ca4489869716564c641c18803284d059659c81e50bd6166476b805916560e8c164838306ee059419693bf2a5a4f1c10c42858bc6050a0f0c2c906ee0cb49df952d278e0baa0d5c80315e5004e2f581271006424477984830026372409a8dfe82cb17a42f5859902fe26542978601151e1d1c486895b10c607fc0b88d2304ca0a1439e873b065a07840d58164853f011c0488f0d167502460148b2d00523214641878b0bd216840f287672c2a2b540488c7f29924c542c4917312a6256c34b901310c648649b786f3032231ea048c0291906) (ReplayFast.packedGroup 6 0xa26a258f3684db04e407980ea84d73cd432d8ef3007a008c304852702aa38947f3883510362a043888f3682ab012403283ed055e02b20a5c1571d1d033e7978031026a196c24f80eb106220d47dc881b238e2a0479880a98e3e3cda052c0071441023e1c98f20809b0bdc71240238046013405489d517ba274c0678ef302960554052808f013605145cc8fdf04d60b94762828f1e621aa438b89a284d7148c7978f352be6125c84b8f2682ab01340a585231de6033c05489d313aa008c6e4815504d61abc9b087330cda014414486bd085210ac3268f971fbe0b7ca61833106fd09ae5cc82e5051a3b120aacdc9009a052c2918f2f1de6033c0548bdd1e6a30bcaf9849717323c9c146805108ba113c94f8ec48297033c05489d317ba2754026802317aa052c0a98145008a3cbca60810f02aa4b04793843d1e62198c38b8f971276253403582df05c20cc41bd41559e5e3cd439a849702a9084633692528297372402680cf01522f540a581a5888610fc7988155ac363c9a0a3ce25028e3a3a0a5c0db1e5d033e0548bdd009a37fc0a580cf014a2e6477985231e5e126479390971e620a3c7ee8ec4829737fc067804d01522f740798f2f024e0f4c01140f38936126479a96171e4d02a6054804d26f2052c0a88dc91de6008c2929027097e03cc7f68f2726c211b4161815516a5052e02680a926f210d42928f2f204e049c6ff80cf02960f6471284ff016e239441780e6819f0f2c6ff40a9809a02a46e48125009a149481380a91b9247f47938dff007a033a054c04d0a4a3cbc81380a91bfe4a24793843f174505562928f2f087e00dc093836305be0b9476e8ec5051a0f349568e25000e017c0a3941d1daa188c79b8303277502a602685251e5e409c05481a5179e110c21f8f311e4e1aac209412582a23a3a06dc1551d1d033e09382c1004502a60269623034a2f3c5828081172901360118ef3019e2acc0cf8f2f01b637fc0269409008a389407d801b059e3a3c092850b17ca04045c383b501521092092c5272a6e074465c92e30479013606d8dff1de6033c559819f1e5e274c5ee89d5004637240978e2501864f5c07d8f27002201340278ec5051a2e641088bd50a161abc1648125056e0bac660826d0dc63e5a108c07d07f22c2c5f5859d2b91036e77980cf1566067c7978bdd0046035c09a80db025637247478e2500ca084421a838f08b6119479a82c91e4e3cc438d8edd05d2195479b944b089619ec4458f1112420a6435042119de6033c5598bdd01b6067c7978023077e149c392871b098a3cc479b82c91dba512cb3d8f58819f033c779802306c60d5c55783d72122147c2f58f2f097e0f646ff9409008a08447128cd11fda3b745588f27268a131c24b8fbf1e6e3cd4448871705ca09ac18c43d9871e126479a894b1e4d0f5e1ab80cf1de6008c1b183d71bfe50240228b5b1c4a03ec13b82cf1b263b721ebc357155e033c01181a507a70b2406b82c105d200f4a0f8f2686af033c7798023033e3cbc28f850d06ae37fca0480452a6e389407d90fb059e3a3cacb855d1e4e25bc0fa810117b62f8c1fc8bd086af3bcc0cf8f2f0a3e033c01180d70256389403282c91dba0bbc17480b90e36012479b80ad289609dc150888b1daa204480240cf9b923bcc01183cb1bfe033c848851f1e5e067c557835704230b3c16f80fb1e6a014410843cd94d251bc9a240cf9de6008c1b180cf1c4a04bc02e800d05922adc76e9345017a22347df883b1122041c18d839327dd033e77983cd0a1a002401180c301f6004400b804f024a3b141648cc1076a413414682eb0f4e033c18943cda04e3cbc944819f1e4e2abc55683f915b90f2e6e48ef3004604d401882c186c60b2476e80b905823f1c07143bf81ae3cd4179849f03750e3e24d849f1e5e0df622d8f2686af0ebc9dd4313954a2bec03e8b9285870b2401141a5a04e0694797421d89360872152c2ff1c4908a605b812901c5087609b8aae8423125c79341e19fc23efc9a282c105863894003862b0d72099c6268f3683773f1479341b39e6e3b543598a5a80c71a0c0318266834b126c24c81b280470694011821d1d1e08b41138ef3042206ec10b8f212b16078455b8aa907222aaa0f0ce8f045a089c77982110376085c790958b024603f40f08baf07222e7a0f0cb0117862f045e2807d1b92233424187e6837738940f08aa915565a9c0dd8ab684233bcc747822d2122147c2df8f2f0016067c55b8aa903762aaa0f0c12f02560842062c5391539008e0118bbb034a3a3c1148bc9077e0782011c1a515663bcc0cf8f2f00463a3c10b811f0246149c0628bc9047e0c4c5b2835d173103165598ef3044a0f8458580c518a62e62062c07b1b921194225826a80473bcc55989d313aa0694712812f025637246ff804501f603140118dd8815308941d480a907c20a94184421d84563a3a108cdc92a6e37fa0f0cbf303770e4482e41a5843a2de40dd8211034a44dc6a58d4f2b5e0784186835715fe537c5df435783da55945828b0f160e2c243cb855f08ee273a186d511022e1c4449d85bd0ad644e20f0cbb103c22c02108d5af1bce168418681df1e420d5c1be8bbf15522ed45db810109de084471288b7060e0bec18095e51e6e3b7476a90050dea3f34161437d9bce2a9c1be8be12b722f6a1bec37d1e5e)) (q (ReplayFast.packedGroup 6 0xfe7798dc91d8a0a340648127007e10d40678f2f029237fc052887b04a105266e480c9007e10d47628ef302963cc414680350292238a0a5cef3016a049c2318ec4829321ec4148578819f10d40938ef31d8a0a3401a80b5019e37fc1bf8f2708b23cc432b882107ae21ec41883fe819f3bcc762828d006a05247128a69104a21d439288e31e6100fe06481271b923bcc762828d019e3cbc0a58dff02ba00fc79884431042029443d403f9bfe049c7798ec5051a00fc08ac0a511320c6201fc0b50cc6049c1468035004613dc278843f139627345ca80eb17b63c9c41888330db21b9c08a86a522923ed444c870d17be2e04720803f063e37545f0414b819e3cbc6e48023034a2f3c2ba92f9019e3cbc6e481a51de63b140648127016a1c5c79b80b504223c9c146824106ae4ab2067c0c91b923bcc7628035016a033c6ff81471e6206cc41041478e4a02d2067c12704220524712872509223cc2064cdc91de63b1414680b5019237fc09a8aa5028e10d41bf8f27019e3cbc052887b10421abc79840cf886a1164067414780462abc2ec80b50d922ab427b858d1e5e183448387250dce235c6e88f31156a11048ca40c99d8a3bcc6e480b50046032421a81471e5e067c55784ed1562109c2318eaa828f3b147798725019f3cc420088e281933bcc6e480b501923cbc0cf81a51559032639284551e6102d605a8dff1e6a008c77980cf1e5e126c39887350192425c793865b07da13c43888bda819302d46ff8f351de6033c797849b05e61cd433487310192049c6e4815d00620c140758ed510620a047dc8b9510a2096435784171e4d033e06480cf02963722067c4e90192049c05a8dff1e6a3bcc10e80cf086a0f2c79384591e620a6c0a384291c49033e05a8dff1e6a033c0dd421d9bfe00c479a8ef31d8a0a34a1181b390f620cc1148e25028f053c74740c99de602d46ff8f3501923cbc0cf849b155d03260648dc91de602d46ff8f3505e6507c793838f04d5032605a8dff1e6a3bcc0188135043a2abc797849f077e0bbc793843508b23cc4328829b12463b5417c872c816b02d409280b5281201147798f350046182407d80c701920bac0d9844b1e5e067c55784ed23de2ac205acef31e6a372421582d7009e3b7405a84491e620a6c6ca8146889310ac027844904ee4a5a224cf351de6372421582d71dba013c05a80db1e5e049c6ca8e250e620c1476a805f09260c6421a88951122209c7df80850006518205ac0230c1203ec05a80c31c4a04bc02e9393111a3efc41d8891020e081c18d83c11f0910ae6e48ef31e6a3b1401a828d08d621ec3a088290892036c779842b086a15e653481468893372479a8ef31d8a0a34235887d120621ec4148741006a0bac06380fb00a23c9c4288f2f08923cdc38f8f3125da09f453483cc88933724146846b10ea224c4398fe10891157e77994391db9157632b867d04fa247448f8fe110ea099c0008f4a8a8b512c0018f4a80cf0b7c76e90971e4e019c2a1c7171e6d019e0228d4d1aa2150c21a845708ce151413b828b04f23c4476a834100ce16022a2d353083621d427d892e8a87011427f827704f202b40348ed489ff4d4c4398fe11f7e4d5c4048ed51c4a0aa488144d99d8a3bcc304815305be3b741fe84d58e4a3cc432b828f09aa10d422d94471e4e247c43a935289ab1c94798828f0a4e585c2628f271eb249349a944919d8a372402e8ef3051a3c9c97692ac88c710d414680350e2e3cdc16f8edd283a0c64003942e86af21cc00382df1f7e0d5a200c657051a100222acec50cae3724779828d0e363cdc1088f2725da511c48f88750481112e13b80451a9a35440a982d71dba112c798828305323b54788806900ce02b422a84632859112e35b815308ca1334293910300d21c7c2628e251daa3cdc9c9967b0a8506ce30481550e6a3cbc79a9097055e3c9c24b8731159a13d43888c5e82ab3bcc79a8153283e3c9c32d82d71dba055421a846509223cc471293931f5a222c7df8ed5124222440348e8f288e0c5c2258f3706062d920aac1531e6a149c26281551c4a57d415784cd0e3e01a40d944cd808a054ca3244a5892e106a249cfc5034a3c9c01b882b10a1124679a8f310ca20b5c76e86b709223b54182872c892319f435089031109121e0a484d888f7365422ec2d71db9113e17b8ed488932cfc76a804d025e0c62215cf351e5e2144793961b0e690b1618c8895112224847df82c50c5218ac35040a5806220cc41480a501c510a601882292b1e29a21ffc82901c6001c04243dd9dba091405c83dd0bb21c6c79b86b90cf6512c53d888b12423ee448b944707fe1dac14c874b24510f667798dff1e5e126409c803d07da03ac314882d1f7e0b64a0a8edc871f10d41c7865b113a0f2c3a083ed07ba04ac4968f2f017238941ec8edc88132084147840190fa240ca2383fd8e363cda1f6c03d0272126496880ea87bb00f4a2a83fc87b3119417f8f3112623cda1ebc29b1242209ca23808514d23cdc1e9c05f079b313471243cb807a127c44e8fbb01d50dfe6ff8ef3026a00f4762828d04824ab443d800728ad0dee17f8f3686af512c76e42cf829a02b2136c03d01e609b4418882d1f723efc1678f310caa10f41fe42cf8e2e0b0e16c8f371dba02e4a2542c19d8a0904410827704f23cc476a86632bc1) (q (ReplayFast.packedGroup 6 0x3b5201dc0071e5e3bcc76280371c4a04cc79b803b0abe0c3c145833d1e2100ee79b8ef31c4a001c79784c70266010c011848d05ea3c8416f8dff016e039c4168833106e240444c810b0dfa0e4c18d4037800e3cbc7798f37008600dc011848d007a3b5413c803b1bfe12dc16f8f271dba106c21a84fe807700ec09c8a8501d500f60038e6b1e6e010c01b8023091a35346a882f71dba00f46ff803b015900f6154824b008a030c881902108ae119c2c086d70ee21a8a003c04307fa010c0038023096a37fc2588f27007a123405682d91db902b605c819b01d1001e0218023096a37fc2588f27007a3bcc2468ec50cc2001c4188fb51f724fd41604007800e3cdc0218023096a37fc2588f27007a3bcc2468fe701d2389405c80ac800f010c01184b51d8a37fc2588f27007a3bcc24680c91e620a3c410867b10e621ec7f088331fce03a4712800701723b74133844e8193010c01184b51d8a37fc2588f27007a00dc779848d08ca0b04439887b1fc220cc7f380e91c4a001c05c8edd05ee3b5413c943a817b20cc07340ad85fe3b72021c0bd0e6a3cd405e8f310ca23bcc0218037004612340718dff020e02b479b80c91daa0a0c33e808f1dba0bfc71281158256505a064c04900d20a8406440ad9e6a008c01b8043017a038c6ff81071de63cc42468931124e24b47f08833015a3b541419004815b0124011848d00d20a8406780ad1c4a049c05b80e6820f00dc779838f06f9038e79a80e31e6103ce3398ea481c7054c3288ef3091a038c76a82830cfa023c22e40e3809201a415085150159033e03282ce8193147405640bd806e4a6c02140b5827200ec832882081533b74047c6b7265a2212021cf351de6010c79780231d8a1974246808f1daa09e40008f37014a389417f8edd0d6e1b44493892b1f7e3ed4a308003050d0296099847306323fac313400184f21974a2f892712563f847da943b00020a1a047cf351d8a1974011848d011e0c1417c8e251dba1adc7d89392811f1cc4021c2f31e6a3bcc762865d006e008c24684b31e4e010c0478f31051e0a1c0c2887d0a6e206c36a87ad0e9e4ae2047cec500863cd4779865d007e3b5413c828710e621f47f08fbf1036517c79b808f1dba5184003943e811f0bfca218e24807f01a415484cc806f023c01f8dc91de6008c24680371e5e04ec1728dff006203ac418882d104e3efc05280a91e620a6c2218a2108520f4a054c08f004600fc7798dc9006e0b946ff8031091a3cbc09d80eb105a3efc38b80a5858637fa01bc023091a12c425a8f271bfe00dc09a80eb10623ee48e387251e61023e01f8dc91de6008c2468f35011e37fc018813501d620c4416883510223efc40d96771dba02943988dff0062008c246813501d620d440d882d106220447df96771dba189c17c8ed50502510415240a5891a029479b82ff1c4a017417c8ed505020982052d45f167e24c432d8ed51e623c9c34582a308b24d42047cef31b9202a4797813b1e6a00fc01180f705ae3b743988735014a389402e9393017a36544468fbf050220ec448870f1daa041c18d8ab70606023a052c03f1b923bcc1828ed505022a941568307014902a679a802309663c9c32d803f1b92123416b8edd0d6e02a479888c7238d02a601f80231de6372403380a8814b3bcc5b283e11555019e2598f270cb61234a2f892712563f847dc8b3f238e3b5479882a31da100fe6e48ef3004612347628035051a00fc0338dff026a03ac419889914e1019e7798ec5051a123425a84b71e5e3c9c21f841a807f008c2468ef31e6a3b1432e8dc9006a0a34143887d1036517c79b88731f7e3f840338e2500ba4e4c01f8edc80cf3b147798dc9051a00d414388731fc20c145398ed4807f0be41308ed48047019c0528023007e02d406784351bfe3bcc0648f311e5e067c02482d91dba02e4162827720b5033e0528dff00463cbc0648f3100ce00fc7e280f31e4e10f45e740a5814a019a011c0cf086a00fc033941f1e4e02d41728dff007a0324798865507d613a4779802305b20f72067c0b5007e019c1728dff05b23b7405c941f1e4e00f40648f310046182438d8f37289622344478833116a033c7ac8127098a149a064c0671de600fc05a909705ca3c9c6ff81471e5e0f6421a826c80cf3bcc01f80b51d8a032479780671bfe00ec0718f27212e585c798843510420a3c9d4887b10fa3cdc41989031fce09f41e640e39d8a00ec0cf80b50cc212641f680eb086a20c47da82c080cf3bcc0648f2f033e3b1401f80b5281238940338f310cae0a3c071843505be3b7405e8319112a22444908fbf14fa1a82071cf2f1e6200fc05a80232c2e3c9c21e8bcf25f215d2033c03f01923cbc7628ef3016a008c092806681933b14779803f016a008c26c8dff019210d42328f310cae1022064cec5004600fc05a84d91bfe00ec77986092c2e3c9c160887b10ea1c9438d883311263cc479b8fe7051e38940a684d51dba3a3c17d831707822d940e8823e807f3724779803f019237fc0718f2f02963cc414d8149086a04d408a414b9b9200fc0648dff1de604d401880b505b2033c76e882d01723efca25854282933f147938499087e2f3a071cdc91de600fc0648dff026a00c405a82d9019e3b7441680b91f7e1c6c14440cf85b2038c05c8edc819300fc052c2e50169) (ReplayFast.packedGroup 6 0x17e2f0931480bb2c3ca5e8b08806b00d427240438e9e330a01ac4e30ad616f430f40078bc21d3c2c4890a8007010c6e480070052000c7798035051a0a6c7628f3105ca1c5c3928dff1e6e3cbc01e805d1c4a0bdc76e86b91112505202ec02900ba02dc2638109106e224418d40359de6010c6e480070052000c01a8e25060a3cdc02f8135027637fc79782e50e4a3b1416f8f310cae019c76e405f9de6001c01482f706023b741f0831d066e224469781e0806b3bcc6e480070052000c09780a91e6e157c18e889511223ed44138837006a3cc416c805e806b017400186630e4a3cbc2638035021210d421f80b71e4e37fc25b9252815304bc02e80070052000c38d87171e5e3cc422180351052226418e4085832616448f4405f91c63b12021ced51b92001c0148ef30502017c0218f3680bf3b546e48ef301523cc433e828100be001c01480030e363cbc09d808481530a04003802900061c5c3928f3701523cba042cff904cd00d60018a21010a37fc01a82e51d8902a609d80a8816b0e3407640a58ada22fa046c71500120934075404d809a00fe01f808c811f0fcc1fa84e0809b01346ef408d9c3204b4775404d9be604cc6fe401b8036403a01fc1390256388201ec0b51b5a37cc09b8eea8007000c1348003007a0be4001803d009a3cd401e803f1de63cdc003802905ae37fc0468fdd1e4d023632d812b15023fac18d403f807a00fc001408388ca463201fcec505f20bcc79a8ef30cba001c01480830e5a1cc417b820f007e38947938dc9025e2a42041cef3051a0a3c6e48f31007e1cc2033c317112a22447da8fbf0a8900f600182691dba001c0148f3500060bac77982ef007a0c1471293931f7e224418b831b025e04cc6e48f2f0e3e038c225403d85d60bbc76e800300ce3c446a88d4d0e5a1cc4334803c80cf3cdc0278ef31e6a000c3968731007e372414b80671b2a036c9ea8e2480c31ceca7b403b80763ad46d682951dd9015e01480590a7500c601b80a51b59008ea8e805729ae02e2001c00304ee001c76a802900623bcc01180831bfe0184798808d1c4a023c067811480c33bcc6ff827700c2389404782ad2cf1023e79a8ef31bfe001c01481cf1d890186003802904ee018465a900081073bcc76a827701063cc40478e2505ae3cc476a82771d8a0adc15a8145008a0d7c2ae8435246d023e00380290119020e79a8ef304ee041c712814b1b920ac4b3c40239de6001c0148f35000609dc76e86b7004637fc801941480473b74779800700523b5479a800304ee008c798867d0ca2020c046808f1b9228b4712402385d63b547798031000e00a40018277055e0ab46e483e10046010c71283071e6d00c676a800304ee00c4798867d1de6001c0149452822b04547128007005205246e440839de6001c014812480473bcc00380291e6a3b7435b80228063001c014800304ee3bcc0a68dff05e60abc6e481350062225418a4031800e00a47798ed5029a37fc001827705e60abc6e480431e6e00c409a805f05de209c04181ad0e3e3a3c73a823e829b000c76a814d055e372402f8ef3000e00a413b8cb5062d053679a8ed51de6041c71282771d8a0bac0a58dc92812123417f80011e6d052e00380290293010c1bd4107800e00a413b8061020e3b141578dc9025e32d418e4107800e00a432e8317112a224c7da8811122a509412094411b923c9c313848d212d033e1559678819305449c740a99ff22cfa052c0e91dd5000e0018ed4804704bca0d40039de6000c79887350e5a19f41418023014a02a46ff82ef05fe2a0c71240a981c60552052cef30506001c01482eb05fe3894046cfd914fd008e0018f310e6a19f477982830046372402f8007005202346ff8135063e225440891a2811b3bcc79882831e6a194433e8735011a10d435082d71206041c76e408d9de63cc41418f350ca219f40468e25090e0b5c24680a8811b0a0c23d40239b923cd43288ef3000e00a4762803511c63f8c43e82f3025e240c71286a113564bb2001cef31e6a001c014808d0006372401186850e3e117c7978f27092e0294712871f1e5e1a1422f8f2725363cd476282f3094a10d488140239de6001c01487311e6e11945678e25019e440c02482f28007017c0218f370e3e3cbc09d831f112a22447da88271f7e11ac76280c9086a008c0428dff00060b5ca308edc811b0234779414783a208e2092cfd90485042e2df8ff2820f1adc44240e98262386205ac0e9016903ce12480f281d70bf43b940e9827604d46fe40e7869a1dc475240c98d0a19a43584037806e37140998d70818740841a440bd998a15ac9f540b9a6aa5ad41b040b59ace04e415f40ad82763a12021cfd9167d00f6345833f0682114a01dc03b1b2e0a6c761403b851e0a346e34037827604bc7104023886a3ee4413889d14423c9c22c8f2e800f3bcc0038f2f007a3cc401d80370086008c24682e51bfe04e416c8edd0172039c41688331f7e2264487831905060a6476a8f1106060cdc697403b9d8a3bcc01e8f31051e001c79780430046123401d403d80861c5c01bcf37006e001c79780431de6008c24682d91dba0b9435c8dff282a04e405c80bd111900de0038f2f00863bcc011848d1d8a00dc798828f007702d46ff84b7141a3c9a01bcec5000e3cbc7798f37006e3894099803b26ea))))) (q (q (q (ReplayFast.packedGroup 6 0x19c404681e100ce14a405e41e183c22eba046c0f70de246ac04682ec834b033c00f80eb14c615b49b8822b046a2e843cf885716f206943a39100834b48745d740bda6e208ac11a8b7d032617fc7b78bc11762298c2c181df179a51b43b3879710d621c42b3896b083e1f7c05e8bc481d7033c00f9371046a0e2c531856d0456146c813860901d6215c021c04305762ea2021c043175e376c5d040eb834a42e407540bd8de602f20facbe70052338a0dacc2100522e220d2c2bb17d903ae07580e319dd067e67185ab1841007e0cf801e828730340a18c0e81b7036c90c419f819e1c4405e414da64e061200fc01f029a033c99c80cf079e06ac2b692e6829b06140a6801f15262c1c1c480cf1ede2c0c2798b0d035614642cc81590e9e1d747a3414d803e033c7b794050356146411683cf0ada16645d192e702b214a41c48597029a2a8c55a8ab1156e064c2f0874f083e20620a6cba702b20e24279875d14b22eb200fc01f0bda033c7b796630dca14642cc8e13019e007c28c96630b3217b47b7814d00ce2e84aac8b2d0dca05e40cf88f110ca44bc0fd81e701ae32b465884bd07ee2b9420f807d09e616ba0cfc6e50b161a9c1fb8cf2829b00a40679339003e146452796630ada3dbc0a6819f15fe2a4c5818b0709e606948168b0e834b0e441dc8f3a833f033c00f814d267214645278353033e1fcc23c419f819e007c99c8519149e598c2b6902d06a6033c0a680292672146452796630b325aac0a590b517723dbc1a986db2cc616642b7856d0a321b942f6819f078e0e3465e87350e620f4420c87050b9a173c88082210cca0c14753864c833f01f41a980290dca22dc45d90131226414c84381b50aca123ca6987470a721a5c8808db50e561e2427986f30fae2fa20a6c6e50bda4eaa00fc01f019e397c579902b046d007e2f680cf029a0e2c00f80cf0a32409c0339339046e3dbc0cf8bcd19de2bb45ac8cd719ca42dc85d84f3083e16cc47381bf2ca213420cfc01f019e146481381a4830b1824009414d8a064fac311856b074208da00fc0cf15e615ac6ac801f019e14640148f6f030a05341c5418597b22c3c55b87ed17d105360679339046e07cc7b780290a32007c0a68af30ade409cb5585ed0dd2067c40384190e6217341da82c929320e040c28ea506623d3a0cfc8c506c2001c54e8dc0830b1ba407c84bd1f8656920a6cbd7161a2ad43f68be6803f033c99c82370a32409cb5585ed1ede007a092d2412421007e3749225083202ac2e7801d003e3762035c06b1f3904562f0814c819f0a3c06780291c59033e1478803019e1d9c08a8185033e07d4092810883eb00a4b0a80a10146504c6c181f4833f0454b018296830b045414b87f70ffa0a3c01488032c062e24b0a814981d62c3208ac7fd051e00a45d68115052e06147f2828f029204220c2c115051e200c0c587fd019e08dc0c2819f0646147c24141158ffa0a3c09a82970ffa0a3c01480cf209a0454a5e82a50bd62de401981d103920ebc0f742a580522ea208ad04d00520452141c59706a650f45aa895b0aca0a9a0facb7703ea0a0c1a88980852f1ff4401838a851f0a2c4018ba0851718243fb8012851300a41138b78850f41345bc4283983e00a45c24281983600a45bf41af95d200a455641538a521784003874f02a6017c0b481af12a6256c47988ef086d09f60d0852084db2e7c135c96116f109863cb899e825f2bb40978abe84a32d241ca8b1c8497374402f4243ac2a2df20d3c1a3034d090602f8ba88453573486e86f323c102de1e080b6843b57048eb421180662c4a107d0b5176907861a98029216a537c5bd41cfa16a2eca078c48501e20b2a0d2c60900ce038c0d240cf90061fdc06781bb8c1206ce0098ba081c7038c0a98179174106960098b0082ff177c20a412f872a2b92067c7fd100604bc0bf8135019e00cc0cdc02916f105fe09780290fee200c3fe817f034a27644ee8b0f0336325c2f281b30a3e149439087270e522f6455b807d1b1636346c486cd0d961a6437c8935122e1d243b2878d12aa49920d9c17f005200cc5c5832317de1d3c0d9915d156d06ce3ae8154833700a4019819b171506963fe88030fee04bc0bf81a51fca0e2a0d2c78b006600a457c818506a60c8c2cc85eb0a3e1c845bf90b50a8e4f4c5bd95df16ed067e0198519064606140cdd2b10ade413c1c5418580522be46ed8b8482ff00a45fa8b0d01d60d4c01490b51fca2ef20aacea31cda04ec6c7414d8bca3242097c7f710061ff430c8615025e089c0a641538b121d3c2f0853e829b00a41c58baf005204d40d0814d069e0d440ee8b8d16f205c4389839311d22ea20a6c78b0ece00a408a8f90825f04dc08487f7025e05240a5c029175d052630c87fd0c2a00a42cb835310060e2c6ed878b27a60e3430d81f303522ea40bf899521ba1d9c115811902921d1c9328ead12861bcc6e8950b0f6209a436483610e5e07f47e841498a5e180430293bf291e40a4202903c828b00a455341378ffa04d60148bac825f00a43fb87fd021203ac5d7812580521e2c9e9811587262de2084c02915f903ae1a9802917ea03ac5c44107826604e46b040ed826e3772075c1932b21038e0098bca81b736a402f40cfa09a0e2a05cc61f0afa295a05bc029161a062c57c40a98d3e05a2033c2bb0fcd) (ReplayFast.packedGroup 6 0x1d243a68f73123631ba0cac78b10aa242448989071ba2241480988a90b2217742fc81e7140207ec8dd903f0ece48643a483550d661e1434d8883048a091c1b5403b8752026c42a89091226241c6e88905202622a42c880510bba2b4c57181e702f646ec0dd8797207e05c43a381590d921d9c90c86f300760654563403b92f60b3c1d4859104ee0d54429878515ae1a5c2cd8169034a1cbc396854d034e097c1ed845b007504fe42a8911108a00a407084fb027e04f403d831683e321544838dd1110e16442ee8c771f1228040bd8e072376056464b817101ae1d1c2f881630a9e1ba472c8c8d07ee1b1c64f409b813607cc0f890b91fca3d5486e41f1813607c41cf81f31ee907ae86e811f03520e7c1c18cc10592542c2df87a706ee09cc134832b05c258445a281eb05d50a1e125893683e32ce459d8937120a404c90c89071ba248044cd899701360d8c1038029072e50344598b3302270c04486409b80a22cac54b811302b2026c03c87f5167246042c7874702f628040b88b31208e15b449c409b9676044c0ac85dd0b1e4f84484891303e20e243d486e70ffe026a0f8cb3b0ece2cac3cb80510bba4f8448290130fae1bcc54b89071ba2163c4cd8997167246040bd8a01207e1d1c0b88b310d66411c2b59305050e2cca089cb2b02261fd4afb8b3882272cec1d28585165617743078909122657dc59c87ff21ae0e24373809b8f920d3c5a7405180a201e4387923c80a306a4b41860918625a0c18a81f110aa24244898905202616440d485dd0052287450c8c690f2e044c1dc87670fae1bcc8db831105b630ec138878510a63d8434b8c790136148c0ae805108d90c56014968316590c1e2ee91df07f213dc4d68421084605d4251874b0ea249da181c3ad29450c063a6874912350a1e37b909b050e05fa163c1e71c0e1e443da82c706d503ae2f480ea82ff176c0bf41418b3a0502161c3f505850afe4d482be85fb00a44ed40af803e02ba17cc01f2a750a9e3ab82a685eb007c7ff42d1803e25c2167c64b0afd0b1629887e485871ab41b742c1803e410215fc6ad1fa903d61dc80f485630d74721418b8782062a154c123001249f2153c4111c5506de29481790b1623cc21c81b685330e543b389570b5225142ec8be701fa0a5e93c8bde84a32d2412896711619011e0ce8047233d0a3e4ea802914d50a265c5802918450a1e3a488828497092c48341bb8b0a06ea131ccef00522fd2121cb0d2a262e220ddc17902f74a749a640c183ce1e442fc82d1231642f448289071fd23eac45481bb02f605d495e83691eb6030439c8199225908162ed88d283f70fbc29580ea839327c401941bb8a52178447a41b1a13e24244899477263205c41a79286834b166c205419fabee05620bfcac1213d029638783ab1a1e1fe4387902307564b9c3b985bf014905a62cd8ee48293427c8c084fd00fa242446890530361045666a8aeb033e2d5a00fd5af003d03fe813815881d71e440f388f6811b0234189807f1605038e83795cb0e69033e2c3817e811b06b403d8312808700a40bc8b2c803f061402183890086023400f8ed7154d007e021808d003e033c5538baf046a04545d64043811a033c0d28aa7008617bc99d8baf17421d9c0758b7929c6064c57e4043819e02340d28aa7029203fc02186090486038a021c043010e066a021c231008604220a4c169029106960469613154d04561e087e70e9e04543c58691000e254c1a7901322d6481a071cb01179a038c3f34169956a58540da414982922f2a046c185011a033c0b48205045a52840dd81a50706409c28f8b790a1a07245878aff2b722c1a0e4c5e5039225843c881ed2b022fa20e4cbb70b562eca0ddc389175905a60468389030a2ebc0468159037602341e080cf0b12177c3ae8bad0f16001c3a787b302d2254c4ad901311de4864503853b0cf60fec78082990d42240c44d8a78837706140d2c01f1749052e20f92b72b6223842b2896723ad05060e493a0811b06ec0a5808d019e06941028227024e05041c3828906ce1d9c01481fa828302340d28263019e081411390270052007c09a81e1033656a44b388e117464adc0a04263819e587a0d2c14b034a0e1c04680cf2276049c1b380cf0b4241e43b38029051207ee5cf925b174d07860148ba4834b0e2c04682a5026a00a4a5e8393050d02f60c28b00811b06ec084808d06a602f2085cbef216a2ee205ec029175e42d45cf408d8376023401480cf02162ebc01480bd204e05062868ba6821700a41c38bac811b0e1c04640eb8052098a046c029011a17ac5d78029017a2eb2046c01f011a033c0148135175e13cc21a84c50052049c30087670f1602f42978599226e120c86e83b101fa25b437980eb0bca191c46e88df15fa3744468905300fa06c43d940eb886a00a45828ffb00fa542cb138dc0817b00a40848ddb175102361c384c50012049c067808d26d6424411b85eb0eba147c84885c10b7e16ec2cf860103520ec4273919729320b8425f83e8811b00a45d1401f819e007c2d08af2803f0234067801f26e208d40a08afd011b03ac067801f26e208ac11a851b204e023401482bb017a1bc407b810b22021d1cb2187b703ce304205ec0cf0c1242e4009408d81d6033c00f8a630ada4dc4115851b204e3dbc0d286f101ee12f40858fc32202)) (q (ReplayFast.packedGroup 6 0x2c5ff40df80163032036c00b03762c4a02bc193036d00ee55d800b8076002c65c800b0bba075c02b81a709ea184448281bf0452069c005806d00ae01e40f9852f008e181c014847508ee174c2f88c7a80af075c00581f3007601b42ce81db008e181c0148a6f027a339449b85f30f3e39a427a8905120e11d40df88d7027e335c02b8cdf01c2482c1fb854902e2361a036c1e3007604f406f800b007604f449b8905037e011c01494c90346182483d8b1901fa1e941db811300da338427d84770451044e49b8911108a242448989071f0e24140df858f027a011c01d8029129e39940dc817119060fdc27a856126321dfc1a78697053a30ec7e9811318f1068e005803b034604f2089d5090b62044a0d1d07b0345076e0ed81e3a7ba002a0edc7d3027b011c0148a19027906e60148c7c834f00a40238c7c827f3e54a76413d808e00a464281d7008e00ec0ce8607005204fc2ce800b03e653b465c80fd00123cfc0dc8ce3126e13d44828907122206fc46b8845034e33541328cdd01c24724905813d083a0fdc03a82e308de25dc2a641a78a5e191ca0881a719b906e601d94ed1972002479f80fd03e6167402386070052427c48281bf18fa06e463c8265007e31ea0dcc52f0c8e504463d81a788ea17c473c87a70ba5002e023800b032b00a4634413f808e00a464180470052026c63f41138bba092c307409b8f160a1a01fc5dd1ee1002e0f380470bba00a404d800b007e04fc4c189372cb6241c0898a5c827f00fc00580470076015c0eb81e72cb600a463d405785863d9201fc00b03ce011c3048029007e015c8538937120e31fc63d8c850f2e36647b98c7c80af1f6409f403f8016026c0f380470bba17e4014848d0a2a01b4294803f214e1b940ca8937120a24446429013108a1e5c3b387d711ee1bcc23a8f7310fe368463e83e71876035c27a84cb0d2e450443c403f8a2a0d8c30480290716532409f875d04aa3cb40ca84f518f9002e02380291432079c1b180470076177402b852f0b3a075c49b8907110e069c03c90a7222e002c91e838b0e42137401f8200834f075c0ed84fd0052177402382cf126e24244688913120a404c01d80570b3a163c1b18c850f2e1d9cb3787d7071a1bcc80381e30be61b9c0dc854b0a921d1c83692d90efe30ec1a7869728421cbc25481a683c7079c0148c832cb646047b18c7a83b700a40238c7883af026c0d1c0470329015e023802918fe015cafb90a71905015e3048047027e1eb401485dd059e026c0ca81a309fa24dc4838887121223447c388d7120a404c2c781e706c600ec2fc8c7f1436285c642852900821e5c3b3920711ee1f5c1c684750de6069c63d805900ae0384253874b060e1f420d3c19d0c0e599463e910718760d7403882b104d246dc2b98213245a096c35588d4834700a463c419580522b5209fc36300520e2ca64875d100a3ce2089c8870da6099206cc3bb05e5026eb04803a80a357dc6554049a9ae3f7402993e4808f00ec93682252036173c0f1819d074a087c80c81a306b6533c83085dd1096025cb1c81591ea6241c443805101b20b3c0d392950e063e2c023809b2a7205c45b682010666075c06b86350092012c3588293252630fa06cc225033a0e9416e81a306b6533c83083df07ca026c0b881db1bc60b9ca9c405195a657dc570403b81b201e401d8029165a21544838dd1110e241445480510c1208fc2ee81a9077a48f47f2821f05fe31a48538c8307160d9416340d9807600a4642803b00522cb442a89071f0e241480981bf143228740288ad50c1208fc2ee81a91fca31a40f387972cde1d9c1c687d72032086c10f85cf01fa4bbc0d38c7d0992568463d86e901f213041fb840f0b1631fa04dc3db1c6500ee918803b074a03643ff809b10aa242448981a90f520d3c1c486e70f921f343a38b4504420bfcaec872c81b31ffc1c492e88077036401d809b00a22b846558a3f14860ea442a890920a6177486e940d01fa327427a86450de607aca85815904d205e498f8c4681b300ec16783a9013621544838f87120a06fc86e940d01fa03640898a47193e42ec0ac838319820b240f587a706ee1bcc385832b271a0b841548c9701f202ca089d0dd01fa0b3c1d4809b10aa24148098113027e13d426986f31a1e07aa09fd40d059e486451486f303d5044e42a89071f0e42ec0ac40d9a81a0d8c04d8855120e3744482901300a2081c014897d15c625e456d920124320e5c08988b28077026c028803b15c221544838887120a404c2ee8c751956079c3cb87670fae07fc3798855120e31d40d481e7075224248298905037e17740b8817902b20364623835904d205848db908306960cbc07e81230ada327444f84c90be2568464a40d9a242214c2ad8c8b1ee6099464e9205192900ee01d809b03e2026c7c481590752164410380290352065406c817b18720d6413481612402420c1a586eb065e05ac09f40d981360ea47c48159032a06a4103802902e2036461c835904d20584900908306961bac197813f872e15b407e88af113e22442f8813f18d903660b9878b10aa241c6e88887120a404c45485910bba079c5008e072376036481f865924321acc36889271f7e3fd4a308ff0832b21544848913120a404c2ee8029032a16441038a13141e480490c835510a60e5c96c8c6b1166) (q (ReplayFast.packedGroup 6 0xb2486f89890de6176c5d78afd14161282028c5932cd9010608893592986097499e403b8b22064c42c84a0807300ec01c80de807700ec01c9231013d00ee63a803980a21e44020803b001617742fc858f230205fc84f817b0e9a1d2460286cb120a241c48481711402221c4688abb1c0e00e406e849f092a126c075855700aa2c4c8528eb7180602fc5fb40558a5a15642ab855b13ce278c02a8bf7213e24140df9231181e59bc344838d0de646dc07e811727b501561aa860b00ee21e2028c11300830144020803b001e16740d6915103ca14bc29b835b0342163c84f918102f6241c7f4874702e22dcc1c6854d208a42240ee85b9045e015464b965b15c501560d089d1222e47340e1871508a1014602091510f22079401d800f0a5e177491880510b1e427c8c0817f192e05ec03689050e9a1d2459d8ae30d921b2c1c68fab260205dc0b991f101ba125424f849b01fa4acc2ac8055193e180c1d987110a22043c9fd857d0af646dc7cc8d5280ab03f45248a45020a26348e086f30cf646dc43c83551891010601d8041213e241c44381e518da026cb2d8ad2808324dc4849053120a404c7d5923116560e8c0c991f118ee03f490c80410de62b4c8db91211871010649b89051f562cac8f880fd22560e340c9890920a6244c809858f001e17743b392190de646dc61c835510a6405c0de87830f0a31ac0b8807505361d1c14a8169034a448c12f8eb2803b40347db801d03b900ee02b8055008200ec03c85dd0eea0e9c060405780ae015463a405780aa010400785f118ee480449b838d120e015c4438b2b06b6495c0f74055a4620154020809fa2a632aa02ac0410076003c02a9151246201460f88b3a8083002c5ff800b181a010402a800e808300ec00785f10016058c6018149162500ee020803b00a2027c569409b845e026c007409f801e08bc2c7918b120e221c04dc35b24d10106089803b801e01442ce858f0bba00ec8a9918b0082241c443809b045e0d6c3699088813717c457b83a706b61b4c0f7403b801e0144005809b158614744fa822f2d7600ea04dc00f00a201562ce858f008101460288c7500a20154089800f00ae48c463b4057926e24147d591f101fa44ac1c68193202624243b392190de646dc61c835514a233b4635405596560146007805100aa454c52180a51955015606f805180aa21544838dd1110e24144548fab03ce163c246879123024c040bd8749007205cc02891f101ca0dac19388a31066394a028c00f0b1e01540bd81710be246043a3854f081a1e440bf86c92602035c82a8e5902e61d243a685f910aa24142ee81fb02c612340058051048e0c9c45289e51806301c31c84f1181e246c3444055801e002c02a8251135e02945ba40558b1e12340078537231646040bd89070e92221c70380390f22241c6e88887120a22a40f380e51e0a0daa028c1e7126e241c4438dd1120a22a43c88b34808342f4817817a80770d6c0d080551fde04340af400f801e00ec3ff81270016182442583a3047201041f1401d803a1f82020c389001f015c028839d013628fc521835b034202443ae84e7001e035c17080b2801f026c02b8051001630342ee81590b0a00ec86f8cab03420d6c3078907110e07940208a3d147e290448488d111ae28140b881751cf6003c64e87110152047464a809f191628cc4a88307088a111ca798c46813f1c442858f8d013e19aa08ec71124f214143b080fd16d649aa054c4fb09fa1402007c767147a290427a8101001e15449a38c8a8137015c028809b0eba00ec0ac85850bba183c483888703ca01041ce90df120a0d8c093802906b60684a6784e701220e0c16493bb23da0fdc09e83eb1496291417080b305d6013c0548c9f0e223dac08e8932815313d4054413d859204f208ec11d01f5026e02b90df0016303c04d8158827b16142ee860f120e3744443813c801f13f448281bf1f5632dc4e28101259a11fc2a881990f1e003c3a8874b123502a67d5908d138a4b3423f83990332065c37f40578076002c2ee805718ea30348a98cab00f20e9c3ba88ff2399015e0cf8057007617741d180a900f21dd4060d1cd18ae1c5463740a9833e03040ac405782b216142ee860f120e37440058113290a46ea028c1590b0a00ec0288f5300ae02a459c86090016049c11c83830eba3a32054c051007605642c286091ea6015c59c87e31655015e4849053120e221c4828fab03ca05e40c991f129765462028c00b02b22c4ca4285f6807700ec4258057007605640058609152e05e43ff80a88077056401d805715c2427c483805121be2b8a09ed03f1162080202bce4702b204f401d90df1ece015c28b94771955015e7a9890920a6241c7c389050b0a17e43b3813f273642ec2c5835500ae0fdc40b8c46827f014459c413d807605640058e47290a391c86f85f70b0a002c2ee8b13181a303c852878b0ece300c0a1917302e21a7c75b8bf6807748c401d81590182391c56940c19ea6241c63a805118ed02a60c482391c6d01466e885dd2d1500ee01d80510fea0302028c03b02b248c48a980508077002c01d8e47157500ee0ac923100162aec01d813d001642941d182b1181a161400585dd181e300c0548bf68183391c8a98ae280db454c8958b75136226cc060403b807601b472380de827b002c1178aba8227) (ReplayFast.packedGroup 6 0x1c6402093910f0e30f206dd385065a542c7eb959881970044001823505f1030e0b8903481830054015816b018502d608b8de4815f261c17a409b975e002c654407b80f6598204bc59d1fba07a4a8e81c68023004400187a8812b07a47c982f280a3533c69240478eda0144915403b8e9e2492008c095002200ec00f8c530c121fec009403b8076011c04b809b014a2fc204dc03b008e00e45d640978076329c1d38079239a0044023803b127e00e455a86f310ba2e22023c0470706000c96580af0471011e01d8ca70022000c965839b01520e0c0238095975a00ee0018011007602542f58599003e0e8c84192f504664efca96873f25ae199c3ad40958076007c0088c53012a00ec304801100061fec04b8233045a0f54841832100262ebc1368aff115a2be204bc03b003e026a04ac01100760e6c8618609059209a418586f300262ebc3c580db02b102467e184b905ca4a02041c0952a5101c60c0816e807700ec91880a5070602bc0088003259648c401d82390026000c965839b01520e0c023c00f059209a49dd950b03de1c740c6403b975648c401d82070022000c0d483a500e2533c0238083016a2ebc2cb934d120a404c4e092190de609a40b0908306160cbc16688fb0c99020e023803b074a03bc008404780760e0c057403b975648c401d80468093032c5d7404781062e7a01dc01100060e0c054839b004a0b249c28269065a1ad2008c3a3012e00ec9188047246200ec0088239014a000c1d181a1012248c4a67838305924e1400993bb065a0cac00781ef291a0b842ce8048812f007c04b403b80762e3205fca9515a22ae4a898ac88153000c10640518cfe159a01dc01100a20e0c1ed803b25ee029201dc051003e2eac0549231154e2eb40d6803a815301441c18011015248c405280b596f2089457e40a980a20e0c91880a5003e2e7c0548bac812f000c8724051800602d405f8051012e011e023801280a3014405fd231017e004c04b40bf802208e40d08097000600e4007839b0b3a418ca67809105924e149dd832d291a0a14170804980920baa04bc003012e02d640192c881672aa40608ab6812f025c5d640af815e437204bcbab012e2a9c918803b15f902be08f8119059e000c1d181a90122533c0fe9385065602ca04bc0972462004411280af017e1d9c06e8b8917e22ef44ab89450bb203f408080b481bb2eac84f89052026032e0658b9e815f2eb45d5800307464b240088225015e09c404b83a3270a0cac196800303420244a67909f120a404c90c86f31266280c4e080b385920b8401680b3009e0baa057c2c92a160c2438e8711140650ac13f4097a4622eba028c0030605004600180112596026c00f8097171a0046028923100220292028c00305f248c402880af17562a9c5d6803b86aa00ea02ac055173d02fe5548aa3156a2acca2c8ab6815f014457e409b80064bd204bc0391889014600182f9034200440018051093a0e9480c901b299e087c04b8159014a2e7c5d695f717550146008805101360d140578b8917e22ad414c8bf4816b0a5c5f340af96f202a65d585db1d51026e0088b9f00a300e41a2801280234b2c001c003002205349938ed702b208d400f834f1c8e200c1f1838d013500460018e472462004402880a58072004a028c0032d060d6c028923117560294041c5db00ab2ebc4ab8b7880a300445cf4003800601440c29327000701440548051000606b4008834f0072011c1c48239016a399a028c35900a22e32001c0510022020c05783890ffe020c02a80470006051c74740af80720152041c35906b62ca202ac35b1a15014602a8051017e061202bc00b002501461ad805700aa200405780bf071200441a786e705a2443c3e487890e8e020c5d7876700a2165c3c189412026032ea7d8b7880a32be4581839500a1020e57f8bbf16f654f45d9405580ae0e2413b835b01960e943ff83e30352004437380250f921f345a2822105fe1cc439682cf059a0bdc983808306e20d3439f8333002a547402a40cb86b6015c1c482390ffe5202060ca932a262a8a05fc7f500af02fc02b8185264e015a012c025002e0924126954901f61ba417540bf80ae004440180af06b656bc5cf80a5017e09ac57e40bf803e09dc55b8b0f171601ec34e8dc901fa04040588cd117d102961218bf480af015c05280a9a462004a052cbab00af004401c9231175a0d6c0088039069e2a9c01dc5db0746163c57e807b10a600ec763909f17462de40b88baf120a24240d48767037e404c489905324324c6496c8785037a3dcc37981590e8e1a5c2b18ba707ce166c8228ba50b8248ecad04011870a004202ac0a9014a3b34065401187060e7416493bb00aa428c1c1839d05920ddc02a83592c4a2624196833710060e0c1ce82c90612280c1278ea500ae1b8c00880b316a6076407d40a9814a367413c8da6814b36cc7668eb8813f12c478b409b975a567c5d74077853e2e7202bc2c91c52542a02ad0df00aa004c5d5805580aa437c02b800b175a0e0c1649061001626243798afd0b22282c9a6405780162eba02ad0df00aa004c5d54055a1be01541ad8383073a0b241bb8989066e1bcc18480fd00ae32ac60686f3010a1d9c49b901d120a158c0df90130e221f5c26b8b6680af015c036ca0b126d015e6078085167501565d6835b0706)))) (q (q (ReplayFast.packedGroup 6 0xf0400f8127047a44645d19077120a404c0428033175a0e1c8da804881eb0d441a9802915fa2e348da8bae81e7000c5d040858006066c600406380c6011c6418c0d19562ce4ab290d518e9018e0318b13165a27c41084063808e018c84f890920a624147d58085180227c4043819315aa448461d90d5032631a4a3681ed23660e341058c7d01fa09a496a4085805207245bc4063990a072460740478b1e007c3e987670006201402380f50f164d34900817f120a24241c986c92026244c589922b29a61bcca3a40478ece1f4c2c785f9003e320c50d8a1718022cb440285db0f16064c4f8808714461284699820502fe03cc4828909010a1d243a6901311e6414c73f922b008e448416d86b311fa09a444080631cb502160428003165902160018ba1190630041b0806d24020214379838d134103d66068cab1d322ce2079cae315aa0e4c55d40ef832a2e7a075ce0f1c3604a46fa40e587720c2206fc6690e5d03760af946902b9014607e94328013002402840db8012334a069c00904e90346004811a8197002416040c780120b4a05ac0091e7d02a600480f4814b00246ec40a3801249fa050c00906e1027e00482e0812f0024984409380124082047c0090c9900b6004802c80e72e940058c0480e3567c5eb404f8bc2568a017c18301490046001801080570024126930a804f021c6004021809e0bba00cc22f001f32040148baa80130fcc00483b30032008401587bd0012003c2f98603070e0b3cb1640198032009c01089a901f6002400795b70be6180c0018cff059e58b411e802b0f723a3a015c00f004217cc1f8801900565864715402180060084536802913ad0086010802913810086010800300e20a3c2c78e4900e600bc52f89c714022932010c0092a7e000c0388009100a008465c8071000639240398019004e00bc07d823d1be2023c52f80e1138d023e0148033136d00860388003100a3924039802f001200641fa8021012608fca5980ab012e080a038ce490006003c00483f507e65a1404f850d064655840918236805f00bc03880a100060a3c00796bb0126165c00483f3096a12bc04786f301fa028c4eb934d120a404c90c871513bd028e014800b010a27aa050c00f0be200241f88f6a80e3003c00483f107ea17c4038409f801e56d4004400f938200a450e89c1005e003c51d402f8012143401740978052556c4e44093934a00a44c8407392e600a44c240718a0a12ea017c7111cd5008e3df875c803b0f2445b8fab2026087200bc39504c24822008ca19005226f2000c59d0a5e06843bb86410c7e18c400b85f3000200441ae8097003a465c34385810d1a10c4011854b038e06048a4802d090a43142f9852f0f761f0c7a685d301a20bb2011c1a10a5e16743bb801d0b021a3434380010f821f14396401d8be600441ae8097000219e43d6801d0f821f14011802f0d0a357469d8d371a72357c32e86b304f21b3c5158fc0805f357469b8d391ab6194413d8d0d03a234d2011c68f0d1602d200ec5f300220d7404b80010a9612b40e6867904e6345c68c8d051a62197c13d401184e6000400f859d03421ddc31e801706960d241b695530a96077484487c5079e004430385c30ad208f42ce85f30146055c054401180021ddc0d0834b0c7a0d241b695530a961f042ce85f30a9214bc00b91970d0e160468e868d218900063bb86410c7e18f431881a10b3a17cc29786e700023db42a581c70f9e0604aa985c522da465c0e1843122920d249ca835d2aaa0bca000c6e700061ddc320863d0c62005c2f980110aee00741ae802305e6000419b802f013e512400186010c0e1674320863f0c7a18ec00b85f30d4602748068d1d222a03dc11e402f80020cdc19a83110c8218f43188ea480030bcc1ae8b450b8e06843bb8273069a01c432080c70c7e00b42bb863d0c620bec7528073012615dc320863f005a01cc75f81d1091a345c6958d2d1a32000468d401d8eee068400e827306910076139802f0dce1ddc320863f0c7a18ec0d0859d0696028435286a316a60dd4806801d03ba054484440a18eee00442bb951e813f3a9434a402f802217cc2bb863d26b6025c35280f32485004637380030b3a14bc0d0844d0eee005c2f991970d0e070c2c0868d08621cb439787b90ffa027c1a5834900220ae40508527005e0bbc1ba900d077214f2017c6410c7e4e54255816d1cd10046297859d0342070c3bb83490696025c5a282f3005e0dd407b8010813f16740d0852f0d0e1ddc2c0868d0dce1cb43dc872f0862000c320863f0c7a005c2f9835d00462d1417980c7005e00b404f81810a9102d62bb8777232100be2ce852f0342113406987770c8218fc8cb85810ba6347421880d12199005e2ce85f31f2607a49ad81830a961f143e082a70be6287c0d0859d00720d7401787550032005c2978e1d249100be0c1854b0be616740f4802f002a06b429b80b50f821f141c38fb71a6e34546ae8d3d02ce197412b817c816b167437385f3012902a66d08d1c8073167401c40a5816a0c3a02ac6ab1d2d01062bd834a8073060cae840119a0e0072001c0cb00722eac0088e472462000c05240398022391c0208039175901060088e470072176c008923100065a0c02a40398072000e00183a3299e00441c180a925963c7c9c2951106560cb400480db1d4a) (ReplayFast.packedGroup 6 0x2f345be8b012a260b245d84015869e516c5928c5b17f2544c029400f8a1a1c4400480dd10061ff401a84e30912173c2de84e5085e37ac7cd8617049a00ac01c834f004600ec0208acb189e314400a8593000a01f4592822724d6003c5fc8171119631540f28f80807700a45c6402386a20d3c12680410206466411b804b24d6003c0b88f4900462bb45758add0ece1a7c01d403980561434388800901ba200c3fe84e30b9e37ac7cd861700724664020804b008a2b2c62d8c5918a22fe407088cf00a70b24625404b835e0a046678cd719aa038446782c91959011663d806b15da2bac3c5869f0b262844164812e80832aac5e18bc100d62e4201cc02b0a1a1c4400480dd10061ff46f58f9b0c2e00a4025803900ee014c020804500d701fc230404b80521434388800909c612242de84e50ad637ac30b804b00d600e61c690670592023a007c57d24d600e4007406b80561434388800901ba200c3fe8f9b0c2e008c029c1af154a2adc55a85930d3e1e2c508404b805240a4164810a808b0a4464b404180e22f62015c50d0e220024271848909ca10bc2bd856b049a00ac134835d2b920304a2d80530059008e0118005013601ac6b7402b8a1a1c4400480dd100600d427185cf233208da011c0990109005662784f918a1002600a82cd0e221434126804100e61dc41268711002a010428682cd00e618d406582fb0592002409182f7022e048401580230afa109c26d834d06961cfc1ae8045059636f4209856b04ee000c11b801f05e6000c28686170c4a1c8c05140458006143430b801f0c120114049402382420bec17b824d0a1a1c441668015008201cc01582c90006002409181170c2e007c3048cc509be16f401186af00960114159835d0127025c11b80131b0202b4059402b819a093401580931c99025e00182371cc5012e286801f05e61c8c813861d01c6130c0ea8f271e5e37fc52a8dc880471c4428684df0b9a16f4662824d002a010416680730c6a032c17d82c90012048c17b81170242033430b958525f60adc15a82df0096133c1a6874501264144011404b8a6618d413b8003019a007c300824d065e1cfc19c802b012e36f42c0804b0c32028e50a80a3011e3a02051d4c915aa37bc09c8ea2811f0bf40cd4041885a0102039c09f011e1aac39740418d4a490a00ac2c9059a000c004812305ee0bec08b8121019a1c44126804105be005411b850d0dc603440018361098602e41a540158a1a1b8c06886e90dce000c091811701fa185c00f86010c1216840d0834d014601cc545809f230e16041978ebd03f24bec2b88615017e005400981df16ed02fe00f8e4e8083000c066850d0c2e007c30086090e621cbc17987fd017e16840d080df0c2a010406a80e70af63314a0481dd151a004c0ef8b7881cf06841a6834b01462a2c8c381c51d7a15c40b6833280830684b1b81cb00821d8206ac60900262e3205fc003046e007c179918f0a1a1cc43fe872f0006033430b8323294e3d249eb959d2c5602fc07380d5153a3a4471885391d35039e6bd8d7d04f235e205fc0bf02aa232c01480b7172e2e3c5cd83130505037e28685a12562187ca048f490b7a4442027cab5156e013c56e4015802a2e3c5ce943316ed00560148c511bf62b2a004c0e7059a143438882c905b21cc4401872f01be0bdc17d824d01a24a5c7ee929b002a567475e86b10012392c0d0836081cf1c44286812105f60bdc06f82d90e5e0b341268259055a1a94015808f065e0d0a06fc66f01bd037627284e30ad64bca035ce0f020d0196032812501550196032806a81471d0c3d540798dce01e204dc133025a359204cc13101d5021670d813b01d901e639d93c680e7113429a8e4a80c70a3420d4055860a039a023c6e30a0e027a01fcc1d0132306a007c1810059001e003801f0006003a003c055070e001c00180490006001c6418063190a1e2c84d94c90e8e427c483888700e62b5402a8207008e16742738ba1129200fc0b88e7918f5018e00380030092000c0038ba1040e001c001807315aa015400f81e5126e08f4b2d890718f6221c4a48171070e320c03190ad0ec61dbc0d88e7918fd01ce03985dd000e000c0428c83213e241c6e8807900aa007c3ec8c85100a01b481f86f30d9224cc0a78730810b0e1c02a4079800601cc0058087010901ce00380f280ab000c02a800718d201cc642838b00f2409400380730fe23212039c00722a62e8202ac007009302140058ba0800f00a41e0804900aa0e2c0038085137201ca003c3c100aa0e2c014800700e743545d74007878201541c583b503e600a45d689bb137e0124008801f22ee1e2c00391450e8e1d245d48aa7084a03f4091909f02fe2e9c48281bf0352321c23e80b520c62e8c0d280a280ab01241e0801f00aa01cc04d90b5070e03ba039d0a700ab01240148085137243445d7404980920d441a78029171a06a402a8521175d015602483c100520374553807301de0ec41a781fd0ece1f4c1a88b8d0b1e004400f8387175a2014840898b07861df477f826905920152039c20700520e44b378fa50bb213d40399665174d0376014835315fa5824024c35106a60d3c014808515fa2e3407a8049154e09f45d78029010a48045d683c1003e0e1c5cf966f1f4a50cc2ec84e901fa2e9407b80dc81eb0e4c07a40498052)) (q (ReplayFast.packedGroup 6 0x5e0148013256215bc2898519064602bcad780050046596400f904f004a00b45878aff0722005a016c0291d0a599401f80291bb600ec5df40258052098c58693c11779005e014805c802700140119659004a005c093801f0a3200f401880ab00b601a401682770026013416b86e9091a014c02a8e171c2a0104711405582663cac7608ed304a621cc43e8fe11036189ca20405380b601a4374848d003e3ad47778ec90083094c439887d1fc2206c3138266805b049c0588041006e36b2009c6e9007a0014b2c8519003e004c0168053006e03a46d64053803e00f437480052cb2004c17582a101c900b613b82eb1dd638847958ed9006e1adc15082af1da624a47944017800a596400f86e9002e004a012c0052cb2004c07886e9007a167c00281270a32007c3578083004a005c01683b90dd500f600281270a32007c10a82170dd203c40298025002e00f42cf86af010621fc016830505fe1bbc74b832f00a900f60028127003e1ba40298017004a085c10982150a320b1401e86190e621cd418282ff05d629d4261403d800a5964093801f0dd2005c91b802501e21804579803d060a1c7426e82ff05721604377833b00a900f6002811f2cca5964093801f0dd2005c91b85190c021cbc01e86a52575005e07c8016807b1ba428c872f0d56049c00f8025007a0bac16680a0807b0a8c18582d700790106093804100520232029c0052cb2004a027c63d0c6202ea011c22d2809001600281270012349c00f80030dd2008c1758025009e17b424082cb01f21464048852f0dd23dac33a85a10c02356493c87110afa036c0c881811c3a0abc156926a8047146409385ed0045013e4018711046e529a00ec4810bda019200dc7670f1617f42ca8152800b01140298b791742006c08095af009e56bc5d783af003604041c98005024e146400f801d1e36387c09d80f12856370a027cbaf28662e7a00dd5af030a2e9a002c5ed015e001400d81f4800b00140298127015e017c2898237026a013a031c0a72541017e5eb802919a9014e2f6801b90ee006a002c00500a6006c05781b480a717b405788770369001627995af0a3202bc00f8101000a00a45fa943307262ef41d78f1a800b0014027c5ed10ee02bc5e58045ab5e0612002c0af003e14640028435024e006c05b81148037007c4018c530025001608084f3086a049c03e8005003650ac710403f97c613cc5e9403b8f220d4c02f828312ba04ec88240398316066a015c80301fd004e01d801f0dd20bcc05785190076000c00f897f007e1fdc16d801307ee01142018039175a2ea40158bae80731d740c480290576532401c404b828a00d2022c01f007625fc001804f008a012c1898a93010206ba027c01f007625fc057851900060a2c01f404b803e00ec4bf808d008b007c01d897f0162000c1b082db1b7100fe1b090271ede0114058804a8027000c1b0801f007625fc28c80af007e02c40099027008a012e0148aa715fa01ec5c64013803e00ec4bf803f0162000c1b082db0a32123430487f700263c2c75d8f091b7219841bc8313087e37b201fc5ed00060d8416d801f007625fc057848d086a55fc2898237007e51cc530918f1d763b8478480631b7100fe001836105b6007c0c4875d00ae3c3c7848e0b1c7500ee2f68519003e18047ee86e91f1e12f425c8ed12ace1724a47803f0b3e00ea01fc18900060d8416d803e808b0b6c3ae80b1299236fc020c15b068d00fe0588f091b723c3c0628e3a807711b4234918f0af6412a01cc36105b638f40218ba0806b004c555402b8ece2602011c61d0876188a00bc25905e5005657e8231154d003eacf869311d100262868617003e1c440048f9b09ca138c01a8deb01ba15ac2be842f0b7a173c24487fd001e032400a8029002e143c110822701560e34058825920a20bcc364804d009d005e00a802916f200ac30b871100123e6c28680351bd6139427185bd01ba1ff40078015002e11d420e803b0462010401f802900722c0c5878023161100fe0148039160900ee38880091bd6185c7cd850d006a139427185bd091203743fe800f002a005c0158029019201d423a841d003e2e94014803b17b22f4c9af82c9176500ee014803b156e2fbc27c859307f236ec503403b809a008c56e402b80123e6c3888deb001e185c286803509c616f406e87fd1006005400b91fd0052007c5ef8bd72bd200ac1188ab509f23c8a015c1b50052010401540178282005a015c0391619005e020803a802b003c28687110012037440187fd006a138c23a85bd09ca10bc20e856b1bd63e6c30b801517862f345e08bcb0ece005c5be80230fce050482b8b0129d257545d840238b261d9c3c585fd0bca14a450388e7202623dc479820923b1005e2868eca802b185c0c2400f8c2e1c440048deb0a1a00d406e87fd1006003c115823102ba3e6c00a804100460af40158b59162a07941648017167900ae30b8711001237ac28684e50ad6138c2de803501ba1ff4401800f045608c40ae8f9b002a010401184c506aa00ac01f8289036a151c9b48066808300a41a8819b00822c0c5878b0d0b261a7c3c586fa808300a44338bd901160b245df4015846208ac00a803b833600a457e803980525594a6f8bbf2baa2e7200ac2d7002a30040118b2d0057040c06b85971cfa0aec061896e8047) (q (ReplayFast.packedGroup 6 0x1e2c3d7806d18fe1bcc0178284801300040018ad480031f640148baf00322de400883c1000203bc0f68009175627e44ab90f50bb2175c5d68ba517523a64a198afd01fa0afc5d184f124f22e9a004c02900322de41e08005003a006c0048ba5024e2e8c1b385b7174d00060148baf00022eac46d8009803a00a400d8ba3000a2e9427c801916f2003c1c98007175a052c5d3850d1e5d00060148baf003200a40048afd16f20e4c0088007003e24147a98ba90046008407e8001269a154c2aa91f680473d4c5d4802324022eb2011c011000e1e7c36f86c51d490086014801f120a3d4c5d4800915fa0044003802100032eb43cf86df27c217643628001018e2e92010c02900323d4c5d48b7900224d348ad858d174643e45d3915709da2a9c9018ba4803f00a400c848b16f10026014801916f20e4c00383c1035a002411d8cba801300641e0800f226e0022007c029001e38b200cc02900321f645d740198772001c01480191756006c002800f003a2e8c518812715fa0024241864e803300a40d483c10c12008400c8c31173d00660148019174e008400f8aa700223e9427684f1174a02a45d1401f8c120f0409384f5047e3f9400f40218c121f4c0148019174e0f040109609154e13d401193dd1009008e1e0801e80430084003802900460e446608b9e804300a400c8ba7077206a42df87890ba2086c1108223154e13d40108bad22b6241c6e8802307222e7c3d38241002202d463240238772001c790402187821e7c00fcfa501dd00661dc8029030e2ebc00c801f175500660078a310031007e0148f7317463b3c5539077120a404c1e0940d294a03ba00dc00f2c3e008a00cc00f0a1a409c004401784620062009d5cb24ce4a241794009804600740078029000a007c00b850d0012004c5848b0516060fe427c83291e82035cae580308027005c286801d024e003c01483c1000a006c010801317bd00861a9801d001214340118127001e00a41e08005003e00845eb80138026184a010c12700fa13e46eb8f15016254dc15582e88037005c00e8127001e00e4009c50d0246004a00bc023003a00a40028025002e00840158bcf00363242015c029174600a43b3835329562ea2010cb09160a2c0c1fc85870042281a00bc0250046003c0148005003e00ac0168017160a2c0c6758b0c802f00740118029078200141a9803300be2f7c5de807d002e0f12019c3530046003c0148005003e367c107801d06a6003c01481cf07f201f400b8efa805b00a458493c1177100ae01488db175900960148ba6804700a4012802b005a008c5f18ddb160d00c693382f0805b003c9b582270056009484885d50b7a52cc0148be3255e2e0a015c00f0a3e0074002801f1e5e13bc0f04025801e147c887801d0052001400f8bdf00462f9c2778f2e8047003c3bd402191da3e8c47688d911ce06fc1fc85df1ef204a4323401d801e00740a28f13033500760a294df0726081c014800f0a4a409c6f38b09000a2c141e0801f003a443c6cf8b0307f23d04275830d160d00760148b09297a2c3200bc8cd0256033a00ac269009e3a5c04f825b05d5003e00b801d005204dc2f28023002a0a943a78b9f001e52bc5bc400f8b42089c0ce8325071a003a00ac015024e04dc00b85a10ffa001400f86010a5e17ac01280330c3e1434393851f0056060c0108219291e1e8c03092a30e7a066c0b2819d0b025144219806f06e500ae2f5801f012a5532012c5eb003a04dc2f280170b42007c1138025119251cc3a3819b0726524436480950055009600b81c10396060c113852f00460054093801d026e17942d087fd000a007c3008025005a00d4018806101b100d630087fd002e168409b801d0bca14bc11381cb0382009401681830bd600540938029000a007c8ec896712d62de447088c12bca2e3416a80d917461e8c95b873d174e059400482ee806300a41c98b7b05923a4c5a2402d8e8e1b249e48079292216041c690da804b005c0c08e110306089c30d8015026e168400e8029000a523c5bc802b2b521c8c96089671ba611c447080248057005c1138015024e04dc00e8029000a007c5bc83932b52259c4b588e1118257945c680d91f8a168c0318025974e1074add40238ece0054093801d026e179400b8029003e4d7c1c894a51b5e258c5d487471ba22324a47903f0306060436480210646089c70890af16f2014401b4021800a007c28f8fc501b1005609b80170b4206b40148015154e00cc2928d8316f2187c5d4819d0b82003c1c6919e802f042400b810906a60044014801f0c0206a41dc90b5173e0b2466093851fca07cc2e587a70656186402380a500420baa00ec029000a2e92009c71101b900160098005008a2a9a009c045002617b48518ba0802756bc0148baf00260d4c3b3801d2cbe066a00ed613005200145534017a9be066a009c017000a56bc30480132826012a009c0170212004a00bc0052b5e17b428c80af003e200c4248877035607dc0158aa115262a7c2c18a9b0bc21d3c3c5876722e6022434f838d25d22a52009c0132b5e02f2009c0052b5e1824a098034800b56bc00280232cb2005c00980571601004e00b80130a26146419180af2b5e0014011965900ce007402f8bc123f2335a00ec32300ce144c093801f00fa3a146c084f3003a2f140fa91f919c9) (ReplayFast.packedGroup 4 0x30002002463d80070022002c07780050bea0ebc1648847013a0cb400a4005801e00040048c7b000a2014006400f80164354077400b8002002463d800519022e84005801b18010026000800d001232043fb81b2801300040248001174227bc004400d80022e840068c8100160024093823d000e3a3a006c001174200240028c7b01c200342868711204e142463f8c7900b213e4194400d800231f40068001000a31ec00484ef1742001c848851f0bd631fcb108c0103a606240218e3e801b000463e800518f62e840038c79001a16840078c010a82089c2f58c7f00260164741400f883e0024000883d080e1a0403a807f02e2063cae38c3a801b000463c8c7d174200240028c7b01c2049c596807d019e09bc63f40098002000c0078c81001a00245d0800b004d003e00680090006000404396131801003600480030002003c6408017045600045d08b2d000e004400c80ef001a0b2446d8c8519060ebc9c2832b065a005416d936905764f149e48b44803300046008b2d2a260062007c00300022e840058c01001e03bc00dd1530031003e0018001001e00663ec8c84801f000c0008007001233e463d82c9174224dc483800b18020794304823b0bf2004406983af270a4eec195809d1906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37014 : (runProg 6 (evenMask 217) (s37014,get4 s37014 0) p37014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6633 := (m.poolC false [33, 51] [40] 0 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h60 h64 h78 h86 h87 h88 h90 h91 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4264 u26 26) u90 90),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1756,(R (R Z5237 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7015 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z995,Z4644,Z995,Z995⟩,⟨(R u109 Z1918 109),(R (R Z5612 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2588 49),(R (R Z7362 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z309,Z3741,Z309,Z309⟩,⟨(R u87 Z1191 87),(R Z4911 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2076,Z5862,Z2076,Z2076⟩,⟨(R u120 Z2815 120),(R (R Z7687 u64 64) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z489,Z4008,Z489,Z489⟩,⟨Z1518,(R Z5065 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2241 107),(R (R Z6770 u16 16) u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,(R (R Z4436 u26 26) u90 90),Z776,Z776⟩,⟨(R u43 Z1792 43),Z5275,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2484,(R Z7139 u30 30),Z2484,Z2484⟩⟩,⟨⟨Z184,Z3559,Z184,Z184⟩,⟨Z1018,Z4750,Z1018,Z1018⟩,⟨Z1964,(R (R Z5638 u26 26) u90 90),Z1964,Z1964⟩,⟨(R Z2651 u56 56),(R Z7381 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u87 Z345 87),Z3795,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1254,(R (R Z4939 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2093,(R (R Z6259 u16 16) u30 30),Z2093,Z2093⟩,⟨(R u120 Z2874 120),(R (R Z7775 u30 30) u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4079,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1602,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1602,Z1602⟩,⟨(R u107 Z2275 107),Z6796,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4463 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,(R (R Z5345 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2514 113),(R (R Z7264 u30 30) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3619,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4776,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1994,Z5732,Z1994,Z1994⟩,⟨(R u113 Z2719 113),(R Z7455 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3858,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u91 Z1395 91),Z5004,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2196,(R Z6534 u30 30),Z2196,Z2196⟩,⟨(R u113 Z2934 113),(R Z7822 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z592,(R (R (R Z4140 u26 26) u78 78) u90 90),Z592,Z592⟩,⟨Z1625,(R Z5148 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2317 109),(R Z6847 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4562,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1880,Z5403,Z1880,Z1880⟩,⟨(R u49 Z2532 49),(R (R Z7333 u16 16) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z262,Z3684,Z262,Z262⟩,⟨(R u86 Z1138 86),(R (R Z4836 u26 26) u90 90),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2044,Z5768,Z2044,Z2044⟩,⟨(R u120 Z2772 120),(R (R Z7643 u30 30) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z404 u88 88),Z3881,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5028,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),Z6713,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z617,Z4192,Z617,Z617⟩,⟨(R Z1673 u88 88),(R Z5171 u78 78),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u45 Z2335 45),Z6895,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z736,Z4294,Z736,Z736⟩,⟨Z1771,(R (R Z5241 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2435,(R (R Z7059 u16 16) u30 30),Z2435,Z2435⟩⟩,⟨⟨Z167,Z3519,Z167,Z167⟩,⟨Z999,Z4692,Z999,Z999⟩,⟨(R u109 Z1931 109),(R (R Z5620 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3760,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4915 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2080,Z6008,Z2080,Z2080⟩,⟨(R u120 Z2819 120),(R Z7734 u30 30),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4020,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u86 Z1560 86),(R Z5071 u78 78),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6774 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R (R Z4442 u26 26) u90 90),Z811,Z811⟩,⟨(R u107 Z1818 107),Z5291,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2491 49),Z7161,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z188,Z3589,Z188,Z188⟩,⟨Z1025,(R Z4757 u78 78),Z1025,Z1025⟩,⟨Z1970,(R (R Z5646 u26 26) u90 90),Z1970,Z1970⟩,⟨(R u120 Z2666 120),(R Z7393 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z354,Z3811,Z354,Z354⟩,⟨(R Z1279 u26 26),Z4947,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6273 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 Z2883 120),(R Z7782 u30 30),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4092,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u87 Z1606 87),(R (R (R Z5121 u26 26) u78 78) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2301 45),Z6812,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4467 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1861,(R (R Z5351 u26 26) u90 90),Z1861,Z1861⟩,⟨(R u113 Z2519 113),(R Z7292 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 (R u86 Z1070 86) 87),Z4788,(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z2008,Z5745,Z2008,Z2008⟩,⟨Z2734,(R (R Z7503 u30 30) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z383,Z3862,Z383,Z383⟩,⟨(R u91 Z1410 91),Z5010,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2203,(R Z6595 u30 30),Z2203,Z2203⟩,(R u60 Z2947 60)⟩,⟨⟨Z602,(R Z4156 u78 78),Z602,Z602⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5152 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z6855 u30 30) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 (R u87 Z967 87) 91),Z4570,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1884,(R (R Z5598 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u113 Z2552 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3708,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R u86 Z1142 86) u88 88),Z4859,(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨Z2049,Z5777,Z2049,Z2049⟩,⟨(R u120 (R u86 Z2776 86) 120),(R (R Z7652 u30 30) u88 88),(R u120 (R u86 Z2776 86) 120),(R u120 (R u86 Z2776 86) 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1490 u30 30),Z5041,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2227 107),Z6725,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u45 Z631 45),(R (R Z4204 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1678,(R Z5177 u78 78),Z1678,Z1678⟩,⟨(R u45 Z2339 45),(R (R Z6923 u16 16) u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z749 u16 16),(R (R Z4426 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1777,Z5258,Z1777,Z1777⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7063 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z175,Z3545,Z175,Z175⟩,⟨Z1003,Z4732,Z1003,Z1003⟩,⟨Z1949,(R (R Z5626 u26 26) u90 90),Z1949,Z1949⟩,⟨(R u113 Z2616 113),(R Z7370 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3764,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4921,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2085 120),(R Z6065 u30 30),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R Z7740 u30 30) u64 64),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4052 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1576,(R Z5078 u78 78),Z1576,Z1576⟩,⟨(R u43 Z2249 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z821,(R (R Z4447 u26 26) u90 90),Z821,Z821⟩,⟨(R u107 Z1830 107),Z5301,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2506 113),(R Z7180 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z192,Z3609,Z192,Z192⟩,⟨Z1035,(R Z4761 u78 78),Z1035,Z1035⟩,⟨Z1981,Z5710,Z1981,Z1981⟩,⟨(R Z2678 u124 124),(R Z7410 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z360,Z3818,Z360,Z360⟩,⟨Z1299,(R (R Z4983 u26 26) u90 90),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6288 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7790 u30 30) u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z573,Z4117,Z573,Z573⟩,⟨(R u91 Z1610 91),(R Z5138 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2309 45),(R Z6824 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z904 u22 22) u26 26),Z4524,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1867,Z5374,Z1867,Z1867⟩,⟨(R u49 Z2523 49),(R Z7299 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3654,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1082 87),Z4798,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2018,Z5755,Z2018,Z2018⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7531 u30 30),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z390,Z3868,Z390,Z390⟩,⟨(R u60 Z1431 60),Z5014,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2212 43),(R (R Z6600 u30 30) u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u60 Z2960 60)⟩,⟨⟨Z608,(R Z4168 u78 78),Z608,Z608⟩,⟨Z1657,(R Z5158 u78 78),Z1657,Z1657⟩,⟨(R u109 Z2327 109),Z6870,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4588,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1888,(R (R Z5602 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2556 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3715,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1146 86),Z4870,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2054,Z5802,Z2054,Z2054⟩,⟨(R u86 Z2780 86),(R (R Z7658 u30 30) u88 88),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,⟨Z1498,Z5049,Z1498,Z1498⟩,⟨(R u107 Z2232 107),(R Z6739 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u109 Z659 109),Z4232,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5185 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),(R (R Z6931 u16 16) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,(R (R Z4430 u26 26) u90 90),Z772,Z772⟩,⟨Z1781,Z5267,Z1781,Z1781⟩,⟨Z2480,(R (R Z7109 u30 30) u88 88),Z2480,Z2480⟩⟩,⟨⟨Z179,Z3550,Z179,Z179⟩,⟨Z1007,Z4741,Z1007,Z1007⟩,⟨Z1956,(R (R Z5632 u26 26) u90 90),Z1956,Z1956⟩,⟨(R u60 Z2636 60),(R Z7374 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u87 Z340 87),Z3773,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),Z4931,(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨(R u120 Z2089 120),(R Z6240 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2868 120),(R Z7768 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4070 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5083 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u107 Z2269 107),Z6787,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z825 u78 78),(R (R Z4451 u26 26) u90 90),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1841,(R (R Z5341 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u113 Z2510 113),(R (R Z7229 u30 30) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1040 u88 88),Z4768,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1990,Z5719,Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R (R Z7433 u64 64) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z369,Z3825,Z369,Z369⟩,⟨(R u91 Z1389 91),(R (R Z4989 u26 26) u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2175,(R Z6400 u64 64),Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R (R Z7796 u30 30) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4126 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5142 u78 78),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2313 109),(R Z6839 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3185⟩⟩,⟨⟨⟨Z87,Z3439,Z87,Z87⟩,⟨(R u86 Z921 86),Z4552,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1875,Z5380,Z1875,Z1875⟩,⟨(R u49 Z2527 49),(R Z7312 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z249,Z3675,Z249,Z249⟩,⟨(R u86 Z1128 86),(R (R Z4830 u26 26) u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2032,Z5761,Z2032,Z2032⟩,⟨(R u120 (R u86 Z2764 86) 120),(R Z7599 u30 30),(R u120 (R u86 Z2764 86) 120),(R u120 (R u86 Z2764 86) 120)⟩⟩,⟨⟨(R Z400 u88 88),Z3876,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u91 Z1444 91),Z5020,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u43 Z2217 43),(R Z6669 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z2993 u124 124)⟩,⟨⟨Z613,(R Z4185 u78 78),Z613,Z613⟩,⟨Z1664,(R Z5164 u78 78),Z1664,Z1664⟩,⟨(R u45 Z2331 45),(R Z6882 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z150,Z3493,Z150,Z150⟩,⟨Z990,Z4620,Z990,Z990⟩,⟨(R u45 Z1898 45),(R (R Z5608 u26 26) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2575,(R Z7357 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u86 Z292 86),Z3733,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u87 Z1187 87),(R Z4904 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,Z5841,Z2062,Z2062⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7666 u64 64) u88 88),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z472,(R (R Z3997 u26 26) u90 90),Z472,Z472⟩,⟨Z1514,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1514,Z1514⟩,⟨(R u107 Z2237 107),(R Z6764 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z665 u78 78),Z4252,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1742,Z5198,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7000 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z3310 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z696 u30 30),Z4272,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1768,(R (R Z5238 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7026 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z162,Z3501,Z162,Z162⟩,⟨Z996,Z4648,Z996,Z996⟩,⟨(R u109 Z1924 109),(R (R Z5615 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2591 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨(R u87 Z1192 87),(R Z4912 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2077,Z5868,Z2077,Z2077⟩,⟨(R u120 Z2816 120),(R Z7696 u64 64),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z500,Z4010,Z500,Z500⟩,⟨(R u86 Z1547 86),(R Z5066 u78 78),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨Z2242,(R Z6771 u16 16),Z2242,Z2242⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,(R (R Z4437 u26 26) u90 90),Z808,Z808⟩,⟨(R u43 Z1793 43),Z5276,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2485,(R Z7141 u30 30),Z2485,Z2485⟩⟩,⟨⟨Z185,Z3560,Z185,Z185⟩,⟨Z1019,(R Z4751 u78 78),Z1019,Z1019⟩,⟨Z1965,(R (R Z5641 u26 26) u90 90),Z1965,Z1965⟩,⟨(R u120 Z2660 120),(R Z7386 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u87 Z346 87),Z3799,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1275 u26 26) u27 27),Z4941,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u120 Z2094 120),(R Z6261 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 Z2877 120),(R Z7776 u30 30),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4080,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R (R Z5118 u26 26) u78 78) u90 90),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u107 Z2277 107),Z6800,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3397,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4464 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,(R (R Z5346 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2515 113),Z7272,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4782,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1995,Z5738,Z1995,Z1995⟩,⟨(R u113 Z2725 113),(R Z7456 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3859,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1407 91),Z5005,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2199,(R Z6565 u64 64),Z2199,Z2199⟩,⟨(R u113 Z2937 113),(R Z7832 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z594,(R Z4148 u78 78),Z594,Z594⟩,⟨Z1630,(R Z5149 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2319 109),(R Z6848 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z4565,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1881,Z5410,Z1881,Z1881⟩,⟨(R u113 Z2549 113),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3688,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1139 86),(R (R Z4837 u26 26) u90 90),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2046,Z5772,Z2046,Z2046⟩,⟨(R u120 (R u86 Z2773 86) 120),(R Z7646 u88 88),(R u120 (R u86 Z2773 86) 120),(R u120 (R u86 Z2773 86) 120)⟩⟩,⟨⟨(R Z405 u88 88),Z3882,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1466,Z5035,Z1466,Z1466⟩,⟨(R u43 Z2223 43),(R Z6715 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2999⟩,⟨⟨Z618,(R (R Z4201 u26 26) u90 90),Z618,Z618⟩,⟨(R Z1675 u88 88),(R Z5172 u78 78),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u45 Z2336 45),(R Z6900 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z746 u16 16),Z4296,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,(R (R Z5242 u26 26) u90 90),Z1772,Z1772⟩,⟨(R Z2456 u64 64),(R Z7060 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z172,Z3521,Z172,Z172⟩,⟨Z1000,Z4704,Z1000,Z1000⟩,⟨Z1939,(R (R Z5623 u26 26) u90 90),Z1939,Z1939⟩,⟨(R u113 Z2605 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3761,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4916 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u120 Z2081 120),(R Z6025 u64 64),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7735 u30 30),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4032,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1568 u78 78) u90 90),(R Z5072 u78 78),(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u43 Z2246 43),(R Z6775 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,(R (R Z4444 u26 26) u90 90),Z812,Z812⟩,⟨(R u107 Z1819 107),Z5292,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2495 49),(R Z7172 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z189,Z3591,Z189,Z189⟩,⟨Z1029,(R Z4758 u78 78),Z1029,Z1029⟩,⟨Z1973,(R (R Z5652 u26 26) u90 90),Z1973,Z1973⟩,⟨(R u120 Z2667 120),(R (R Z7397 u16 16) u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z356,Z3813,Z356,Z356⟩,⟨(R u91 Z1292 91),(R (R Z4980 u26 26) u90 90),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6280 u16 16),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u120 Z2887 120),(R Z7783 u30 30),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4100,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u87 Z1607 87),(R (R (R Z5122 u26 26) u78 78) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2306 45),(R Z6819 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3153⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4468 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,Z5363,Z1862,Z1862⟩,⟨(R u113 Z2520 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3641,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 (R u86 Z1071 86) 87),Z4789,(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z2012,Z5746,Z2012,Z2012⟩,⟨Z2742,(R Z7507 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z384,Z3863,Z384,Z384⟩,⟨(R u91 Z1411 91),Z5011,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2204,(R (R Z6597 u30 30) u64 64),Z2204,Z2204⟩,(R u60 Z2949 60)⟩,⟨⟨Z603,(R Z4158 u78 78),Z603,Z603⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5155 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),Z6857,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z968 87),Z4572,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1885,(R (R Z5599 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2553 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3710,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R u86 Z1143 86) u88 88),Z4866,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨Z2050,Z5778,Z2050,Z2050⟩,⟨Z2777,(R (R Z7654 u30 30) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1491 u30 30),Z5042,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2228 107),(R Z6730 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u45 Z633 45),Z4216,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5178 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),(R Z6924 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z752,(R (R Z4427 u26 26) u90 90),Z752,Z752⟩,⟨Z1778,Z5259,Z1778,Z1778⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7066 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3546,Z176,Z176⟩,⟨Z1004,(R Z4733 u78 78),Z1004,Z1004⟩,⟨Z1950,(R (R Z5627 u26 26) u90 90),Z1950,Z1950⟩,⟨(R u113 Z2617 113),(R Z7371 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3765,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,(R (R Z4924 u26 26) u90 90),Z1218,Z1218⟩,⟨Z2086,(R Z6097 u64 64),Z2086,Z2086⟩,⟨(R u87 Z2829 87),(R Z7753 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4056,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,(R Z5079 u78 78),Z1582,Z1582⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6779,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z822,(R (R Z4448 u26 26) u90 90),Z822,Z822⟩,⟨Z1833,Z5302,Z1833,Z1833⟩,⟨(R u113 Z2507 113),(R Z7181 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z193,Z3612,Z193,Z193⟩,⟨(R Z1036 u88 88),(R Z4763 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1982,Z5711,Z1982,Z1982⟩,⟨(R u49 Z2682 49),(R Z7424 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z363,Z3820,Z363,Z363⟩,⟨(R Z1305 u90 90),(R (R Z4984 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6289 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7792 u30 30),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z579,Z4119,Z579,Z579⟩,⟨(R u91 Z1611 91),(R Z5139 u78 78),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2310 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z905 u22 22) u26 26),Z4532,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1869,Z5375,Z1869,Z1869⟩,⟨(R u49 Z2524 49),(R Z7302 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1083 87),(R (R Z4827 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2020,Z5756,Z2020,Z2020⟩,⟨(R (R Z2758 u22 22) u56 56),(R Z7533 u30 30),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨Z392,Z3873,Z392,Z392⟩,⟨(R u60 Z1432 60),Z5015,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2213 43),Z6629,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2971 u26 26)⟩,⟨⟨Z610,(R Z4170 u78 78),Z610,Z610⟩,⟨Z1658,(R Z5159 u78 78),Z1658,Z1658⟩,⟨(R u109 Z2328 109),Z6871,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211⟩⟩,⟨⟨⟨Z139,Z3488,Z139,Z139⟩,⟨(R u91 (R u87 Z980 87) 91),Z4592,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1889,(R (R Z5603 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2557 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3716,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u86 Z1147 86) u88 88),Z4882,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨Z2056,Z5806,Z2056,Z2056⟩,⟨Z2787,(R (R (R Z7659 u30 30) u64 64) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z460,(R Z3980 u78 78),Z460,Z460⟩,⟨Z1499,Z5050,Z1499,Z1499⟩,⟨(R u107 Z2233 107),Z6742,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 Z660 109),Z4236,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2361 109),(R (R Z6973 u30 30) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z773,(R (R Z4431 u26 26) u90 90),Z773,Z773⟩,⟨Z1782,Z5268,Z1782,Z1782⟩,⟨Z2481,(R Z7112 u88 88),Z2481,Z2481⟩⟩,⟨⟨Z180,Z3551,Z180,Z180⟩,⟨Z1008,Z4742,Z1008,Z1008⟩,⟨Z1959,(R (R Z5633 u26 26) u90 90),Z1959,Z1959⟩,⟨(R u60 Z2637 60),(R Z7375 u16 16),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z341,Z3774,Z341,Z341⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),Z4932,(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z2090,(R (R Z6248 u16 16) u88 88),Z2090,Z2090⟩,⟨(R u120 Z2869 120),(R Z7770 u30 30),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4071 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1599 91),(R Z5086 u78 78),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u107 Z2270 107),Z6788,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z826 u78 78),(R (R Z4452 u26 26) u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1847,(R (R Z5342 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u113 Z2511 113),(R Z7248 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3616,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1041 u88 88),(R (R Z4771 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1991,Z5720,Z1991,Z1991⟩,⟨(R u49 Z2700 49),(R Z7444 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z372,Z3830,Z372,Z372⟩,⟨(R u91 Z1390 91),(R (R Z4990 u26 26) u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2176,(R (R Z6492 u64 64) u88 88),Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R Z7807 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z589,(R (R (R Z4137 u26 26) u78 78) u90 90),Z589,Z589⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5143 u78 78),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2314 109),Z6842,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3188⟩⟩,⟨⟨⟨Z88,Z3451,Z88,Z88⟩,⟨(R u86 Z922 86),Z4556,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1876,Z5381,Z1876,Z1876⟩,⟨(R u49 Z2528 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z251,Z3680,Z251,Z251⟩,⟨(R u86 Z1129 86),(R (R Z4831 u26 26) u90 90),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2035,Z5763,Z2035,Z2035⟩,⟨Z2768,(R Z7603 u30 30),Z2768,Z2768⟩⟩,⟨⟨Z401,Z3878,Z401,Z401⟩,⟨(R u91 Z1445 91),Z5023,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2218 43),(R Z6688 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨Z614,(R Z4186 u78 78),Z614,Z614⟩,⟨Z1667,(R Z5165 u78 78),Z1667,Z1667⟩,⟨(R u45 Z2332 45),(R Z6885 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z158,Z3495,Z158,Z158⟩,⟨Z992,Z4626,Z992,Z992⟩,⟨(R u45 Z1899 45),(R (R Z5609 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2576 49),(R Z7358 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3735,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1188 87),(R Z4905 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,Z5842,Z2064,Z2064⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7672 u64 64) u88 88),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z477,(R (R Z3998 u26 26) u90 90),Z477,Z477⟩,⟨Z1515,(R Z5062 u78 78),Z1515,Z1515⟩,⟨(R u107 Z2238 107),(R Z6765 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4261 u26 26) u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1748,Z5200,Z1748,Z1748⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7001 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3313 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4274,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1769,(R (R Z5239 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7035 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z164,Z3506,Z164,Z164⟩,⟨Z997,Z4676,Z997,Z997⟩,⟨(R u109 Z1925 109),(R (R Z5616 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z318,Z3758,Z318,Z318⟩,⟨(R u87 Z1193 87),(R Z4913 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2078 120),(R Z5968 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z7704 u30 30) u64 64),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4012,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1549,(R Z5067 u78 78),Z1549,Z1549⟩,⟨(R u43 Z2243 43),(R Z6772 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,(R (R Z4438 u26 26) u90 90),Z809,Z809⟩,⟨(R u43 Z1801 43),Z5279,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2486,(R (R Z7144 u30 30) u64 64),Z2486,Z2486⟩⟩,⟨⟨Z186,Z3561,Z186,Z186⟩,⟨Z1023,(R Z4752 u78 78),Z1023,Z1023⟩,⟨Z1968,(R (R Z5642 u26 26) u90 90),Z1968,Z1968⟩,⟨(R u120 Z2661 120),(R (R Z7387 u16 16) u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z348,Z3800,Z348,Z348⟩,⟨(R (R Z1276 u26 26) u27 27),Z4942,(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨(R u120 Z2095 120),(R Z6265 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u120 Z2878 120),(R Z7780 u30 30),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4084,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1604 91),(R (R (R Z5119 u26 26) u78 78) u90 90),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2299 45),Z6801,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3399,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4465 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,(R (R Z5347 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2516 113),Z7276,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3633,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4783,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1996,Z5741,Z1996,Z1996⟩,⟨(R u113 Z2726 113),(R (R Z7460 u30 30) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z380,Z3860,Z380,Z380⟩,⟨(R u91 Z1408 91),Z5006,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2201,(R Z6573 u30 30),Z2201,Z2201⟩,⟨Z2942,Z7835,Z2942,Z2942⟩⟩,⟨⟨Z597,(R Z4150 u78 78),Z597,Z597⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5150 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2320 109),(R Z6850 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z959 u23 23),Z4567,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1882,Z5411,Z1882,Z1882⟩,⟨(R u113 Z2550 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3690,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1140 86),Z4849,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2047,Z5773,Z2047,Z2047⟩,⟨(R u120 Z2774 120),(R Z7647 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1477,Z5036,Z1477,Z1477⟩,⟨(R u43 Z2224 43),(R Z6719 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u45 Z622 45),(R (R Z4202 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1676 u88 88),(R Z5173 u78 78),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u45 Z2337 45),(R Z6901 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3320,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z747 u16 16),Z4312,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1774,(R (R Z5245 u26 26) u90 90),Z1774,Z1774⟩,⟨(R Z2457 u16 16),(R Z7061 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z173,Z3524,Z173,Z173⟩,⟨Z1001,Z4706,Z1001,Z1001⟩,⟨Z1943,(R (R Z5624 u26 26) u90 90),Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3762,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4919 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2083 120),(R Z6028 u64 64),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2821 120),(R Z7736 u30 30),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4044,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1572,(R (R (R Z5075 u26 26) u78 78) u90 90),Z1572,Z1572⟩,⟨(R u43 Z2247 43),(R Z6776 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z813,(R (R Z4445 u26 26) u90 90),Z813,Z813⟩,⟨(R u107 Z1827 107),Z5297,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2499 49),(R Z7178 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z190,Z3595,Z190,Z190⟩,⟨Z1030,(R Z4759 u78 78),Z1030,Z1030⟩,⟨Z1976,Z5708,Z1976,Z1976⟩,⟨Z2670,(R Z7399 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z357,Z3816,Z357,Z357⟩,⟨(R u91 Z1293 91),(R (R Z4981 u26 26) u90 90),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6284 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7785 u30 30),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,⟨Z1608,(R (R (R Z5125 u26 26) u78 78) u90 90),Z1608,Z1608⟩,⟨(R u45 Z2307 45),(R (R Z6820 u30 30) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4516,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,Z5372,Z1863,Z1863⟩,⟨(R u113 Z2521 113),(R Z7297 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z4791,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z2015,Z5752,Z2015,Z2015⟩,⟨Z2751,(R (R Z7511 u64 64) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z386,Z3864,Z386,Z386⟩,⟨(R u91 Z1412 91),Z5012,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2205,(R (R Z6598 u30 30) u64 64),Z2205,Z2205⟩,(R u60 Z2957 60)⟩,⟨⟨Z605,(R Z4160 u78 78),Z605,Z605⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5156 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2325 109),Z6863,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z969 87),Z4584,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1886,(R (R Z5600 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2554 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3712,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u86 Z1144 86) u88 88),Z4867,(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨Z2051,Z5782,Z2051,Z2051⟩,⟨(R u86 Z2778 86),(R (R Z7655 u30 30) u88 88),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3942,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,Z5045,Z1493,Z1493⟩,⟨(R u107 Z2229 107),(R Z6732 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u45 Z634 45),Z4220,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5181 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2357 109),(R Z6926 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z755,(R (R Z4428 u26 26) u90 90),Z755,Z755⟩,⟨Z1779,Z5262,Z1779,Z1779⟩,⟨Z2477,(R Z7073 u30 30),Z2477,Z2477⟩⟩,⟨⟨Z177,Z3547,Z177,Z177⟩,⟨Z1005,Z4735,Z1005,Z1005⟩,⟨Z1953,(R (R Z5630 u26 26) u90 90),Z1953,Z1953⟩,⟨Z2626,(R Z7372 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z335,Z3767,Z335,Z335⟩,⟨(R (R Z1222 u22 22) u23 23),Z4927,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u120 Z2087 120),(R Z6232 u64 64),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u87 Z2833 87),(R Z7758 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z521 43),Z4060,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1588,(R Z5080 u78 78),Z1588,Z1588⟩,⟨(R u43 Z2251 43),(R Z6781 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z823,(R (R Z4449 u26 26) u90 90),Z823,Z823⟩,⟨Z1837,Z5305,Z1837,Z1837⟩,⟨(R u113 Z2508 113),(R Z7186 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨(R Z1037 u88 88),(R Z4766 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1985,Z5712,Z1985,Z1985⟩,⟨(R u49 Z2687 49),(R (R Z7425 u30 30) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z365,Z3821,Z365,Z365⟩,⟨(R u91 Z1387 91),(R (R Z4985 u26 26) u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6292 u16 16) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7793 u30 30) u64 64),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4120,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1612 87),(R Z5140 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2311 45),Z6833,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z906 u22 22),Z4536,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1870,Z5376,Z1870,Z1870⟩,⟨(R u49 Z2525 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨(R u86 Z1126 86),(R (R Z4828 u26 26) u90 90),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2021,Z5759,Z2021,Z2021⟩,⟨(R (R Z2760 u22 22) u56 56),(R (R Z7538 u30 30) u64 64),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z394,Z3874,Z394,Z394⟩,⟨(R u60 Z1433 60),Z5016,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2214 43),Z6633,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2978⟩,⟨⟨Z611,(R Z4172 u78 78),Z611,Z611⟩,⟨Z1661,(R Z5160 u78 78),Z1661,Z1661⟩,⟨Z2329,Z6872,Z2329,Z2329⟩,Z3226⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨(R u91 Z982 91),Z4600,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1890,(R (R Z5606 u26 26) u90 90),Z1890,Z1890⟩,⟨(R u113 Z2558 113),(R Z7354 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3719,Z286,Z286⟩,⟨(R u87 Z1185 87),Z4896,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2058,Z5810,Z2058,Z2058⟩,⟨Z2801,(R Z7662 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z466,Z3984,Z466,Z466⟩,⟨Z1503,Z5056,Z1503,Z1503⟩,⟨(R u107 Z2234 107),(R Z6747 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u109 Z663 109),Z4246,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6976 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,(R (R Z4432 u26 26) u90 90),Z774,Z774⟩,⟨Z1784,Z5270,Z1784,Z1784⟩,⟨Z2482,(R (R Z7117 u64 64) u88 88),Z2482,Z2482⟩⟩,⟨⟨Z181,Z3553,Z181,Z181⟩,⟨Z1009,Z4745,Z1009,Z1009⟩,⟨Z1961,(R (R Z5636 u26 26) u90 90),Z1961,Z1961⟩,⟨(R u60 Z2642 60),(R (R Z7376 u16 16) u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u87 Z342 87),Z3793,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1226 u23 23) u56 56),Z4935,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2091 120),(R Z6253 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2871 120),(R Z7771 u30 30),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4072 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1600 87),(R Z5087 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2272 107),(R Z6792 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z827 u78 78),(R (R Z4461 u26 26) u90 90),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1849,(R (R Z5343 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z7255,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3617,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,Z4773,Z1042,Z1042⟩,⟨Z1992,Z5724,Z1992,Z1992⟩,⟨(R u113 Z2708 113),(R Z7452 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3847,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u91 Z1391 91),Z5002,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2177,(R Z6532 u64 64),Z2177,Z2177⟩,⟨(R u113 Z2924 113),(R Z7817 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4138 u26 26) u78 78) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1617 91),(R Z5146 u78 78),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2315 109),Z6843,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3191⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z928 86),Z4558,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1877,Z5384,Z1877,Z1877⟩,⟨(R u49 Z2529 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z256,Z3682,Z256,Z256⟩,⟨(R u86 Z1130 86),(R (R Z4832 u26 26) u90 90),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2041,Z5766,Z2041,Z2041⟩,⟨(R u86 Z2769 86),(R (R Z7604 u30 30) u64 64),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R Z402 u88 88),Z3879,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1447 91),Z5024,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u43 Z2219 43),(R Z6700 u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨Z615,(R Z4187 u78 78),Z615,Z615⟩,⟨Z1670,(R Z5167 u78 78),Z1670,Z1670⟩,⟨(R u45 Z2333 45),(R Z6889 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z159,Z3496,Z159,Z159⟩,⟨Z993,Z4628,Z993,Z993⟩,⟨(R u45 Z1904 45),(R (R Z5610 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),(R Z7359 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3737,Z300,Z300⟩,⟨(R u87 Z1189 87),(R (R (R Z4908 u26 26) u78 78) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2067,Z5855,Z2067,Z2067⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7676 u88 88),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z3999 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1516,(R Z5063 u78 78),Z1516,Z1516⟩,⟨(R u107 Z2239 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z693 u16 16),(R (R Z4262 u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,Z5207,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7003 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z724,Z4284,Z724,Z724⟩,⟨Z1770,(R (R Z5240 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7056 u16 16) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z166,Z3517,Z166,Z166⟩,⟨Z998,Z4688,Z998,Z998⟩,⟨(R u109 Z1930 109),(R (R Z5619 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2603 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3759,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1194 87),(R Z4914 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2079,Z6006,Z2079,Z2079⟩,⟨(R u120 Z2818 120),(R Z7733 u30 30),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4016,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u86 Z1554 86),(R Z5068 u78 78),(R u86 Z1554 86),(R u86 Z1554 86)⟩,⟨(R u43 Z2244 43),(R Z6773 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,(R (R Z4440 u26 26) u90 90),Z810,Z810⟩,⟨(R u107 Z1815 107),Z5284,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2490 49),Z7152,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z187,Z3582,Z187,Z187⟩,⟨Z1024,(R (R (R Z4755 u26 26) u78 78) u90 90),Z1024,Z1024⟩,⟨Z1969,(R (R Z5645 u26 26) u90 90),Z1969,Z1969⟩,⟨Z2664,(R (R Z7391 u16 16) u64 64),Z2664,Z2664⟩⟩,⟨⟨Z353,Z3810,Z353,Z353⟩,⟨(R (R Z1278 u26 26) u27 27),Z4946,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2097,(R Z6269 u16 16),Z2097,Z2097⟩,⟨(R u120 Z2880 120),(R (R Z7781 u30 30) u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4088,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1605 91),(R (R (R Z5120 u26 26) u78 78) u90 90),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2300 45),(R Z6805 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4466 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,(R (R Z5350 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2518 113),Z7281,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1067 u22 22),(R (R Z4786 u26 26) u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2006,Z5742,Z2006,Z2006⟩,⟨Z2731,(R Z7502 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z381,Z3861,Z381,Z381⟩,⟨(R u91 Z1409 91),Z5007,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2202,(R Z6593 u30 30),Z2202,Z2202⟩,⟨Z2946,(R Z7842 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z599,(R Z4152 u78 78),Z599,Z599⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5151 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2321 109),(R Z6851 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z960 u27 27),Z4568,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1883,Z5417,Z1883,Z1883⟩,⟨(R u113 Z2551 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3707,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u86 Z1141 86),Z4858,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2048,Z5774,Z2048,Z2048⟩,⟨(R u120 (R u86 Z2775 86) 120),(R (R Z7651 u64 64) u88 88),(R u120 (R u86 Z2775 86) 120),(R u120 (R u86 Z2775 86) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1489 u30 30),Z5040,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2225 43),(R Z6722 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u45 Z628 45),(R (R Z4203 u26 26) u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1677 u88 88),(R Z5176 u78 78),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u45 Z2338 45),(R (R Z6920 u16 16) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R (R Z4425 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1775,(R (R Z5246 u26 26) u90 90),Z1775,Z1775⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7062 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z3525,Z174,Z174⟩,⟨Z1002,Z4708,Z1002,Z1002⟩,⟨Z1946,(R (R Z5625 u26 26) u90 90),Z1946,Z1946⟩,⟨(R u113 Z2614 113),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z330,Z3763,Z330,Z330⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4920 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2084,(R Z6037 u16 16),Z2084,Z2084⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7739 u30 30),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,⟨Z1575,(R Z5077 u78 78),Z1575,Z1575⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6777 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨Z820,(R (R Z4446 u26 26) u90 90),Z820,Z820⟩,⟨(R u107 Z1828 107),Z5298,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2505 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3606,Z191,Z191⟩,⟨Z1031,(R Z4760 u78 78),Z1031,Z1031⟩,⟨Z1979,Z5709,Z1979,Z1979⟩,⟨(R u120 Z2673 120),Z7406,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z359,Z3817,Z359,Z359⟩,⟨(R u91 Z1296 91),(R (R Z4982 u26 26) u90 90),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6286 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7786 u30 30) u64 64),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z568,Z4116,Z568,Z568⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R (R Z5126 u26 26) u78 78) u90 90),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2308 45),(R Z6823 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4520,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1866,Z5373,Z1866,Z1866⟩,⟨Z2522,(R (R Z7298 u16 16) u30 30),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3653,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1076 86),Z4793,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z2017,Z5753,Z2017,Z2017⟩,⟨(R (R Z2756 u22 22) u56 56),Z7526,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z388,Z3866,Z388,Z388⟩,⟨Z1413,Z5013,Z1413,Z1413⟩,⟨Z2206,(R (R Z6599 u30 30) u64 64),Z2206,Z2206⟩,(R u60 Z2958 60)⟩,⟨⟨Z607,(R Z4166 u78 78),Z607,Z607⟩,⟨Z1654,(R Z5157 u78 78),Z1654,Z1654⟩,⟨(R u109 Z2326 109),Z6869,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z4586,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1887,(R (R Z5601 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u113 Z2555 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z277,Z3713,Z277,Z277⟩,⟨(R (R u86 Z1145 86) u88 88),Z4868,(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,⟨Z2053,Z5788,Z2053,Z2053⟩,⟨(R u86 Z2779 86),(R (R Z7656 u30 30) u88 88),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z455,Z3970,Z455,Z455⟩,⟨Z1497,Z5046,Z1497,Z1497⟩,⟨(R u107 Z2230 107),(R Z6736 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 Z657 109),Z4224,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2358 109),(R Z6930 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,(R (R Z4429 u26 26) u90 90),Z758,Z758⟩,⟨Z1780,Z5266,Z1780,Z1780⟩,⟨Z2479,(R Z7086 u30 30),Z2479,Z2479⟩⟩,⟨⟨Z178,Z3548,Z178,Z178⟩,⟨Z1006,(R (R Z4738 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1955,(R (R Z5631 u26 26) u90 90),Z1955,Z1955⟩,⟨Z2628,(R Z7373 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z336 87),Z3769,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),Z4928,(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2088,(R Z6236 u16 16),Z2088,Z2088⟩,⟨(R u120 Z2867 120),(R Z7765 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4069 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5082 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6784 u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z824 u78 78),(R (R Z4450 u26 26) u90 90),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1840,Z5312,Z1840,Z1840⟩,⟨(R u113 Z2509 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1038 u88 88),(R Z4767 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1988,Z5716,Z1988,Z1988⟩,⟨(R u49 Z2688 49),(R Z7429 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z366,Z3823,Z366,Z366⟩,⟨(R u91 Z1388 91),(R (R Z4986 u26 26) u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2155,(R Z6348 u64 64),Z2155,Z2155⟩,⟨Z2893,(R (R Z7795 u30 30) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z587 u16 16),(R Z4124 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1614,(R Z5141 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2312 45),(R Z6838 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z908 u22 22) u26 26),Z4548,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1873,Z5377,Z1873,Z1873⟩,⟨(R u49 Z2526 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨(R u86 Z1127 86),(R (R Z4829 u26 26) u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2022,Z5760,Z2022,Z2022⟩,⟨(R u120 Z2763 120),(R Z7596 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z397,Z3875,Z397,Z397⟩,⟨(R (R Z1434 u26 26) u27 27),Z5019,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u43 Z2216 43),(R Z6649 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2989⟩,⟨⟨Z612,(R Z4184 u78 78),Z612,Z612⟩,⟨Z1663,(R Z5163 u78 78),Z1663,Z1663⟩,⟨(R u45 Z2330 45),(R Z6873 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z149,Z3491,Z149,Z149⟩,⟨Z989,Z4616,Z989,Z989⟩,⟨(R u45 Z1892 45),(R (R Z5607 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2574,(R Z7356 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u86 Z289 86),Z3722,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u87 Z1186 87),Z4903,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,Z5838,Z2060,Z2060⟩,⟨Z2804,(R Z7665 u88 88),Z2804,Z2804⟩⟩,⟨⟨Z470,Z3988,Z470,Z470⟩,⟨Z1513,(R Z5057 u78 78),Z1513,Z1513⟩,⟨(R u107 Z2235 107),Z6758,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u109 Z664 109),Z4248,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1731,(R (R Z5195 u26 26) u90 90),Z1731,Z1731⟩,⟨(R Z2381 u78 78),(R (R Z6981 u64 64) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z775,(R (R Z4434 u26 26) u90 90),Z775,Z775⟩,⟨(R u43 Z1789 43),Z5271,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2483,(R Z7137 u30 30),Z2483,Z2483⟩⟩,⟨⟨Z182,Z3557,Z182,Z182⟩,⟨Z1017,Z4749,Z1017,Z1017⟩,⟨Z1962,(R (R Z5637 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u60 Z2648 60),(R Z7377 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u87 Z343 87),Z3794,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1227 u22 22) u56 56),Z4936,(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R u120 Z2092 120),(R (R Z6257 u16 16) u30 30),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2872 120),(R Z7774 u30 30),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4077,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1601,(R (R (R Z5116 u26 26) u78 78) u90 90),Z1601,Z1601⟩,⟨(R u107 Z2273 107),(R Z6794 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3393,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z829 u78 78),(R (R Z4462 u26 26) u90 90),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1850,(R (R Z5344 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2513 113),(R Z7259 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3618,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1062,Z4774,Z1062,Z1062⟩,⟨Z1993,Z5731,Z1993,Z1993⟩,⟨(R u113 Z2718 113),(R Z7453 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3854,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1394 91),Z5003,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2178,(R Z6533 u30 30),Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7821,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4139 u26 26) u78 78) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5147 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2316 109),Z6846,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z933 u90 90),Z4560,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1879,Z5390,Z1879,Z1879⟩,⟨(R u49 Z2531 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z258,Z3683,Z258,Z258⟩,⟨(R u86 Z1131 86),(R (R Z4833 u26 26) u90 90),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2043,Z5767,Z2043,Z2043⟩,⟨(R u120 Z2771 120),(R Z7632 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z403 u88 88),Z3880,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1456,Z5027,Z1456,Z1456⟩,⟨(R u43 Z2221 43),(R Z6708 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z616,(R Z4188 u78 78),Z616,Z616⟩,⟨(R Z1672 u88 88),(R Z5170 u78 78),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u45 Z2334 45),(R Z6892 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3237⟩⟩,⟨⟨⟨Z160,Z3498,Z160,Z160⟩,⟨Z994,Z4632,Z994,Z994⟩,⟨(R u45 Z1905 45),(R (R Z5611 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2587 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z302,Z3739,Z302,Z302⟩,⟨(R u87 Z1190 87),(R Z4910 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2075 u56 56),Z5856,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z7681 u64 64) u88 88),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4000 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1517,(R Z5064 u78 78),Z1517,Z1517⟩,⟨(R u107 Z2240 107),(R Z6769 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4263 u26 26) u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1755,(R (R Z5236 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7008 u30 30) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u120 Z3305 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37014 ok37014)
